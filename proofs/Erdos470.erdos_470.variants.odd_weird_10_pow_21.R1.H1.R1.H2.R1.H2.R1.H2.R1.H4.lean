import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A checked search for the repeated final prime in odd weird numbers below 10^21. -/

namespace OMA.C2Lift
open Finset ArithmeticFunction

def Rep (n : ℕ) (x : ℤ) : Prop := ∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
def PS (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)

/-- The interval certificate in exactly the shape of the leaf hypothesis. -/
structure Cert (n : ℕ) (L g : ℤ) : Prop where
  hL : 1 ≤ L
  hg : 1 ≤ g
  size : (2*g+1)*(2*L+8*g+8) ≤ PS n
  central : ∀ y : ℤ, L ≤ y → y ≤ PS n - L → Rep n y
  gap : ∀ k : ℤ, 0 ≤ k → k < PS n → ∃ i : ℤ, Rep n i ∧ k-g < i ∧ i ≤ k

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

theorem rep_compl {n : ℕ} {x : ℤ} (h : Rep n x) : Rep n (PS n - x) := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨n.properDivisors \ s, sdiff_subset, ?_⟩
  have := sum_sdiff hs (f := fun d : ℕ => (d : ℤ))
  unfold PS
  linarith

theorem ps_eq (n : ℕ) : PS n = (sigma 1 n : ℤ) - n := by
  unfold PS
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  push_cast
  ring

theorem sigma_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p^(k+1)) = 1 + p * sigma 1 (p^k) := by
  have h1 : ∑ i ∈ range (k+1+1), p^i = ∑ i ∈ range (k+1), p^(i+1) + p^0 :=
    Finset.sum_range_succ' _ _
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, h1, Finset.mul_sum, pow_zero,
    add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem ps_succ {a p : ℕ} (hp : p.Prime) (cop : a.Coprime p) (j : ℕ) :
    PS (a * p^(j+1)) = a + PS a + p * PS (a * p^j) := by
  rw [ps_eq, ps_eq, ps_eq,
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right _),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right _), sigma_pow_succ hp]
  push_cast
  ring

theorem rep_layers {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (cop : a.Coprime p) (j : ℕ)
    {i y : ℤ} (hi : Rep (a * p^j) i) (hy : Rep a y) :
    Rep (a * p^(j+1)) (y + p * i) ∧ Rep (a * p^(j+1)) (a + y + p * i) := by
  classical
  obtain ⟨sA, hA, rfl⟩ := hi
  obtain ⟨sB, hB, rfl⟩ := hy
  have hpp := hp.pos
  have ndvd : ¬ p ∣ a := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes cop.symm (dvd_refl p) h |>.symm ▸ rfl)
  have eqn : a * p^(j+1) = p * (a * p^j) := by ring
  have one_lt : 1 < p^(j+1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
  set t := sB ∪ sA.image (fun d => p * d) with ht
  have disj : Disjoint sB (sA.image (fun d => p * d)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd'
    exact ndvd ((dvd_mul_right p d').trans (Nat.mem_properDivisors.mp (hB hd)).1)
  have tsub : t ⊆ (a * p^(j+1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hB h)
      exact Nat.mem_properDivisors.mpr ⟨h1.mul_right _, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (by omega))⟩
    · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hA hd')
      rw [eqn]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 hpp⟩
  have tsum : (∑ d ∈ t, (d : ℤ)) = (∑ d ∈ sB, (d : ℤ)) + p * ∑ d ∈ sA, (d : ℤ) := by
    rw [ht, Finset.sum_union disj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hpp h),
      Finset.mul_sum]
    congr 1
  refine ⟨⟨t, tsub, tsum⟩, ⟨insert a t, ?_, ?_⟩⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by nlinarith⟩
    · exact tsub h
  · have anot : a ∉ t := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (lt_irrefl _) (Nat.mem_properDivisors.mp (hB h)).2
      · obtain ⟨d', _, hd⟩ := Finset.mem_image.mp h
        exact ndvd ⟨d', hd.symm⟩
    rw [Finset.sum_insert anot, tsum]
    ring

theorem rep_mono {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (cop : a.Coprime p) (j : ℕ)
    {y : ℤ} (hy : Rep a y) : Rep (a * p^(j+1)) y := by
  have h0 : Rep (a * p^j) 0 := ⟨∅, Finset.empty_subset _, by simp⟩
  simpa using (rep_layers ha hp cop j h0 hy).1

/-- The certificate with the same `(L, g)` passes to every power of a coprime prime. -/
theorem cert_mul_prime_pow {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (cop : a.Coprime p)
    {L g : ℤ} (c : Cert a L g) (wide : (p : ℤ) * g ≤ PS a - 2*L + 1)
    (overlap : (a : ℤ) + 2*L ≤ PS a + p * PS a + 1) (e : ℕ) :
    Cert (a * p^e) L g ∧ PS a ≤ PS (a * p^e) := by
  have hL := c.hL
  have hg := c.hg
  have hsz := c.size
  have hpos : (0 : ℤ) < (2*g+1)*(2*L+8*g+8) := mul_pos (by linarith) (by linarith)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hPbig : L + g ≤ PS a := by nlinarith
  induction e with
  | zero => simpa using c
  | succ j ih =>
    obtain ⟨cj, hmono⟩ := ih
    have hps := ps_succ hp cop j
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have hT : PS a ≤ PS (a * p^(j+1)) := by nlinarith
    have endA : Rep (a * p^j) (PS (a * p^j)) := ⟨_, Finset.Subset.refl _, rfl⟩
    have ov : (a : ℤ) + 2*L ≤ PS a + p * PS (a * p^j) + 1 := by nlinarith
    have cen := middle_next (A := {x | Rep (a * p^j) x}) (B := {x | Rep a x})
      (C := {x | Rep (a * p^(j+1)) x}) hp0 wide ov endA
      (fun k h0 h1 => cj.gap k h0 h1) (fun y h1 h2 => c.central y h1 h2)
      (fun i hi y hy => rep_layers ha hp cop j hi hy)
    refine ⟨⟨hL, hg, le_trans hsz hT, ?_, ?_⟩, hT⟩
    · intro y h1 h2
      exact cen y h1 (by rw [hps] at h2; linarith)
    · intro k h0 h1
      by_cases hk : k < L
      · obtain ⟨i, hi, h⟩ := c.gap k h0 (by linarith)
        exact ⟨i, rep_mono ha hp cop j hi, h⟩
      by_cases hk2 : k ≤ PS (a * p^(j+1)) - L
      · exact ⟨k, cen k (by linarith) (by rw [hps] at hk2; linarith), by linarith, le_refl _⟩
      · obtain ⟨i, hi, h3, h4⟩ := c.gap (PS (a * p^(j+1)) - k + g - 1) (by linarith) (by linarith)
        exact ⟨PS (a * p^(j+1)) - i, rep_compl (rep_mono ha hp cop j hi), by linarith, by linarith⟩


theorem half_mul_prime_pow {a p : ℕ} (hp : p.Prime) (cop : a.Coprime p)
    (half : (a : ℤ) ≤ 2 * PS a) (e : ℕ) : ((a * p^e : ℕ) : ℤ) ≤ 2 * PS (a * p^e) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  induction e with
  | zero => simpa using half
  | succ j ih =>
    rw [ps_succ hp cop j]
    have e1 : ((a * p^(j+1) : ℕ) : ℤ) = p * ((a * p^j : ℕ) : ℤ) := by push_cast; ring
    rw [e1]
    nlinarith

/-- Iterated lift: the certificate on `a` passes to `a * u` for every coprime `u` whose primes
are odd and small against the certified width. -/
theorem cert_mul_coprime {L g : ℤ} (u : ℕ) :
    ∀ a : ℕ, 0 < a → Cert a L g → (a : ℤ) ≤ 2 * PS a → a.Coprime u → u ≠ 0 →
      (∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1) →
      Cert (a * u) L g ∧ PS a ≤ PS (a * u) ∧ ((a * u : ℕ) : ℤ) ≤ 2 * PS (a * u) := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => intro a _ _ _ _ h; exact absurd rfl h
  | prime_pow p n hp =>
    intro a ha c half cop _ hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using ⟨c, half⟩
    have cop' : a.Coprime p := (Nat.coprime_pow_right_iff hn a p).mp cop
    have hmem : p ∈ (p^n).primeFactors := by
      rw [Nat.primeFactors_prime_pow hn.ne' hp]; exact Finset.mem_singleton_self p
    obtain ⟨h3, hw⟩ := hu p hmem
    have h3' : (3 : ℤ) ≤ p := by exact_mod_cast h3
    have hL := c.hL
    have hg := c.hg
    have hsz := c.size
    have hPbig : L + g ≤ PS a := by nlinarith
    have ov : (a : ℤ) + 2*L ≤ PS a + p * PS a + 1 := by nlinarith
    obtain ⟨c', hm⟩ := cert_mul_prime_pow ha hp cop' c hw ov n
    exact ⟨c', hm, half_mul_prime_pow hp cop' half n⟩
  | coprime m n hm hn hmn ihm ihn =>
    intro a ha c half cop _ hu
    have copm : a.Coprime m := Nat.Coprime.coprime_mul_right_right (by simpa [mul_comm] using cop)
    have copn : a.Coprime n := Nat.Coprime.coprime_mul_left_right cop
    have m0 : m ≠ 0 := by omega
    have n0 : n ≠ 0 := by omega
    have pf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors := Nat.primeFactors_mul m0 n0
    obtain ⟨c1, hP1, half1⟩ := ihm a ha c half copm m0
      (fun p hp => hu p (by rw [pf]; exact Finset.mem_union_left _ hp))
    obtain ⟨c2, hP2, half2⟩ := ihn (a * m) (Nat.mul_pos ha (by omega)) c1 half1
      (Nat.Coprime.mul_left copn hmn) n0
      (fun p hp => by
        obtain ⟨h3, hw⟩ := hu p (by rw [pf]; exact Finset.mem_union_right _ hp)
        exact ⟨h3, by linarith⟩)
    rw [← mul_assoc]
    exact ⟨c2, le_trans hP1 hP2, half2⟩

/-- What the leaf hypotheses on `b = a * u` say at the prefix `a`: the excess is a bad value
of `a`. `noInterval`, `missing`, `divides` are the leaf hypotheses with `b = a * u`. -/
theorem bad_at_prefix {a u : ℕ} {L g E : ℤ} (ha : 0 < a) (c : Cert a L g)
    (half : (a : ℤ) ≤ 2 * PS a) (cop : a.Coprime u) (hu0 : u ≠ 0)
    (hu : ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1)
    (noInterval : Cert (a * u) L g →
      E < L ∧ ((Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) : ℕ) : ℤ) < L)
    (missing : ¬ ∃ s ⊆ (a * u).divisors, (∑ d ∈ s, (d : ℤ)) = E)
    (divides : ((Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) : ℕ) : ℤ) ∣ E) :
    E < L ∧ ((Nat.gcd (sigma 1 a) (2 * a) : ℕ) : ℤ) ∣ E ∧
      ((Nat.gcd (sigma 1 a) (2 * a) : ℕ) : ℤ) < L ∧
      ¬ ∃ s ⊆ a.divisors, (∑ d ∈ s, (d : ℤ)) = E := by
  obtain ⟨hE, hG⟩ := noInterval (cert_mul_coprime u a ha c half cop hu0 hu).1
  have hdvd : Nat.gcd (sigma 1 a) (2 * a) ∣ Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
      ((Nat.gcd_dvd_right _ _).trans ⟨u, by ring⟩)
  have hpos : 0 < Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) :=
    Nat.gcd_pos_of_pos_right _ (by positivity)
  refine ⟨hE, (Int.natCast_dvd_natCast.mpr hdvd).trans divides, ?_, ?_⟩
  · have : ((Nat.gcd (sigma 1 a) (2 * a) : ℕ) : ℤ) ≤ (Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) : ℕ) := by
      exact_mod_cast Nat.le_of_dvd hpos hdvd
    linarith
  · rintro ⟨s, hs, hsum⟩
    exact missing ⟨s, hs.trans (Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_right a u)), hsum⟩


theorem bridge_core {a u m B p : ℕ} {L g : ℤ} (i : ℕ) (hg : 0 ≤ g)
    (hp : p ∈ u.primeFactors) (hodd : Odd (a * u * m))
    (hlt : a * p^(i+1) < a * (B+1)^(i+1))
    (hB : (B : ℤ) * g ≤ PS a - 2*L + 1) :
    3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdu := Nat.dvd_of_mem_primeFactors hp
  constructor
  · have h2 := hpr.two_le
    rcases Nat.lt_or_ge 2 p with h | h
    · omega
    · have : p = 2 := by omega
      subst this
      obtain ⟨c, hc⟩ : 2 ∣ a * u * m := (hdu.mul_left a).mul_right m
      have := Nat.odd_iff.mp hodd
      omega
  · have h1 : p^(i+1) < (B+1)^(i+1) := Nat.lt_of_mul_lt_mul_left hlt
    have h2 : p < B + 1 := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h1
    have h3 : (p : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp h2
    nlinarith

/-- Repeated leaf: `n = a * u * q^k`, `k ≥ 2`, primes of `u` below `q`. One cube cutoff on the
frozen prefix `a` gives the width condition for every prime of `u`. -/
theorem repeated_bridge {a u q k B : ℕ} {L g : ℤ} (hg : 0 ≤ g) (hk : 2 ≤ k)
    (hq : ∀ p ∈ u.primeFactors, p < q) (hn : a * u * q^k < 10^21)
    (hodd : Odd (a * u * q^k)) (cut : 10^21 ≤ a * (B+1)^3)
    (hB : (B : ℤ) * g ≤ PS a - 2*L + 1) :
    ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1 := by
  intro p hp
  refine bridge_core 2 hg hp hodd ?_ hB
  have hpq := hq p hp
  have hpu : p ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => by subst h; simp at hp))
    (Nat.dvd_of_mem_primeFactors hp)
  have hpow : q^2 ≤ q^k := Nat.pow_le_pow_right (by omega) hk
  have h1 : a * p * q^2 ≤ a * u * q^k := Nat.mul_le_mul (Nat.mul_le_mul_left a hpu) hpow
  have h2 : p^3 ≤ p * q^2 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left p (Nat.pow_le_pow_left hpq.le 2)
  have h3 : a * p^3 ≤ a * p * q^2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left a h2
  exact lt_of_le_of_lt (h3.trans h1) (lt_of_lt_of_le hn cut)

/-- Simple leaf: `n = a * u * q`, primes of `u` below `q`, square cutoff. -/
theorem simple_bridge {a u q B : ℕ} {L g : ℤ} (hg : 0 ≤ g)
    (hq : ∀ p ∈ u.primeFactors, p < q) (hn : a * u * q < 10^21)
    (hodd : Odd (a * u * q)) (cut : 10^21 ≤ a * (B+1)^2)
    (hB : (B : ℤ) * g ≤ PS a - 2*L + 1) :
    ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1 := by
  intro p hp
  refine bridge_core 1 hg hp hodd ?_ hB
  have hpq := hq p hp
  have hpu : p ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => by subst h; simp at hp))
    (Nat.dvd_of_mem_primeFactors hp)
  have h1 : a * p * q ≤ a * u * q := Nat.mul_le_mul (Nat.mul_le_mul_left a hpu) le_rfl
  have h2 : p^2 ≤ p * q := by
    rw [pow_two]; exact Nat.mul_le_mul_left p hpq.le
  have h3 : a * p^2 ≤ a * p * q := by rw [mul_assoc]; exact Nat.mul_le_mul_left a h2
  exact lt_of_le_of_lt (h3.trans h1) (lt_of_lt_of_le hn cut)

end OMA.C2Lift


namespace OMA.Codex470Interval

structure Interval where
  lo : ℕ
  hi : ℕ
  deriving Repr

def Reach (weights : List ℕ) (n : ℕ) : Prop :=
  ∃ selected : List ℕ, selected.Sublist weights ∧ selected.sum = n

def Covered (weights : List ℕ) (r : Interval) : Prop :=
  ∀ n, r.lo ≤ n → n ≤ r.hi → Reach weights n

def shift (d : ℕ) (r : Interval) : Interval := ⟨r.lo + d, r.hi + d⟩

def mergeRanges : ℕ → List Interval → List Interval → List Interval
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | fuel + 1, r :: rs, s :: ss =>
      if r.lo ≤ s.lo then r :: mergeRanges fuel rs (s :: ss)
      else s :: mergeRanges fuel (r :: rs) ss

theorem mem_mergeRanges {fuel : ℕ} {a b : List Interval} {r : Interval}
    (h : r ∈ mergeRanges fuel a b) : r ∈ a ∨ r ∈ b := by
  induction fuel generalizing a b with
  | zero => exact List.mem_append.mp h
  | succ fuel ih =>
      cases a with
      | nil => exact Or.inr h
      | cons x xs =>
          cases b with
          | nil => exact Or.inl h
          | cons y ys =>
              by_cases order : x.lo ≤ y.lo
              · simp only [mergeRanges, if_pos order, List.mem_cons] at h
                rcases h with rfl | h
                · simp
                · exact (ih h).imp (fun h ↦ by simp [h]) id
              · simp only [mergeRanges, if_neg order, List.mem_cons] at h
                rcases h with rfl | h
                · simp
                · exact (ih h).imp id (fun h ↦ by simp [h])

def coalesce (r : Interval) : List Interval → List Interval
  | [] => [r]
  | s :: rest =>
      if r.lo ≤ s.hi + 1 ∧ s.lo ≤ r.hi + 1 then
        coalesce ⟨min r.lo s.lo, max r.hi s.hi⟩ rest
      else r :: coalesce s rest

theorem covered_coalesce {weights : List ℕ} {r : Interval} {ranges : List Interval}
    (hr : Covered weights r) (hs : ∀ s ∈ ranges, Covered weights s) :
    ∀ s ∈ coalesce r ranges, Covered weights s := by
  induction ranges generalizing r with
  | nil =>
      intro s h
      simp [coalesce] at h
      exact h ▸ hr
  | cons s rest ih =>
      have hhead : Covered weights s := hs s (by simp)
      have htail : ∀ t ∈ rest, Covered weights t := fun t ht ↦ hs t (by simp [ht])
      intro t ht
      by_cases overlap : r.lo ≤ s.hi + 1 ∧ s.lo ≤ r.hi + 1
      · simp only [coalesce, if_pos overlap] at ht
        apply ih _ htail t ht
        intro n hlo hhi
        change min r.lo s.lo ≤ n at hlo
        change n ≤ max r.hi s.hi at hhi
        by_cases inside : r.lo ≤ n ∧ n ≤ r.hi
        · exact hr n inside.1 inside.2
        · exact hhead n (by omega) (by omega)
      · simp only [coalesce, if_neg overlap, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hr
        · exact ih hhead htail t ht

theorem covered_cons {weights : List ℕ} {r : Interval} (d : ℕ)
    (hr : Covered weights r) : Covered (d :: weights) r := by
  intro n lo hi
  obtain ⟨s, hsub, hsum⟩ := hr n lo hi
  exact ⟨s, hsub.cons d, hsum⟩

theorem covered_shift_cons {weights : List ℕ} {r : Interval} (d : ℕ)
    (hr : Covered weights r) : Covered (d :: weights) (shift d r) := by
  intro n lo hi
  change r.lo + d ≤ n at lo
  change n ≤ r.hi + d at hi
  obtain ⟨s, hsub, hsum⟩ := hr (n - d) (by omega) (by omega)
  exact ⟨d :: s, hsub.cons_cons d, by simp only [List.sum_cons, hsum]; omega⟩

def addShifts (d : ℕ) (source : List Interval) : List Interval :=
  match mergeRanges (2 * source.length) source (source.map (shift d)) with
  | [] => []
  | r :: rest => coalesce r rest

theorem covered_addShifts {weights : List ℕ} {source : List Interval} (d : ℕ)
    (hs : ∀ r ∈ source, Covered weights r) :
    ∀ r ∈ addShifts d source, Covered (d :: weights) r := by
  have covered : ∀ r ∈ mergeRanges (2 * source.length) source (source.map (shift d)),
      Covered (d :: weights) r := by
    intro r hr
    rcases mem_mergeRanges hr with h | h
    · exact covered_cons d (hs r h)
    · obtain ⟨s, hm, rfl⟩ := List.mem_map.mp h
      exact covered_shift_cons d (hs s hm)
  unfold addShifts
  cases h : mergeRanges (2 * source.length) source (source.map (shift d)) with
  | nil => simp
  | cons r rest =>
      rw [h] at covered
      exact covered_coalesce (covered _ (by simp)) (fun s hs' ↦ covered s (by simp [hs']))

/-- Merge intervals for sums of distinct entries. Supply the largest weights first. -/
def attainable : List ℕ → List Interval
  | [] => [⟨0, 0⟩]
  | d :: rest => addShifts d (attainable rest)

theorem attainable_covered (weights : List ℕ) :
    ∀ r ∈ attainable weights, Covered weights r := by
  induction weights with
  | nil =>
      intro r hr n hlo hhi
      have h : r = ⟨0, 0⟩ := by simpa [attainable] using hr
      subst r
      change n ≤ 0 at hhi
      exact ⟨[], .slnil, by simp; omega⟩
  | cons d rest ih =>
      exact covered_addShifts d ih

/-- Check that the covered intervals bridge the gaps from the current endpoint to total. -/
def gapOK (g total : ℕ) : ℕ → List Interval → Bool
  | previous, [] => decide (total ≤ previous)
  | previous, r :: rest =>
      decide (r.lo ≤ r.hi ∧ r.lo ≤ previous + g) &&
        gapOK g total (max previous r.hi) rest

theorem gapOK_sound {weights : List ℕ} {g total : ℕ} {ranges : List Interval}
    (hg : 1 ≤ g) (hr : ∀ r ∈ ranges, Covered weights r) {previous k : ℕ}
    (hP : previous ≤ k) (hK : k < total) (prev : Reach weights previous)
    (checked : gapOK g total previous ranges = true) :
    ∃ j, Reach weights j ∧ j ≤ k ∧ k < j + g := by
  induction ranges generalizing previous with
  | nil =>
      simp only [gapOK, decide_eq_true_eq] at checked
      omega
  | cons r rest ih =>
      simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq] at checked
      by_cases hlo : k < r.lo
      · exact ⟨previous, prev, hP, by have := checked.1.2; omega⟩
      have hc : Covered weights r := hr r (by simp)
      by_cases hhi : k ≤ r.hi
      · exact ⟨k, hc k (by omega) hhi, le_rfl, by omega⟩
      have hm : Reach weights (max previous r.hi) := by
        rcases le_total previous r.hi with h | h
        · rw [max_eq_right h]
          exact hc _ checked.1.1 le_rfl
        · rwa [max_eq_left h]
      exact ih (fun s hs ↦ hr s (by simp [hs])) (by omega) hm checked.2

def contains (ranges : List Interval) (lo hi : ℕ) : Bool :=
  ranges.any fun r ↦ decide (r.lo ≤ lo ∧ hi ≤ r.hi)

theorem contains_sound {weights : List ℕ} {ranges : List Interval} {lo hi : ℕ}
    (hr : ∀ r ∈ ranges, Covered weights r) (h : contains ranges lo hi = true) :
    ∀ n, lo ≤ n → n ≤ hi → Reach weights n := by
  obtain ⟨r, hm, hb⟩ := List.any_eq_true.mp h
  have hbound : r.lo ≤ lo ∧ hi ≤ r.hi := of_decide_eq_true hb
  exact fun n hn hn' ↦ hr r hm n (hbound.1.trans hn) (hn'.trans hbound.2)

def boundedMask (keep : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: rest =>
      let bits := boundedMask keep rest
      (bits ||| (bits <<< d)) &&& ((1 <<< keep) - 1)

theorem boundedMask_sound {keep n : ℕ} {weights : List ℕ}
    (h : (boundedMask keep weights).testBit n = true) : Reach weights n := by
  induction weights generalizing n with
  | nil =>
      have hn : n = 0 := by simpa [boundedMask, Nat.testBit_one_eq_true_iff_self_eq_zero] using h
      exact ⟨[], .slnil, by simp [hn]⟩
  | cons d rest ih =>
      simp only [boundedMask, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true,
        Bool.or_eq_true, Nat.testBit_shiftLeft, decide_eq_true_eq] at h
      rcases h.1 with h | ⟨hd, h⟩
      · obtain ⟨xs, hs, hx⟩ := ih h
        exact ⟨xs, hs.cons d, hx⟩
      · obtain ⟨xs, hs, hx⟩ := ih h
        exact ⟨d :: xs, hs.cons_cons d, by simp only [List.sum_cons, hx]; omega⟩

def checkCert (weights : List ℕ) (L g : ℕ) : Bool :=
  let total := weights.sum
  let ranges := attainable weights
  decide (1 ≤ L ∧ 1 ≤ g ∧ (2 * g + 1) * (2 * L + 8 * g + 8) ≤ total) &&
    contains ranges L (total - L) && gapOK g total 0 ranges

structure Checked (weights : List ℕ) (L g : ℕ) : Prop where
  hL : 1 ≤ L
  hg : 1 ≤ g
  size : (2 * g + 1) * (2 * L + 8 * g + 8) ≤ weights.sum
  central : ∀ n, L ≤ n → n ≤ weights.sum - L → Reach weights n
  gap : ∀ k, k < weights.sum → ∃ j, Reach weights j ∧ j ≤ k ∧ k < j + g

theorem checkCert_sound {weights : List ℕ} {L g : ℕ}
    (h : checkCert weights L g = true) : Checked weights L g := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hL, hg, hsize⟩, hcentral⟩, hgap⟩
  exact ⟨hL, hg, hsize, contains_sound (attainable_covered weights) hcentral,
    fun k hk ↦ gapOK_sound hg (attainable_covered weights) (Nat.zero_le k) hk
      ⟨[], List.nil_sublist _, rfl⟩ hgap⟩

def certificateMargins (weights : List ℕ) : Option (ℕ × ℕ) := do
  let ranges := attainable weights
  let total := weights.sum
  let middle ← ranges.find? (fun r ↦ decide (r.lo ≤ total / 2 ∧ (total + 1) / 2 ≤ r.hi))
  let L := max 1 (max middle.lo (total - middle.hi))
  let g := (ranges.foldl (fun (previous, gap) r ↦
    (max previous r.hi, max gap (r.lo - previous))) (0, 1)).2
  if (2 * g + 1) * (2 * L + 8 * g + 8) ≤ total then some (L, g) else none

open scoped Pointwise in
def factorDivisors : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p, e) :: rest => ((Finset.range (e + 1)).image (p ^ ·)) * factorDivisors rest

def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * factorValue rest

theorem factorValue_ne_zero {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) : factorValue factors ≠ 0 := by
  induction factors with
  | nil => decide
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      exact mul_ne_zero (pow_ne_zero _ (prime (p, e) (by simp)).ne_zero)
        (ih fun f hf ↦ prime f (by simp [hf]))

open scoped Pointwise in
theorem factorDivisors_correct {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) :
    factorDivisors factors = (factorValue factors).divisors := by
  induction factors with
  | nil => simp [factorDivisors, factorValue]
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      have hp : p.Prime := prime (p, e) (by simp)
      simp only [factorValue, factorDivisors, Nat.divisors_mul,
        ih (fun f hf ↦ prime f (by simp [hf])), Nat.divisors_prime_pow hp]
      rw [Finset.map_eq_image]
      rfl

def divisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
      let tail := divisorList rest
      (List.range (e + 1)).flatMap fun i ↦ tail.map (p ^ i * ·)

def divisorsUpTo : List (ℕ × ℕ) → ℕ → List ℕ
  | [], limit => if limit = 0 then [] else [1]
  | (p, e) :: rest, limit =>
      (List.range (e + 1)).flatMap fun i ↦
        let value := p ^ i
        if value = 0 ∨ limit < value then []
        else (divisorsUpTo rest (limit / value)).map (value * ·)

theorem divisorList_pos {factors : List (ℕ × ℕ)} {d : ℕ}
    (positive : ∀ f ∈ factors, 0 < f.1) (hd : d ∈ divisorList factors) : 0 < d := by
  induction factors generalizing d with
  | nil =>
      simp [divisorList] at hd
      omega
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      simp only [divisorList, List.mem_flatMap, List.mem_range, List.mem_map] at hd
      obtain ⟨i, _, z, hz, rfl⟩ := hd
      exact Nat.mul_pos (pow_pos (positive (p, e) (by simp)) i)
        (ih (fun f hf ↦ positive f (by simp [hf])) hz)

theorem mem_divisorsUpTo {factors : List (ℕ × ℕ)} {limit d : ℕ}
    (positive : ∀ f ∈ factors, 0 < f.1) :
    d ∈ divisorsUpTo factors limit ↔ d ∈ divisorList factors ∧ d ≤ limit := by
  induction factors generalizing limit d with
  | nil =>
      by_cases h : limit = 0 <;> simp [divisorsUpTo, divisorList, h] <;> omega
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      have hp : 0 < p := positive (p, e) (by simp)
      have tail : ∀ f ∈ rest, 0 < f.1 := fun f hf ↦ positive f (by simp [hf])
      simp only [divisorsUpTo, divisorList, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, hd⟩
        have hpow : 0 < p ^ i := pow_pos hp _
        have hle : p ^ i ≤ limit := by
          by_contra hn
          simp [show limit < p ^ i by omega] at hd
        simp only [hpow.ne', not_lt_of_ge hle, or_false, if_false, List.mem_map] at hd
        obtain ⟨z, hz, rfl⟩ := hd
        obtain ⟨hz, hz'⟩ := (ih tail).mp hz
        exact ⟨⟨i, hi, z, hz, rfl⟩, by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hpow).mp hz'⟩
      · rintro ⟨⟨i, hi, z, hz, rfl⟩, hfit⟩
        have hpow : 0 < p ^ i := pow_pos hp _
        have hle : p ^ i ≤ limit := by
          have := Nat.mul_le_mul_left (p ^ i) (divisorList_pos tail hz)
          simpa using this.trans hfit
        refine ⟨i, hi, ?_⟩
        simp only [hpow.ne', not_lt_of_ge hle, or_false, if_false, List.mem_map]
        exact ⟨z, (ih tail).mpr ⟨hz, (Nat.le_div_iff_mul_le hpow).mpr (by rwa [Nat.mul_comm])⟩, rfl⟩

open scoped Pointwise in
theorem mem_divisorList {factors : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ divisorList factors ↔ d ∈ factorDivisors factors := by
  induction factors generalizing d with
  | nil => simp [divisorList, factorDivisors]
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      simp only [divisorList, factorDivisors, List.mem_flatMap, List.mem_range,
        List.mem_map, Finset.mem_mul, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, z, hz, rfl⟩
        exact ⟨p ^ i, ⟨i, hi, rfl⟩, z, ih.mp hz, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, z, hz, rfl⟩
        exact ⟨i, hi, z, ih.mpr hz, rfl⟩

def mergeDescending : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if y ≤ x then x :: mergeDescending fuel xs (y :: ys)
    else y :: mergeDescending fuel (x :: xs) ys

theorem mem_mergeDescending {d : ℕ} (fuel : ℕ) (xs ys : List ℕ) :
    d ∈ mergeDescending fuel xs ys ↔ d ∈ xs ∨ d ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeDescending]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeDescending]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeDescending]
      | cons y ys =>
        by_cases h : y ≤ x <;>
          simp [mergeDescending, h, ih, or_assoc, or_left_comm]

theorem pairwise_mergeDescending {fuel : ℕ} {xs ys : List ℕ}
    (h : xs.length + ys.length ≤ fuel) (hx : xs.Pairwise (· ≥ ·))
    (hy : ys.Pairwise (· ≥ ·)) : (mergeDescending fuel xs ys).Pairwise (· ≥ ·) := by
  induction fuel generalizing xs ys with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hys : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hxs, hys, mergeDescending]
  | succ fuel ih =>
    cases xs with
    | nil => simpa [mergeDescending] using hy
    | cons x xs =>
      cases ys with
      | nil => simpa [mergeDescending] using hx
      | cons y ys =>
        obtain ⟨hxl, hxt⟩ := List.pairwise_cons.mp hx
        obtain ⟨hyl, hyt⟩ := List.pairwise_cons.mp hy
        simp only [List.length_cons] at h
        by_cases hxy : y ≤ x
        · rw [mergeDescending, if_pos hxy, List.pairwise_cons]
          refine ⟨?_, ih (by simp only [List.length_cons]; omega) hxt hy⟩
          intro d hd
          rcases (mem_mergeDescending _ _ _).mp hd with hdx | hdy
          · exact hxl d hdx
          · rcases List.mem_cons.mp hdy with rfl | hm
            · exact hxy
            · exact (hyl d hm).trans hxy
        · rw [mergeDescending, if_neg hxy, List.pairwise_cons]
          refine ⟨?_, ih (by simp only [List.length_cons]; omega) hx hyt⟩
          intro d hd
          rcases (mem_mergeDescending _ _ _).mp hd with hdx | hdy
          · rcases List.mem_cons.mp hdx with rfl | hm
            · omega
            · exact (hxl d hm).trans (by omega)
          · exact hyl d hdy

def sortDescending : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | fuel + 1, xs =>
    if xs.length ≤ 1 then xs
    else
      let mid := xs.length / 2
      let left := sortDescending fuel (xs.take mid)
      let right := sortDescending fuel (xs.drop mid)
      mergeDescending (left.length + right.length) left right

theorem mem_sortDescending {d : ℕ} (fuel : ℕ) (xs : List ℕ) :
    d ∈ sortDescending fuel xs ↔ d ∈ xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : xs.length ≤ 1
    · simp [sortDescending, h]
    · simp only [sortDescending, if_neg h, mem_mergeDescending, ih, ← List.mem_append,
        List.take_append_drop]

theorem pairwise_sortDescending {fuel : ℕ} {xs : List ℕ} (h : xs.length ≤ fuel) :
    (sortDescending fuel xs).Pairwise (· ≥ ·) := by
  induction fuel generalizing xs with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [sortDescending, hxs]
  | succ fuel ih =>
    by_cases hh : xs.length ≤ 1
    · rw [sortDescending, if_pos hh]
      cases xs with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys => simp at hh
    · rw [sortDescending, if_neg hh]
      apply pairwise_mergeDescending le_rfl
      · apply ih
        rw [List.length_take]
        omega
      · apply ih
        rw [List.length_drop]
        omega

def adjacentUnique : List ℕ → List ℕ
  | x :: y :: xs =>
    if x = y then adjacentUnique (y :: xs) else x :: adjacentUnique (y :: xs)
  | xs => xs

@[simp] theorem mem_adjacentUnique {x : ℕ} (xs : List ℕ) :
    x ∈ adjacentUnique xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      by_cases h : a = b
      · simp [adjacentUnique, h, ih]
      · simp [adjacentUnique, h, ih]

theorem nodup_adjacentUnique (xs : List ℕ) (h : xs.Pairwise (· ≥ ·)) :
    (adjacentUnique xs).Nodup := by
  induction xs with
  | nil => simp [adjacentUnique]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjacentUnique]
    | cons y ys =>
      by_cases he : x = y
      · rw [adjacentUnique, if_pos he]
        exact ih (List.pairwise_cons.mp h).2
      · rw [adjacentUnique, if_neg he, List.nodup_cons]
        refine ⟨?_, ih (List.pairwise_cons.mp h).2⟩
        intro hx
        have hm := (mem_adjacentUnique _).mp hx
        have hy := (List.pairwise_cons.mp h).1 y (by simp)
        rcases List.mem_cons.mp hm with hxy | hxs
        · exact he hxy
        · have hle := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 x hxs
          exact he (Nat.le_antisymm hle hy)

/-- Descending sort with duplicates removed in one linear pass after merging. -/
def sortedUnique (xs : List ℕ) : List ℕ :=
  adjacentUnique (sortDescending xs.length xs)

@[simp] theorem mem_sortedUnique {d : ℕ} (xs : List ℕ) :
    d ∈ sortedUnique xs ↔ d ∈ xs := by simp [sortedUnique, mem_sortDescending]

theorem nodup_sortedUnique (xs : List ℕ) : (sortedUnique xs).Nodup :=
  nodup_adjacentUnique _ (pairwise_sortDescending le_rfl)

/-- Generate proper divisors from the given exponents using kernel-reducible list operations. -/
def weightsOf (factors : List (ℕ × ℕ)) : List ℕ :=
  sortedUnique ((divisorList factors).filter (· != factorValue factors))

theorem weightsOf_nodup (factors : List (ℕ × ℕ)) : (weightsOf factors).Nodup :=
  nodup_sortedUnique _

theorem weightsOf_correct {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) :
    (weightsOf factors).toFinset = (factorValue factors).properDivisors := by
  have he : (factorDivisors factors).erase (factorValue factors) =
      (factorValue factors).properDivisors := by
    rw [factorDivisors_correct prime, ← Nat.insert_self_properDivisors (factorValue_ne_zero prime),
      Finset.erase_insert Nat.self_notMem_properDivisors]
  rw [← he]
  ext d
  simp only [weightsOf, List.mem_toFinset, mem_sortedUnique,
    List.mem_filter, bne_iff_ne, mem_divisorList, Finset.mem_erase, and_comm]

theorem reach_toFinset {weights : List ℕ} {value : ℕ} (hw : weights.Nodup)
    (h : Reach weights value) :
    ∃ s ⊆ weights.toFinset, ∑ d ∈ s, d = value := by
  obtain ⟨selected, hsub, hsum⟩ := h
  refine ⟨selected.toFinset, ?_, ?_⟩
  · intro d hd
    exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hd))
  · change ∑ d ∈ selected.toFinset, id d = value
    rw [List.sum_toFinset _ (hsub.nodup hw), List.map_id]
    exact hsum

theorem weightsOf_sum {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) :
    (weightsOf factors).sum = ∑ d ∈ (factorValue factors).properDivisors, d := by
  rw [← weightsOf_correct prime]
  change _ = ∑ d ∈ (weightsOf factors).toFinset, id d
  rw [List.sum_toFinset _ (weightsOf_nodup factors), List.map_id]

theorem reach_weightsOf {factors : List (ℕ × ℕ)} {n : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : Reach (weightsOf factors) n) :
    ∃ s ⊆ (factorValue factors).properDivisors, (∑ d ∈ s, (d : ℤ)) = n := by
  obtain ⟨s, hs, hn⟩ := reach_toFinset (weightsOf_nodup factors) h
  exact ⟨s, by simpa only [weightsOf_correct prime] using hs, by
    rw [← Nat.cast_sum, hn]⟩

def weightsUpTo (factors : List (ℕ × ℕ)) (limit : ℕ) : List ℕ :=
  sortedUnique (divisorsUpTo factors limit)

theorem reach_weightsUpTo {factors : List (ℕ × ℕ)} {limit n : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : Reach (weightsUpTo factors limit) n) :
    ∃ s ⊆ (factorValue factors).divisors, ∑ d ∈ s, d = n := by
  have hnd : (weightsUpTo factors limit).Nodup :=
    nodup_sortedUnique _
  obtain ⟨s, hs, hn⟩ := reach_toFinset hnd h
  refine ⟨s, ?_, hn⟩
  intro d hd
  have hw := List.mem_toFinset.mp (hs hd)
  simp only [weightsUpTo, mem_sortedUnique] at hw
  have hm := ((mem_divisorsUpTo (fun f hf ↦ (prime f hf).pos)).mp hw).1
  rwa [← factorDivisors_correct prime, ← mem_divisorList]

theorem contains_properDivisors_sound {factors : List (ℕ × ℕ)} {e : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime)
    (h : contains (attainable ((weightsOf factors).filter (· ≤ e))) e e = true) :
    ∃ s ⊆ (factorValue factors).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e := by
  have sub : ((weightsOf factors).filter (· ≤ e)).Sublist (weightsOf factors) :=
    List.filter_sublist
  obtain ⟨s, hs, hsum⟩ := reach_toFinset (sub.nodup (weightsOf_nodup factors))
    (contains_sound (attainable_covered _) h e le_rfl le_rfl)
  refine ⟨s, ?_, hsum⟩
  intro d hd
  obtain ⟨hm, hle⟩ := List.mem_filter.mp (List.mem_toFinset.mp (hs hd))
  exact Finset.mem_filter.mpr ⟨by rwa [← weightsOf_correct prime, List.mem_toFinset],
    of_decide_eq_true hle⟩

def seed (factors : List (ℕ × ℕ)) : Option (ℕ × ℕ) := do
  let weights := weightsOf factors
  let (L, g) ← certificateMargins weights
  if checkCert weights L g then some (L, g) else none

theorem seed_sound {factors : List (ℕ × ℕ)} {L g : ℕ} (h : seed factors = some (L, g)) :
    Checked (weightsOf factors) L g := by
  unfold seed at h
  cases hmargin : certificateMargins (weightsOf factors) with
  | none => simp [hmargin] at h
  | some pair =>
      rcases pair with ⟨a, b⟩
      by_cases hc : checkCert (weightsOf factors) a b
      · simp [hmargin, hc] at h
        exact h.1 ▸ h.2 ▸ checkCert_sound hc
      · simp [hmargin, hc] at h

end OMA.Codex470Interval


namespace OMA.Codex470Interval

theorem checked_lift {factors : List (ℕ × ℕ)} {L g : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : Checked (weightsOf factors) L g) :
    C2Lift.Cert (factorValue factors) L g := by
  have total : (↑(weightsOf factors).sum : ℤ) = C2Lift.PS (factorValue factors) := by
    rw [weightsOf_sum prime, Nat.cast_sum]
    rfl
  have hm : L ≤ (weightsOf factors).sum := by
    calc
      L ≤ 2 * L + 8 * g + 8 := by omega
      _ ≤ (2 * g + 1) * (2 * L + 8 * g + 8) := by
        simp
      _ ≤ _ := h.size
  refine ⟨by exact_mod_cast h.hL, by exact_mod_cast h.hg, ?_, ?_, ?_⟩
  · rw [← total]
    exact_mod_cast h.size
  · intro y hlo hhi
    have hnonneg : 0 ≤ y := by have := h.hL; omega
    have hy : (↑y.toNat : ℤ) = y := Int.toNat_of_nonneg hnonneg
    have hnlo : L ≤ y.toNat := by omega
    have hnhi : y.toNat ≤ (weightsOf factors).sum - L := by omega
    rw [← hy]
    exact reach_weightsOf prime (h.central _ hnlo hnhi)
  · intro k hlo hhi
    have hk : (↑k.toNat : ℤ) = k := Int.toNat_of_nonneg hlo
    have hb : k.toNat < (weightsOf factors).sum := by omega
    obtain ⟨i, hi, hi_le, hi_lt⟩ := h.gap _ hb
    exact ⟨i, reach_weightsOf prime hi, by omega, by omega⟩

theorem seed_lift {factors : List (ℕ × ℕ)} {L g : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : seed factors = some (L, g)) :
    C2Lift.Cert (factorValue factors) L g :=
  checked_lift prime (seed_sound h)

end OMA.Codex470Interval


namespace OMA.Codex470Interval

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: rest =>
      let mask := subsetMask rest
      mask ||| (mask <<< d)

theorem reach_of_testBit {weights : List ℕ} {n : ℕ}
    (h : (subsetMask weights).testBit n = true) : Reach weights n := by
  induction weights generalizing n with
  | nil =>
      have hn : n = 0 := by simpa [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] using h
      exact ⟨[], .slnil, by simp [hn]⟩
  | cons d rest ih =>
      simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hd, hn⟩
      · obtain ⟨xs, hs, hx⟩ := ih h
        exact ⟨xs, hs.cons d, hx⟩
      · obtain ⟨xs, hs, hx⟩ := ih hn
        exact ⟨d :: xs, hs.cons_cons d, by simp only [List.sum_cons, hx]; omega⟩

-- The bit range check follows the interval checker in codex-terra's Eleven-v3.lean.
def checkBitsRange (bits lo hi : ℕ) : Bool :=
  let width := hi - lo + 1
  let mask := (1 <<< width) - 1
  ((bits >>> lo) &&& mask) == mask

theorem testBit_of_checkBitsRange {bits lo hi n : ℕ}
    (h : checkBitsRange bits lo hi = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    bits.testBit n = true := by
  simp only [checkBitsRange, beq_iff_eq] at h
  have hb := congrArg (fun k ↦ k.testBit (n - lo)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at hb
  have hlt : n - lo < hi - lo + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at hb
  rwa [show lo + (n - lo) = n by omega] at hb

def smear (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => smear bits g ||| (bits <<< g)

theorem testBit_of_smear {bits n g : ℕ} (h : (smear bits g).testBit n = true) :
    ∃ i, i ≤ n ∧ i < g ∧ bits.testBit (n - i) = true := by
  induction g with
  | zero => simp [smear] at h
  | succ g ih =>
      simp only [smear, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hle, hbit⟩
      · obtain ⟨i, hle, hlt, hbit⟩ := ih h
        exact ⟨i, hle, hlt.trans (Nat.lt_succ_self _), hbit⟩
      · exact ⟨g, hle, Nat.lt_succ_self _, hbit⟩

structure Coverage (weights : List ℕ) (L g : ℕ) : Prop where
  central : ∀ n, L ≤ n → n ≤ weights.sum - L → Reach weights n
  gap : ∀ k, k < weights.sum → ∃ j, Reach weights j ∧ j ≤ k ∧ k < j + g

theorem coverage_cons {weights : List ℕ} {d L g : ℕ} (hL : 1 ≤ L)
    (width : 2 * L + d ≤ weights.sum + 1) (cov : Coverage weights L g) :
    Coverage (d :: weights) L g := by
  have shiftReach {n : ℕ} (h : Reach weights n) : Reach (d :: weights) (d + n) := by
    obtain ⟨xs, hs, hx⟩ := h
    exact ⟨d :: xs, hs.cons_cons d, by simp [hx]⟩
  have oldReach {n : ℕ} (h : Reach weights n) : Reach (d :: weights) n := by
    obtain ⟨xs, hs, hx⟩ := h
    exact ⟨xs, hs.cons d, hx⟩
  constructor
  · intro n hnlo hnhi
    simp only [List.sum_cons] at hnhi
    by_cases old : n ≤ weights.sum - L
    · exact oldReach (cov.central n hnlo old)
    · have hx := shiftReach (cov.central (n - d) (by omega) (by omega))
      rwa [show d + (n - d) = n by omega] at hx
  · intro k hk
    simp only [List.sum_cons] at hk
    by_cases old : k < weights.sum
    · obtain ⟨j, hj, hlo, hhi⟩ := cov.gap k old
      exact ⟨j, oldReach hj, hlo, hhi⟩
    · obtain ⟨j, hj, hlo, hhi⟩ := cov.gap (k - d) (by omega)
      exact ⟨d + j, shiftReach hj, by omega, by omega⟩

def greedy (L S : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => decide (2 * L + d ≤ S + 1) && greedy L (d + S) rest

theorem greedy_sound {weights rest : List ℕ} {L g : ℕ} (hL : 1 ≤ L)
    (cov : Coverage weights L g) (h : greedy L weights.sum rest = true) :
    Coverage (rest.reverse ++ weights) L g := by
  induction rest generalizing weights with
  | nil => exact cov
  | cons d rest ih =>
      simp only [greedy, Bool.and_eq_true, decide_eq_true_eq] at h
      have hg := ih (coverage_cons hL h.1 cov) h.2
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hg

def checkFast (weights : List ℕ) (L g seedLength : ℕ) : Bool :=
  let ascending := weights.reverse
  let seed := (ascending.take seedLength).reverse
  let rest := ascending.drop seedLength
  let bits := subsetMask seed
  decide (1 ≤ L ∧ 1 ≤ g ∧ 2 * L ≤ seed.sum ∧ seed.sum ≤ 65536 ∧
    (2 * g + 1) * (2 * L + 8 * g + 8) ≤ weights.sum) &&
    checkBitsRange bits L (seed.sum - L) &&
    checkBitsRange (smear bits g) 0 (seed.sum - 1) && greedy L seed.sum rest

theorem checkFast_sound {weights : List ℕ} {L g seedLength : ℕ}
    (h : checkFast weights L g seedLength = true) : Checked weights L g := by
  simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hL, hg, _, _, hsize⟩, hmiddle⟩, hgap⟩, hgreedy⟩
  set seed := (weights.reverse.take seedLength).reverse with hseed
  set rest := weights.reverse.drop seedLength with hrest
  have base : Coverage seed L g := by
    constructor
    · intro n hn hn'
      exact reach_of_testBit (testBit_of_checkBitsRange hmiddle hn hn')
    · intro k hk
      have hb := testBit_of_checkBitsRange hgap (Nat.zero_le k) (show k ≤ seed.sum - 1 by omega)
      obtain ⟨i, hi, hi', hbit⟩ := testBit_of_smear hb
      exact ⟨k - i, reach_of_testBit hbit, by omega, by omega⟩
  have cover := greedy_sound hL base hgreedy
  have hsum : rest.reverse ++ seed = weights := by
    rw [hseed, hrest, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  rw [hsum] at cover
  exact ⟨hL, hg, hsize, cover.central, cover.gap⟩

end OMA.Codex470Interval


namespace OMA.Codex470Repeated

open Codex470Interval (attainable boundedMask contains factorValue weightsOf weightsUpTo)

structure Power where
  prime : ℕ
  exponent : ℕ
  value : ℕ
  sigma : ℕ
  deriving Repr, Inhabited, DecidableEq

def Power.first (p : ℕ) : Power := ⟨p, 1, p, p + 1⟩

def Power.raise (f : Power) : Power :=
  let value := f.value * f.prime
  ⟨f.prime, f.exponent + 1, value, f.sigma + value⟩

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

def Power.ofExponent (p e : ℕ) : Power := ⟨p, e, p ^ e, geometric p e⟩

theorem Power.first_eq (p : ℕ) : Power.first p = Power.ofExponent p 1 := by
  simp [Power.first, Power.ofExponent, geometric, Nat.add_comm]

theorem Power.raise_eq (p e : ℕ) : (Power.ofExponent p e).raise = Power.ofExponent p (e + 1) := by
  rfl

structure Core where
  value : ℕ
  sigma : ℕ
  powers : List Power
  deriving Repr, DecidableEq

def Core.start : Core := ⟨3, 4, [Power.first 3]⟩
def Core.largest (a : Core) : ℕ := a.powers.head!.prime
def Core.factors (a : Core) : List (ℕ × ℕ) := a.powers.map fun f ↦ (f.prime, f.exponent)
def Core.properSum (a : Core) : ℕ := a.sigma - a.value
def Core.deficit (a : Core) : ℕ := 2 * a.value - a.sigma

def Core.extend (a : Core) (p : ℕ) : Core :=
  ⟨a.value * p, a.sigma * (p + 1), Power.first p :: a.powers⟩

def Core.raise (a : Core) : Core :=
  match a.powers with
  | [] => a
  | f :: rest => ⟨a.value * f.prime, a.sigma / f.sigma * f.raise.sigma, f.raise :: rest⟩

structure Power.Valid (f : Power) : Prop where
  prime : f.prime.Prime
  odd : Odd f.prime
  positiveExponent : 0 < f.exponent
  value_eq : f.value = f.prime ^ f.exponent
  sigma_eq : f.sigma = geometric f.prime f.exponent

theorem Power.valid_first {p : ℕ} (hp : p.Prime) (hood : Odd p) : (Power.first p).Valid := by
  exact ⟨hp, hood, Nat.one_pos, by simp [Power.first], by simp [Power.first, geometric, Nat.add_comm]⟩

theorem Power.Valid.raise {f : Power} (h : f.Valid) : f.raise.Valid := by
  exact ⟨h.prime, h.odd, Nat.succ_pos _, by simp [Power.raise, h.value_eq, pow_succ],
    by simp [Power.raise, geometric, h.sigma_eq, h.value_eq, pow_succ]⟩

theorem geometric_pos (p e : ℕ) : 0 < geometric p e := by
  induction e with
  | zero => exact Nat.one_pos
  | succ e ih => simp only [geometric]; omega

theorem Power.Valid.sigma_pos {f : Power} (h : f.Valid) : 0 < f.sigma :=
  h.sigma_eq ▸ geometric_pos f.prime f.exponent

structure Core.Valid (a : Core) : Prop where
  nonempty : a.powers ≠ []
  ordered : (a.powers.map Power.prime).Pairwise (· > ·)
  validPowers : ∀ f ∈ a.powers, f.Valid
  value_eq : a.value = (a.powers.map Power.value).prod
  sigma_eq : a.sigma = (a.powers.map Power.sigma).prod

theorem Core.start_valid : Core.start.Valid := by
  refine ⟨by decide, by simp [Core.start], ?_, by decide, by decide⟩
  intro f hf
  simp [Core.start] at hf
  subst f
  exact Power.valid_first (by decide) (by decide)

theorem Core.Valid.extend {a : Core} (h : a.Valid) {p : ℕ}
    (hp : p.Prime) (hood : Odd p) (hgt : ∀ f ∈ a.powers, f.prime < p) : (a.extend p).Valid := by
  refine ⟨by simp [Core.extend], ?_, ?_, ?_, ?_⟩
  · simp only [Core.extend, List.map_cons, List.pairwise_cons]
    exact ⟨fun q hq ↦ by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact hgt f hf, h.ordered⟩
  · intro f hf
    simp only [Core.extend, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact Power.valid_first hp hood
    · exact h.validPowers f hf
  · simp [Core.extend, Power.first, h.value_eq, Nat.mul_comm]
  · simp [Core.extend, Power.first, h.sigma_eq, Nat.mul_comm]

theorem Core.Valid.raise {a : Core} (h : a.Valid) : a.raise.Valid := by
  rcases h with ⟨hn, ho, hvalid, hv, hs⟩
  cases hf : a.powers with
  | nil => exact (hn hf).elim
  | cons f rest =>
      have hF : f.Valid := hvalid f (by simp [hf])
      rw [hf] at ho hv hs
      simp only [Core.raise, hf]
      refine ⟨by simp, ho, ?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hF.raise
        · exact hvalid t (by simp [hf, ht])
      · simp only [hv, List.map_cons, List.prod_cons, Power.raise]
        ring
      · simp only [hs, List.map_cons, List.prod_cons, Nat.mul_div_cancel_left _ hF.sigma_pos]
        ring

theorem Core.Valid.factorValue_eq {a : Core} (h : a.Valid) : a.value = factorValue a.factors := by
  rw [h.value_eq, Core.factors]
  have aux : ∀ fs : List Power, (∀ f ∈ fs, f.Valid) →
      (fs.map Power.value).prod = factorValue (fs.map fun f ↦ (f.prime, f.exponent)) := by
    intro fs hp
    induction fs with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, List.prod_cons, factorValue]
        rw [(hp f (by simp)).value_eq, ih (fun t ht ↦ hp t (by simp [ht]))]
  exact aux _ h.validPowers

theorem Core.Valid.factorPrimes {a : Core} (h : a.Valid) : ∀ f ∈ a.factors, f.1.Prime := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  exact (h.validPowers p hp).prime

open ArithmeticFunction in
theorem geometric_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : geometric p e = sigma 1 (p ^ e) := by
  simp only [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
      rw [geometric, ih]
      exact (Finset.sum_range_succ (fun k : ℕ ↦ p ^ k) (e + 1)).symm

open ArithmeticFunction in
theorem powerProducts {fs : List Power} (ordered : (fs.map Power.prime).Pairwise (· > ·))
    (valid : ∀ f ∈ fs, f.Valid) :
    let n := (fs.map Power.value).prod
    0 < n ∧ n.primeFactors = (fs.map Power.prime).toFinset ∧ sigma 1 n = (fs.map Power.sigma).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
      have hf := valid f (by simp)
      have hrest := ih (List.pairwise_cons.mp ordered).2 (fun t ht ↦ valid t (by simp [ht]))
      let n := (rest.map Power.value).prod
      have htail : f.prime ∉ n.primeFactors := by
        rw [hrest.2.1]
        intro hm
        have hfgt := (List.pairwise_cons.mp ordered).1 _ (List.mem_toFinset.mp hm)
        omega
      have hcop : f.value.Coprime n := by
        rw [hf.value_eq]
        apply Nat.Coprime.pow_left
        apply hf.prime.coprime_iff_not_dvd.mpr
        intro hd
        exact htail (Nat.mem_primeFactors.mpr ⟨hf.prime, hd, hrest.1.ne'⟩)
      have hpos : 0 < f.value := by rw [hf.value_eq]; exact pow_pos hf.prime.pos _
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      change 0 < f.value * n ∧ (f.value * n).primeFactors = _ ∧ _
      refine ⟨Nat.mul_pos hpos hrest.1, ?_, ?_⟩
      · rw [Nat.primeFactors_mul hpos.ne' hrest.1.ne', hrest.2.1, hf.value_eq,
          Nat.primeFactors_prime_pow hf.positiveExponent.ne' hf.prime, Finset.singleton_union]
      · rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hrest.2.2, hf.sigma_eq,
          hf.value_eq, geometric_eq_sigma hf.prime]

theorem Core.Valid.value_pos {a : Core} (h : a.Valid) : 0 < a.value := by
  rw [h.value_eq]
  exact (powerProducts h.ordered h.validPowers).1

open ArithmeticFunction in
theorem Core.Valid.sigma_actual {a : Core} (h : a.Valid) : a.sigma = ArithmeticFunction.sigma 1 a.value := by
  rw [h.value_eq, h.sigma_eq]
  exact (powerProducts h.ordered h.validPowers).2.2.symm

theorem Core.Valid.support {a : Core} (h : a.Valid) : a.value.primeFactors.card = a.powers.length := by
  rw [h.value_eq, (powerProducts h.ordered h.validPowers).2.1, List.toFinset_card_of_nodup]
  · exact List.length_map _
  · exact h.ordered.imp fun hlt ↦ ne_of_gt hlt

theorem Core.Valid.primeFactors {a : Core} (h : a.Valid) :
    a.value.primeFactors = (a.powers.map Power.prime).toFinset := by
  rw [h.value_eq]
  exact (powerProducts h.ordered h.validPowers).2.1

theorem Core.Valid.le_largest {a : Core} (h : a.Valid) {f : Power} (hf : f ∈ a.powers) :
    f.prime ≤ a.largest := by
  cases he : a.powers with
  | nil => exact (h.nonempty he).elim
  | cons t rest =>
      rw [he] at hf
      have ho := h.ordered
      simp only [he, List.map_cons, List.pairwise_cons] at ho
      simp only [Core.largest, he, List.head!_cons]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact le_rfl
      · exact (ho.1 _ (List.mem_map.mpr ⟨f, hf, rfl⟩)).le

theorem Core.Valid.coprime_larger {a : Core} (h : a.Valid) {p : ℕ}
    (hp : p.Prime) (hlt : a.largest < p) : a.value.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hm : p ∈ a.value.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, h.value_pos.ne'⟩
  rw [h.primeFactors] at hm
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact (not_lt_of_ge (h.le_largest hf)) hlt

theorem Core.Valid.properSum_eq {a : Core} (h : a.Valid) : (a.properSum : ℤ) = C2Lift.PS a.value := by
  have hσ : a.value ≤ a.sigma := by
    rw [h.sigma_actual, ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors_self a.value h.value_pos.ne')
  unfold Core.properSum
  rw [Nat.cast_sub hσ, h.sigma_actual, C2Lift.ps_eq]

structure Margins where
  margin : ℕ
  gap : ℕ
  deriving Repr, DecidableEq

abbrev SeedData := Core → Option Margins

def Margins.Stable (c : Margins) (a : Core) : Prop :=
  ∀ e : ℕ, C2Lift.Cert (a.value * a.largest ^ e) c.margin c.gap

theorem Margins.Stable.cert {a : Core} {c : Margins} (h : c.Stable a) :
    C2Lift.Cert a.value c.margin c.gap := by simpa using h 0

theorem Margins.Stable.raise {a : Core} {c : Margins} (valid : a.Valid) (h : c.Stable a) :
    c.Stable a.raise := by
  intro e
  cases he : a.powers with
  | nil => exact (valid.nonempty he).elim
  | cons f rest =>
      have hc := h (e + 1)
      simp only [Core.raise, Core.largest, he, List.head!_cons, Power.raise, pow_succ] at hc ⊢
      rwa [mul_assoc, mul_comm f.prime] 

def trial (n d : ℕ) : ℕ → Bool
  | 0 => n.minFac == n
  | fuel + 1 =>
      if n < d * d then true
      else if n % d = 0 then false
      else trial n (d + 2) fuel

theorem minFac_odd {n : ℕ} (hn : 3 ≤ n) (hood : n % 2 = 1) : n.minFac % 2 = 1 := by
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hn2 : ¬2 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact Nat.odd_iff.mp (hm.odd_of_ne_two (fun h ↦ hn2 (h ▸ Nat.minFac_dvd n)))

theorem trial_eq_prime {n d : ℕ} (hn : 3 ≤ n) (hood : n % 2 = 1) (hd : 3 ≤ d)
    (hodd : d % 2 = 1) (hle : d ≤ n.minFac) (fuel : ℕ) : trial n d fuel = true ↔ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [trial, Nat.prime_def_minFac, show 2 ≤ n by omega]
  | succ fuel ih =>
      by_cases ht : n < d * d
      · have hp : n.Prime := by
          by_contra hp
          have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
          have h := Nat.pow_le_pow_left hle 2
          rw [pow_two, pow_two] at h
          rw [pow_two] at hsq
          omega
        simp [trial, ht, hp]
      · by_cases hm : n % d = 0
        · have hp : ¬n.Prime := by
            intro hp
            rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with he | he
            · omega
            · have hn' : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
              rw [Nat.mul_one] at hn'
              exact ht (he ▸ hn')
          simp [trial, ht, hm, hp]
        · have hne : d ≠ n.minFac := by
            intro he
            exact hm (Nat.mod_eq_zero_of_dvd (he ▸ Nat.minFac_dvd n))
          have hodd' := minFac_odd hn hood
          simpa only [trial, if_neg ht, if_neg hm] using
            ih (by omega) (by omega) (by omega : d + 2 ≤ n.minFac)

def prime (p : ℕ) : Bool :=
  if p = 2 then true else if p < 3 ∨ p % 2 = 0 then false else trial p 3 8192

theorem prime_eq_true {p : ℕ} : prime p = true ↔ p.Prime := by
  by_cases h2 : p = 2
  · subst p
    simp [prime, Nat.prime_two]
  by_cases hd : p < 3 ∨ p % 2 = 0
  · have hn : ¬p.Prime := by
      intro hp
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
      have := hp.two_le
      omega
    simp [prime, h2, hd, hn]
  · have hp3 : 3 ≤ p := by omega
    have hodd : p % 2 = 1 := by omega
    have hpmin := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
    have hm := minFac_odd hp3 hodd
    simpa only [prime, if_neg h2, if_neg hd] using
      trial_eq_prime hp3 hodd (by decide : 3 ≤ 3) (by decide : 3 % 2 = 1) (by omega : 3 ≤ p.minFac) 8192

private def smallPrimeBits : ℕ :=
  0x28008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def smallPrimeBits_checked :
    PLift ((List.range 4097).all (fun p ↦ smallPrimeBits.testBit p == prime p) = true) :=
  ⟨by decide +kernel⟩

def fastPrime (p : ℕ) : Bool :=
  if p ≤ 4096 then smallPrimeBits.testBit p else prime p

theorem fastPrime_eq_prime (p : ℕ) : fastPrime p = prime p := by
  by_cases hp : p ≤ 4096
  · have hm : p ∈ List.range 4097 := List.mem_range.mpr (by omega)
    have ht := List.all_eq_true.mp smallPrimeBits_checked.down p hm
    simpa only [fastPrime, if_pos hp] using beq_iff_eq.mp ht
  · simp [fastPrime, hp]

theorem fastPrime_eq_true {p : ℕ} : fastPrime p = true ↔ p.Prime := by
  rw [fastPrime_eq_prime, prime_eq_true]

def nextOddPrime (candidate : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 => if fastPrime candidate then some candidate else nextOddPrime (candidate + 2) fuel

def nextPrime (p : ℕ) : Option ℕ := nextOddPrime (p + 2) 4096

theorem nextOddPrime_bounds {lo fuel p : ℕ} (h : nextOddPrime lo fuel = some p) :
    p.Prime ∧ lo ≤ p ∧ p % 2 = lo % 2 ∧
      ∀ q, q.Prime → lo ≤ q → q % 2 = lo % 2 → p ≤ q := by
  induction fuel generalizing lo with
  | zero => simp [nextOddPrime] at h
  | succ fuel ih =>
      by_cases hl : fastPrime lo = true
      · simp [nextOddPrime, hl] at h
        subst p
        exact ⟨fastPrime_eq_true.mp hl, le_rfl, rfl, fun _ _ hq _ ↦ hq⟩
      · simp [nextOddPrime, hl] at h
        obtain ⟨hp, hle, hmod, hmin⟩ := ih h
        refine ⟨hp, by omega, by omega, ?_⟩
        intro q hq hlo hqmod
        have hne : q ≠ lo := by
          intro he
          subst q
          exact hl (fastPrime_eq_true.mpr hq)
        exact hmin q hq (by omega) (by omega)

theorem nextPrime_bounds {p q : ℕ} (h : nextPrime p = some q) :
    q.Prime ∧ p + 2 ≤ q ∧ q % 2 = p % 2 ∧
      ∀ r, r.Prime → p + 2 ≤ r → r % 2 = p % 2 → q ≤ r := by
  obtain ⟨hq, hlo, hmod, hmin⟩ := nextOddPrime_bounds h
  refine ⟨hq, hlo, by omega, ?_⟩
  exact fun r hr hrl hm ↦ hmin r hr hrl (by omega)

/-- The longest feasible initial sequence of consecutive odd primes, reserving the last twice. -/
def floorPrimes (budget p : ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | fuel + 1 =>
      if p ^ 2 > budget then some []
      else match nextPrime p with
        | none => none
        | some q => (floorPrimes (budget / p) q fuel).map (p :: ·)

def sizeFloor (xs : List ℕ) : ℕ := xs.prod * xs.getLastD 1

theorem sizeFloor_cons {x y : ℕ} {xs : List ℕ} :
    sizeFloor (x :: y :: xs) = x * sizeFloor (y :: xs) := by
  simp [sizeFloor, Nat.mul_assoc]

theorem first_sq_le_sizeFloor {x : ℕ} {xs : List ℕ}
    (hpair : (x :: xs).Pairwise (· < ·)) (hx : 0 < x) : x ^ 2 ≤ sizeFloor (x :: xs) := by
  cases xs with
  | nil => simp [sizeFloor, pow_two]
  | cons y ys =>
      have hxprod : 1 ≤ (y :: ys).prod := by
        apply Nat.one_le_of_lt (List.prod_pos _)
        intro r hr
        have := (List.pairwise_cons.mp hpair).1 r hr
        omega
      have hlast : x ≤ (y :: ys).getLastD 1 := by
        have hm : (y :: ys).getLastD 1 ∈ y :: ys := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
          simp
        exact ((List.pairwise_cons.mp hpair).1 _ hm).le
      rw [pow_two, sizeFloor_cons]
      apply Nat.mul_le_mul_left _
      exact hlast.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Inclusion of the lower prime sequence for an actual sorted support. -/
theorem floorPrimes_align {fuel budget p : ℕ} {actual lows : List ℕ}
    (hp : 2 ≤ p) (hpair : actual.Pairwise (· < ·))
    (hactual : ∀ q ∈ actual, q.Prime ∧ p ≤ q ∧ q % 2 = p % 2)
    (hsize : sizeFloor actual ≤ budget) (h : floorPrimes budget p fuel = some lows) :
    ∃ front rest, lows = front ++ rest ∧ List.Forall₂ (· ≤ ·) front actual := by
  induction fuel generalizing budget p actual lows with
  | zero => simp [floorPrimes] at h
  | succ fuel ih =>
      cases actual with
      | nil => exact ⟨[], lows, rfl, .nil⟩
      | cons x xs =>
          have hpx := (hactual x (by simp)).2.1
          have hpfit : p ^ 2 ≤ budget :=
            (Nat.pow_le_pow_left hpx 2).trans ((first_sq_le_sizeFloor hpair (by omega)).trans hsize)
          rw [floorPrimes, if_neg (not_lt_of_ge hpfit)] at h
          cases hnext : nextPrime p with
          | none => simp [hnext] at h
          | some q =>
              have hq := nextPrime_bounds hnext
              simp only [hnext] at h
              cases hrec : floorPrimes (budget / p) q fuel with
              | none => simp [hrec] at h
              | some more =>
                  simp only [hrec, Option.map_some, Option.some.injEq] at h
                  subst lows
                  cases xs with
                  | nil => exact ⟨[p], more, rfl, .cons hpx .nil⟩
                  | cons y ys =>
                      have hordered := List.pairwise_cons.mp hpair
                      have htail : ∀ r ∈ y :: ys, r.Prime ∧ q ≤ r ∧ r % 2 = q % 2 := by
                        intro r hr
                        have h := hactual r (by simp [hr])
                        have hlt := hordered.1 r hr
                        have hx := (hactual x (by simp)).2.2
                        exact ⟨h.1, hq.2.2.2 r h.1 (by omega) h.2.2, h.2.2.trans hq.2.2.1.symm⟩
                      have hfit : sizeFloor (y :: ys) ≤ budget / p := by
                        apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
                        rw [sizeFloor_cons] at hsize
                        rw [mul_comm]
                        exact (Nat.mul_le_mul_right _ hpx).trans hsize
                      obtain ⟨front, rest, he, hall⟩ :=
                        ih hq.1.two_le hordered.2 htail hfit hrec
                      exact ⟨p :: front, rest, by simp only [he, List.cons_append], .cons hpx hall⟩

def mayBeAbundant (budget sigma value p support : ℕ) : Option Bool := do
  let lows ← floorPrimes budget p 46
  return decide (6 ≤ support + lows.length ∧ 2 * value * (lows.map (· - 1)).prod < sigma * lows.prod)

theorem floorPrimes_two_le {budget p fuel : ℕ} {lows : List ℕ}
    (hp : 2 ≤ p) (h : floorPrimes budget p fuel = some lows) : ∀ q ∈ lows, 2 ≤ q := by
  induction fuel generalizing budget p lows with
  | zero => simp [floorPrimes] at h
  | succ fuel ih =>
      rw [floorPrimes] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst lows
        intro q hq
        cases hq
      · cases hn : nextPrime p with
        | none => simp [hn] at h
        | some q =>
            simp only [hn] at h
            cases hr : floorPrimes (budget / p) q fuel with
            | none => simp [hr] at h
            | some rest =>
                simp only [hr, Option.map_some, Option.some.injEq] at h
                subst lows
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hp
                · exact ih (nextPrime_bounds hn).1.two_le hr x hx

private theorem pred_prod_pos {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) :
    0 < (xs.map (· - 1)).prod := by
  apply List.prod_pos
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have := h x hx
  omega

private theorem pred_prod_le (xs : List ℕ) : (xs.map (· - 1)).prod ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

-- This product comparison is from codex-terra's Eleven-v3.lean.
private theorem cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
      simp only [List.prod_cons, List.map_cons]
      have hb2 : 2 ≤ b := hb b (by simp)
      have hstep : q * (b - 1) ≤ b * (q - 1) := by
        zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
        nlinarith
      have hih := ih (fun x hx => hb x (by simp [hx]))
      calc
        _ = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
        _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
        _ = _ := by ring

theorem mayBeAbundant_sound {budget sigma value p support : ℕ} {actual : List ℕ} {answer : Bool}
    (hp : 2 ≤ p) (hpair : actual.Pairwise (· < ·))
    (hactual : ∀ q ∈ actual, q.Prime ∧ p ≤ q ∧ q % 2 = p % 2)
    (hsize : sizeFloor actual ≤ budget) (hsup : 6 ≤ support + actual.length)
    (hratio : 2 * value * (actual.map (· - 1)).prod < sigma * actual.prod)
    (h : mayBeAbundant budget sigma value p support = some answer) : answer = true := by
  cases hl : floorPrimes budget p 46 with
  | none => simp [mayBeAbundant, hl] at h
  | some lows =>
      obtain ⟨front, rest, rfl, hfront⟩ := floorPrimes_align hp hpair hactual hsize hl
      have h2 := floorPrimes_two_le hp hl
      have h2front : ∀ x ∈ front, 2 ≤ x := fun x hx ↦ h2 x (List.mem_append_left _ hx)
      have h2rest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ h2 x (List.mem_append_right _ hx)
      have hden := pred_prod_pos (fun q hq ↦ (hactual q hq).1.two_le)
      have hfden := pred_prod_pos h2front
      have hrden := pred_prod_pos h2rest
      have hcross := cross_le_of_forall2 hfront h2front
      have hf : 2 * value * (front.map (· - 1)).prod < sigma * front.prod := by
        apply (Nat.mul_lt_mul_right hden).mp
        calc
          _ = (2 * value * (actual.map (· - 1)).prod) * (front.map (· - 1)).prod := by ring
          _ < (sigma * actual.prod) * (front.map (· - 1)).prod :=
            Nat.mul_lt_mul_of_pos_right hratio hfden
          _ ≤ (sigma * front.prod) * (actual.map (· - 1)).prod := by
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left sigma hcross
      have hr := pred_prod_le rest
      have hRatio : 2 * value * ((front ++ rest).map (· - 1)).prod < sigma * (front ++ rest).prod := by
        simp only [List.map_append, List.prod_append]
        calc
          _ = (2 * value * (front.map (· - 1)).prod) * (rest.map (· - 1)).prod := by ring
          _ < (sigma * front.prod) * (rest.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hf hrden
          _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hr
      have hLen : 6 ≤ support + (front ++ rest).length := by
        have := hfront.length_eq
        simp only [List.length_append]
        omega
      rw [mayBeAbundant, hl] at h
      have hb := decide_eq_true (⟨hLen, hRatio⟩ : 6 ≤ support + (front ++ rest).length ∧
        2 * value * ((front ++ rest).map (· - 1)).prod < sigma * (front ++ rest).prod)
      change some (decide _) = some answer at h
      exact (Option.some.inj h).symm.trans hb

def liftAt (a : Core) (c : Margins) (p : ℕ) : Bool :=
  let total := a.properSum
  decide (p * c.gap + 2 * c.margin ≤ total + 1 ∧
    a.deficit + 2 * c.margin ≤ p * total + 1)

theorem liftAt_sound {a : Core} {c : Margins} {p : ℕ} (valid : a.Valid)
    (hdef : a.sigma < 2 * a.value) (hp : p.Prime) (hlt : a.largest < p)
    (hc : C2Lift.Cert a.value c.margin c.gap) (h : liftAt a c p = true) : c.Stable (a.extend p) := by
  intro e
  obtain ⟨hw, ho⟩ := of_decide_eq_true h
  have hPS := valid.properSum_eq
  have hD : (a.deficit : ℤ) = (a.value : ℤ) - C2Lift.PS a.value := by
    unfold Core.deficit
    rw [Nat.cast_sub hdef.le, Nat.cast_mul, Nat.cast_ofNat, C2Lift.ps_eq, valid.sigma_actual]
    ring
  have hw' : (p : ℤ) * c.gap ≤ C2Lift.PS a.value - 2 * c.margin + 1 := by
    have h := (show (↑(p * c.gap + 2 * c.margin) : ℤ) ≤ ↑(a.properSum + 1) by exact_mod_cast hw)
    push_cast at h
    omega
  have ho' : (a.value : ℤ) + 2 * c.margin ≤ C2Lift.PS a.value + p * C2Lift.PS a.value + 1 := by
    have h := (show (↑(a.deficit + 2 * c.margin) : ℤ) ≤ ↑(p * a.properSum + 1) by exact_mod_cast ho)
    push_cast at h
    rw [hD, hPS] at h
    omega
  have hlift := (C2Lift.cert_mul_prime_pow valid.value_pos hp (valid.coprime_larger hp hlt)
    hc hw' ho' (e + 1)).1
  have heq : (a.extend p).value * (a.extend p).largest ^ e = a.value * p ^ (e + 1) := by
    simp only [Core.extend, Core.largest, List.head!_cons, Power.first, pow_succ]
    ring
  rwa [heq]

def firstNonlifting (total : ℕ) (c : Margins) : ℕ :=
  (total + 1 - 2 * c.margin) / c.gap + 1

def liftsAll (a : Core) (c : Margins) (budget : ℕ) : Bool :=
  decide (a.value ≤ 2 * a.properSum ∧
    a.deficit + 2 * c.margin ≤ 3 * a.properSum + 1 ∧
    budget < (firstNonlifting a.properSum c) ^ 3)

theorem liftAll_bound {a : Core} {c : Margins} {cap : ℕ} (ha : 0 < a.value)
    (hcap : 0 < cap) (hw : 2 * c.margin ≤ a.properSum + 1)
    (h : liftsAll a c ((cap - 1) / a.value) = true) :
    let B := firstNonlifting a.properSum c - 1
    a.value ≤ 2 * a.properSum ∧ cap ≤ a.value * (B + 1) ^ 3 ∧
      B * c.gap + 2 * c.margin ≤ a.properSum + 1 := by
  have ⟨hbase, _, hbudget⟩ := of_decide_eq_true h
  refine ⟨hbase, ?_, ?_⟩
  · have hb := (Nat.div_lt_iff_lt_mul ha).mp hbudget
    simp only [firstNonlifting, Nat.add_sub_cancel] at hb ⊢
    rw [Nat.mul_comm]
    omega
  · have hb := Nat.div_mul_le_self (a.properSum + 1 - 2 * c.margin) c.gap
    simp only [firstNonlifting, Nat.add_sub_cancel]
    omega

def smallTargets (a : Core) (c : Margins) : Option (List ℕ) :=
  let common := a.sigma.gcd (2 * a.value)
  if common ≥ c.margin then some []
  else if c.margin > 65536 then none
  else
    let weights := weightsUpTo a.factors (c.margin - 1)
    let bits := boundedMask c.margin weights
    let indices := List.range ((c.margin - 1) / common)
    some (indices.filterMap fun k ↦
      let e := (k + 1) * common
      if (a.sigma % 4 != 0 || e % 4 == 2) && !bits.testBit e then some e else none)

theorem smallTargets_cover {a : Core} {c : Margins} {es : List ℕ} {e : ℕ}
    (hValue : a.value = factorValue a.factors) (prime : ∀ f ∈ a.factors, f.1.Prime)
    (he : 0 < e) (hmargin : e < c.margin) (hdvd : a.sigma.gcd (2 * a.value) ∣ e)
    (hparity : a.sigma % 4 = 0 → e % 4 = 2)
    (hMissing : ¬∃ s ⊆ a.value.divisors, ∑ d ∈ s, d = e)
    (h : smallTargets a c = some es) : e ∈ es := by
  set common := a.sigma.gcd (2 * a.value) with hcommon
  have hc : 0 < common := by
    by_contra! hzero
    have hh : common = 0 := by omega
    rw [hh, zero_dvd_iff] at hdvd
    omega
  have hlt : common < c.margin := (Nat.le_of_dvd he hdvd).trans_lt hmargin
  have hlarge : ¬65536 < c.margin := by
    intro hl
    simp [smallTargets, ← hcommon, not_le.mpr hlt, hl] at h
  have htest : (boundedMask c.margin (weightsUpTo a.factors (c.margin - 1))).testBit e = false := by
    apply Bool.eq_false_iff.mpr
    intro hr
    have := Codex470Interval.reach_weightsUpTo prime (Codex470Interval.boundedMask_sound hr)
    exact hMissing (hValue ▸ this)
  have hpar : (a.sigma % 4 != 0 || e % 4 == 2) = true := by
    by_cases h4 : a.sigma % 4 = 0
    · simp [h4, hparity h4]
    · simp [h4]
  obtain ⟨k, hk⟩ := hdvd
  have hkPos : 0 < k := by
    by_contra! hh
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkProd : (k - 1 + 1) * common = e := by
    rw [Nat.sub_add_cancel hkPos, Nat.mul_comm, ← hk]
  have hkBound : k - 1 < (c.margin - 1) / common := by
    have hle : (k - 1 + 1) ≤ (c.margin - 1) / common := by
      apply (Nat.le_div_iff_mul_le hc).mpr
      rw [hkProd]
      omega
    omega
  have hd : a.sigma.gcd (2 * a.value) = common := rfl
  simp only [smallTargets, hd, not_le.mpr hlt, if_false, hlarge, Option.some.injEq] at h
  rw [← h]
  exact List.mem_filterMap.mpr ⟨k - 1, List.mem_range.mpr hkBound, by simp [hkProd, hpar, htest]⟩

def minSuffix (least : ℕ) : ℕ → Bool → ℕ
  | 0, _ => 1
  | 1, _ => least ^ 2
  | k + 2, square => (if square then least ^ 2 else least) * minSuffix (least + 2) (k + 1) square

theorem minSuffix_le {rs : List ℕ} {powers : ℕ → ℕ} {least count : ℕ} {square : Bool}
    (hleast : 2 ≤ least) (hcount : count ≤ rs.length) (ordered : rs.Pairwise (· < ·))
    (hprimes : ∀ p ∈ rs, least ≤ p ∧ p % 2 = least % 2 ∧ 1 ≤ powers p)
    (hfinal : ∀ h : rs ≠ [], 2 ≤ powers (rs.getLast h))
    (hSquare : square = true → ∀ p ∈ rs, 2 ≤ powers p) :
    minSuffix least count square ≤ (rs.map fun p ↦ p ^ powers p).prod := by
  have hpositive : ∀ p ∈ rs, 0 < p := fun p hp ↦ by have := (hprimes p hp).1; omega
  match count with
  | 0 =>
      simp only [minSuffix]
      apply Nat.one_le_of_lt (List.prod_pos _)
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact pow_pos (hpositive p hp) _
  | 1 =>
      have hr : rs ≠ [] := by intro h; simp [h] at hcount
      let q := rs.getLast hr
      have hqm := List.getLast_mem hr
      have hq := hprimes q hqm
      simp only [minSuffix]
      apply (Nat.pow_le_pow_left hq.1 2).trans ((Nat.pow_le_pow_right (hpositive q hqm) (hfinal hr)).trans ?_)
      apply Nat.le_of_dvd
      · apply List.prod_pos
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (hpositive p hp) _
      · exact List.dvd_prod (List.mem_map.mpr ⟨q, hqm, rfl⟩)
  | k + 2 =>
      cases rs with
      | nil => simp at hcount
      | cons r tail =>
          have hr := hprimes r (by simp)
          have horder := List.pairwise_cons.mp ordered
          have htail : ∀ p ∈ tail, least + 2 ≤ p ∧ p % 2 = (least + 2) % 2 ∧ 1 ≤ powers p := by
            intro p hp
            have hps := hprimes p (by simp [hp])
            have hlt := horder.1 p hp
            exact ⟨by omega, by omega, hps.2.2⟩
          have hnext : minSuffix (least + 2) (k + 1) square ≤
              (tail.map fun p ↦ p ^ powers p).prod := by
            apply minSuffix_le (by omega) (by simp only [List.length_cons] at hcount; omega)
              horder.2 htail
            · intro ht
              have hb := hfinal (List.cons_ne_nil _ _)
              rwa [List.getLast_cons ht] at hb
            · exact fun ht p hp ↦ hSquare ht p (by simp [hp])
          have hfirst : (if square then least ^ 2 else least) ≤ r ^ powers r := by
            cases square with
            | false => exact hr.1.trans (Nat.le_self_pow (by omega : powers r ≠ 0) r)
            | true =>
                change least ^ 2 ≤ r ^ powers r
                exact (Nat.pow_le_pow_left hr.1 2).trans
                  (Nat.pow_le_pow_right (hpositive r (by simp)) (hSquare rfl r (by simp)))
          simpa only [minSuffix, List.map_cons, List.prod_cons] using Nat.mul_le_mul hfirst hnext
termination_by count

/-- An odd suffix is `2*y+1`. If sigma of the suffix has parity epsilon,
the fixed excess gives `4*a*y ≡ epsilon*sigma(a) - 2*a - e` modulo `2*sigma(a)`. -/
def oddCongruenceWith (a : Core) (g step : ℕ) (bez : ℤ) (e epsilon lo hi : ℕ) : Bool :=
  let rhs : ℤ := (epsilon : ℤ) * a.sigma - 2 * a.value - e
  if g == 0 then true
  else if rhs % g != 0 then false
  else
    let yLo := lo / 2
    let yHi := (hi - 1) / 2
    let delta := (bez * (rhs / g) - yLo) % step
    decide ((yLo : ℤ) + delta ≤ yHi)

def fastBezout (a b : ℕ) : ℕ → ℤ × ℤ
  | 0 => (a.gcdA b, a.gcdB b)
  | fuel + 1 =>
      if b = 0 then (1, 0) else
      let (u, v) := fastBezout b (a % b) fuel
      (v, u - (↑(a / b) : ℤ) * v)

theorem fastBezout_spec (a b fuel : ℕ) :
    (a : ℤ) * (fastBezout a b fuel).1 + (b : ℤ) * (fastBezout a b fuel).2 = ↑(a.gcd b) := by
  induction fuel generalizing a b with
  | zero => exact (Nat.gcd_eq_gcd_ab (x := a) (y := b)).symm
  | succ fuel ih =>
      by_cases hb : b = 0
      · subst b
        simp [fastBezout]
      · rw [fastBezout, if_neg hb]
        cases hf : fastBezout b (a % b) fuel with
        | mk u v =>
            have h := ih b (a % b)
            rw [hf] at h
            have hdiv : (↑(a % b) : ℤ) + ↑b * ↑(a / b) = ↑a := by
              exact_mod_cast Nat.mod_add_div a b
            have hgcd : b.gcd (a % b) = a.gcd b := by
              calc
                _ = (a % b).gcd b := Nat.gcd_comm _ _
                _ = b.gcd a := (Nat.gcd_rec b a).symm
                _ = _ := Nat.gcd_comm _ _
            rw [hgcd] at h
            change (a : ℤ) * v + b * (u - ↑(a / b) * v) = ↑(a.gcd b)
            linear_combination h - v * hdiv

def oddCongruencePossible (a : Core) (e epsilon lo hi : ℕ) : Bool :=
  let modulus := 2 * a.sigma
  let coefficient := 4 * a.value
  let g := coefficient.gcd modulus
  oddCongruenceWith a g (modulus / g) (fastBezout coefficient modulus 128).1 e epsilon lo hi

theorem modEq_of_linear {a m : ℕ} {y rhs : ℤ} (hg : a.gcd m ≠ 0)
    (h : (m : ℤ) ∣ a * y - rhs) :
    (a.gcd m : ℤ) ∣ rhs ∧
      (y ≡ (fastBezout a m 128).1 * (rhs / (a.gcd m : ℤ)) [ZMOD ((m / a.gcd m : ℕ) : ℤ)]) := by
  let g := a.gcd m
  have ha : (g : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left a m
  have hm : (g : ℤ) ∣ m := by exact_mod_cast Nat.gcd_dvd_right a m
  have hr : (g : ℤ) ∣ rhs := by
    have := dvd_sub (dvd_mul_of_dvd_left ha y) (hm.trans h)
    rw [show rhs = (a : ℤ) * y - (a * y - rhs) by ring]
    exact this
  refine ⟨hr, Int.modEq_of_dvd ?_⟩
  obtain ⟨t, ht⟩ := h
  let u := (fastBezout a m 128).1
  let v := (fastBezout a m 128).2
  have hbez : (g : ℤ) = a * u + m * v := (fastBezout_spec a m 128).symm
  have hd : (g : ℤ) * (rhs / (g : ℤ)) = rhs := Int.mul_ediv_cancel' hr
  have hdm : (g : ℤ) * ((m / g : ℕ) : ℤ) = m := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)
  refine ⟨-(u * t + v * y), ?_⟩
  apply mul_left_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast hg)
  calc
    (g : ℤ) * (u * (rhs / (g : ℤ)) - y) =
        u * rhs - g * y := by rw [mul_sub, ← mul_left_comm, hd]
    _ = m * -(u * t + v * y) := by
        rw [hbez]
        linear_combination -u * ht
    _ = _ := by rw [← mul_assoc, hdm]

theorem oddCongruencePossible_sound {a : Core} {e epsilon lo hi x : ℕ}
    (odd : Odd x) (lower : lo ≤ x) (upper : x ≤ hi)
    (h : (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * x + e - epsilon * a.sigma) :
    oddCongruencePossible a e epsilon lo hi = true := by
  obtain ⟨y, hy⟩ := odd
  set m := 2 * a.sigma
  set c := 4 * a.value
  set rhs : ℤ := (epsilon : ℤ) * a.sigma - 2 * a.value - e
  have hc : (m : ℤ) ∣ c * (y : ℤ) - rhs := by
    convert h using 1
    · simp [m]
    · rw [hy]
      dsimp [c, rhs]
      ring
  unfold oddCongruencePossible oddCongruenceWith
  change (if c.gcd m == 0 then true else if rhs % c.gcd m != 0 then false else
    decide ((↑(lo / 2) : ℤ) + ((fastBezout c m 128).1 * (rhs / c.gcd m) - (lo / 2 : ℕ)) %
      (m / c.gcd m : ℕ) ≤ ((hi - 1) / 2 : ℕ))) = true
  by_cases hg : c.gcd m = 0
  · simp [hg]
  obtain ⟨hdiv, hmod⟩ := modEq_of_linear hg hc
  have hr := Int.emod_eq_zero_of_dvd hdiv
  simp only [beq_iff_eq, hg, if_false, hr, bne_self_eq_false, Bool.false_eq_true,
    decide_eq_true_eq]
  have hlo : lo / 2 ≤ y := by omega
  have hhi : y ≤ (hi - 1) / 2 := by omega
  rw [← hmod.sub_right (↑(lo / 2) : ℤ)]
  have hnonneg : 0 ≤ (y : ℤ) - (lo / 2 : ℕ) := by omega
  let step : ℤ := ↑(m / c.gcd m)
  have hs : 0 ≤ step := Int.natCast_nonneg _
  have hD := Int.ediv_nonneg hnonneg hs
  have hM := mul_nonneg hs hD
  have hrem := Int.emod_add_mul_ediv ((y : ℤ) - (lo / 2 : ℕ)) step
  have hc : ((y : ℤ) - (lo / 2 : ℕ)) % step ≤ (y : ℤ) - (lo / 2 : ℕ) := by
    linarith only [hM, hrem]
  calc
    _ ≤ (↑(lo / 2) : ℤ) + ((y : ℤ) - (lo / 2 : ℕ)) := add_le_add_right hc _
    _ = y := by ring
    _ ≤ _ := by exact_mod_cast hhi

def suffixClosed (a : Core) (least budget : ℕ) (targets : Option (List ℕ)) : Bool :=
  match targets with
  | none => false
  | some [] => true
  | some es =>
      let count := max 2 (6 - a.powers.length)
      let nonsquare := minSuffix least count false
      let square := minSuffix least count true
      let modulus := 2 * a.sigma
      let coefficient := 4 * a.value
      let g := coefficient.gcd modulus
      let possible := oddCongruenceWith a g (modulus / g) (fastBezout coefficient modulus 128).1
      es.all fun e ↦
        (budget < nonsquare || !possible e 0 nonsquare budget) &&
        (budget < square || !possible e 1 square budget)

open ArithmeticFunction in
theorem cofactor_congruence {a : Core} {x e : ℕ} (hsig : a.sigma = sigma 1 a.value)
    (coprime : a.value.Coprime x) (he : (sigma 1 (a.value * x) : ℤ) = 2 * (a.value : ℤ) * x + e) :
    (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * x + e - ((sigma 1 x % 2 : ℕ) : ℤ) * a.sigma := by
  refine ⟨(sigma 1 x / 2 : ℕ), ?_⟩
  rw [← he, isMultiplicative_sigma.map_mul_of_coprime coprime, ← hsig, Nat.cast_mul]
  have hn := Nat.mod_add_div (sigma 1 x) 2
  have hi : ((sigma 1 x % 2 : ℕ) : ℤ) + 2 * ((sigma 1 x / 2 : ℕ) : ℤ) = sigma 1 x := by
    exact_mod_cast hn
  linear_combination -(a.sigma : ℤ) * hi

theorem suffixClosed_sound {a : Core} {least budget e epsilon x : ℕ} {es : List ℕ}
    (hem : e ∈ es) (hε : epsilon ≤ 1) (odd : Odd x) (upper : x ≤ budget)
    (lower : minSuffix least (max 2 (6 - a.powers.length)) (epsilon == 1) ≤ x)
    (hdiv : (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * x + e - epsilon * a.sigma) :
    suffixClosed a least budget (some es) = false := by
  cases es with
  | nil => cases hem
  | cons first rest =>
      apply Bool.eq_false_iff.mpr
      intro hc
      simp only [suffixClosed] at hc
      have hj := List.all_eq_true.mp hc e hem
      have hcand := oddCongruencePossible_sound odd lower upper hdiv
      have hfit := lower.trans upper
      have he : epsilon = 0 ∨ epsilon = 1 := by omega
      rw [Bool.and_eq_true] at hj
      rcases he with rfl | rfl
      · have hj := hj.1
        let lo := minSuffix least (max 2 (6 - a.powers.length)) false
        change (decide (budget < lo) || !oddCongruencePossible a e 0 lo budget) = true at hj
        change lo ≤ budget at hfit
        change oddCongruencePossible a e 0 lo budget = true at hcand
        simp [Nat.not_lt.mpr hfit, hcand] at hj
      · have hj := hj.2
        let lo := minSuffix least (max 2 (6 - a.powers.length)) true
        change (decide (budget < lo) || !oddCongruencePossible a e 1 lo budget) = true at hj
        change lo ≤ budget at hfit
        change oddCongruencePossible a e 1 lo budget = true at hcand
        simp [Nat.not_lt.mpr hfit, hcand] at hj

def firstPowerAbove (r target budget : ℕ) : ℕ → Power → Option Power
  | 0, _ => none
  | fuel + 1, power =>
    if budget < power.value then none
    else if target < r * power.value then some power
    else if target == r * power.value then none
    else firstPowerAbove r target budget fuel power.raise

theorem firstPowerAbove_eq {q r target budget k base fuel : ℕ}
    (hq : 0 < q) (hbase : base ≤ k) (hfuel : k < base + fuel)
    (hbudget : q ^ k ≤ budget) (hlo : r * q ^ (k - 1) < target) (hhi : target < r * q ^ k) :
    firstPowerAbove r target budget fuel (Power.ofExponent q base) =
      some (Power.ofExponent q k) := by
  induction fuel generalizing base with
  | zero => omega
  | succ fuel ih =>
      by_cases hb : base = k
      · subst base
        simp [firstPowerAbove, Power.ofExponent, not_lt_of_ge hbudget, hhi]
      · have hp : q ^ base ≤ budget := (Nat.pow_le_pow_right hq hbase).trans hbudget
        have ht : r * q ^ base < target := by
          apply lt_of_le_of_lt _ hlo
          exact Nat.mul_le_mul_left r (Nat.pow_le_pow_right hq (by omega))
        rw [firstPowerAbove]
        have hvalue : (Power.ofExponent q base).value = q ^ base := rfl
        simp only [hvalue, not_lt_of_ge hp, not_lt_of_ge ht.le, beq_iff_eq, ht.ne', if_false]
        rw [Power.raise_eq]
        exact ih (by omega) (by omega)

def repeatedPrime (a : Core) : ℕ := 2 * a.properSum / a.deficit + 2
def repeatedRemainder (a : Core) : ℕ := 2 * a.properSum % a.deficit
def primitiveAtCore (a : Core) (f : Power) : Bool :=
  a.powers.all fun t ↦
    a.sigma / t.sigma * (t.sigma - t.value) * f.sigma < 2 * (a.value / t.prime) * f.value

def checkCore (a : Core) (cert : Option Margins) (budget : ℕ) : Bool := Id.run do
  if a.powers.length < 5 then return true
  let r := repeatedRemainder a
  let q := repeatedPrime a
  if r == 0 || q ≤ a.largest || budget < q * q then return true
  let some f := firstPowerAbove r a.sigma budget 46 (Power.first q) | return true
  if f.exponent < 2 || !fastPrime q then return true
  if !primitiveAtCore a f then return true
  let e := (r * f.value - a.sigma) / (q - 1)
  let common := a.sigma.gcd (2 * a.value)
  if e == 0 || e % common != 0 then return true
  if cert.any (fun c ↦ e ≥ c.margin || common ≥ c.margin) then return true
  let base := weightsUpTo a.factors e
  if contains (attainable base) e e then return true
  let weights := (weightsOf ((q, f.exponent) :: a.factors)).filter (· ≤ e)
  return contains (attainable weights) e e

structure TerminalFacts (a : Core) (q k e budget : ℕ) : Prop where
  support : 5 ≤ a.powers.length
  remainder : 0 < repeatedRemainder a
  prime_eq : repeatedPrime a = q
  largest : a.largest < q
  prime : q.Prime
  fits : q * q ≤ budget
  power : firstPowerAbove (repeatedRemainder a) a.sigma budget 46 (Power.first q) =
    some (Power.ofExponent q k)
  exponent : 2 ≤ k
  primitive : primitiveAtCore a (Power.ofExponent q k) = true
  excess_eq : (repeatedRemainder a * q ^ k - a.sigma) / (q - 1) = e
  excess_pos : 0 < e
  excess_dvd : a.sigma.gcd (2 * a.value) ∣ e
  missing : ¬∃ s ⊆ a.value.divisors, ∑ d ∈ s, d = e

theorem checkCore_sound {a : Core} {q k e budget : ℕ} {cert : Option Margins}
    (valid : a.Valid) (facts : TerminalFacts a q k e budget)
    (checked : ∀ c ∈ cert, C2Lift.Cert a.value c.margin c.gap)
    (noInterval : ∀ c : Margins, C2Lift.Cert a.value c.margin c.gap →
      e < c.margin ∧ a.sigma.gcd (2 * a.value) < c.margin)
    (h : checkCore a cert budget = true) :
    ∃ s ⊆ (a.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e := by
  have hPrime : fastPrime q = true := fastPrime_eq_true.mpr facts.prime
  have hmod : e % a.sigma.gcd (2 * a.value) = 0 := Nat.mod_eq_zero_of_dvd facts.excess_dvd
  have hcert : cert.any (fun c ↦ e ≥ c.margin || a.sigma.gcd (2 * a.value) ≥ c.margin) = false := by
    cases cert with
    | none => rfl
    | some c =>
        have hh := noInterval c (checked c (by simp))
        simp [hh.1.not_ge, hh.2.not_ge]
  have hbase : contains (attainable (weightsUpTo a.factors e)) e e = false := by
    apply Bool.eq_false_iff.mpr
    intro hf
    have hreach := Codex470Interval.contains_sound (Codex470Interval.attainable_covered _) hf e
      le_rfl le_rfl
    apply facts.missing
    rw [valid.factorValue_eq]
    exact Codex470Interval.reach_weightsUpTo valid.factorPrimes hreach
  have hp : ∀ f ∈ (q, k) :: a.factors, f.1.Prime := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact facts.prime
    · exact valid.factorPrimes f hf
  have hEval : contains (attainable ((weightsOf ((q, k) :: a.factors)).filter (· ≤ e))) e e = true := by
    have hPrim : primitiveAtCore a ⟨q, k, q ^ k, geometric q k⟩ = true := facts.primitive
    simpa [checkCore, facts.support.not_gt, facts.remainder.ne', facts.prime_eq,
      facts.largest.not_ge, facts.fits.not_gt, facts.power, Power.ofExponent, facts.exponent.not_gt,
      hPrime, hPrim, facts.excess_eq, facts.excess_pos.ne', hmod, hcert, hbase] using h
  have result := Codex470Interval.contains_properDivisors_sound hp hEval
  rwa [factorValue, ← valid.factorValue_eq, mul_comm] at result

def scan (visitChild : Core → Option Margins → Bool) (a : Core) (budget : ℕ)
    (cert : Option Margins) : ℕ → ℕ → Bool
  | 0, _ => false
  | steps + 1, p =>
    if p ^ 3 > budget then true else
    match mayBeAbundant budget a.sigma a.value p a.powers.length with
    | none => false
    | some false => true
    | some true =>
        visitChild (a.extend p) (cert.filter (fun c ↦ liftAt a c p)) &&
        match nextPrime p with
        | none => false
        | some q => scan visitChild a budget cert steps q

theorem scan_capture {visitChild : Core → Option Margins → Bool} {a : Core} {budget : ℕ}
    {cert : Option Margins} {steps p target : ℕ}
    (htarget : target.Prime) (hodd : target % 2 = 1) (hpodd : p % 2 = 1) (hp3 : 3 ≤ p)
    (hle : p ≤ target) (hfit : target ^ 3 ≤ budget)
    (hab : ∀ r, 3 ≤ r → r % 2 = 1 → r ≤ target →
      mayBeAbundant budget a.sigma a.value r a.powers.length ≠ some false)
    (hscan : scan visitChild a budget cert steps p = true) :
    visitChild (a.extend target) (cert.filter (fun c ↦ liftAt a c target)) = true := by
  induction steps generalizing p with
  | zero => simp [scan] at hscan
  | succ steps ih =>
      have hpfit := (Nat.pow_le_pow_left hle 3).trans hfit
      rw [scan, if_neg (not_lt_of_ge hpfit)] at hscan
      cases hpossible : mayBeAbundant budget a.sigma a.value p a.powers.length with
      | none => simp [hpossible] at hscan
      | some possible =>
          cases possible with
          | false => exact (hab p hp3 hpodd hle hpossible).elim
          | true =>
              simp only [hpossible, Bool.and_eq_true] at hscan
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact hscan.1
              · have hcont := hscan.2
                cases hnext : nextPrime p with
                | none => simp [hnext] at hcont
                | some q =>
                    have hb := nextPrime_bounds hnext
                    have hqt := hb.2.2.2 target htarget (by omega) (by omega)
                    exact ih (by omega) (by omega) hqt (by simpa [hnext] using hcont)

def nextMargin (seeds : SeedData) (a : Core) (inherited : Option Margins) : Option Margins :=
  inherited.orElse fun _ ↦ seeds a

def canRaise (a : Core) (budget next : ℕ) : Option Bool :=
  let p := a.largest
  let f := a.powers.head!
  mayBeAbundant (budget / p) (a.sigma / f.sigma * p)
    (a.value / f.value * (p - 1)) next a.powers.length

def testRaise (visitChild : Core → Option Margins → Bool) (a : Core) (budget next : ℕ)
    (inherited : Option Margins) : Bool :=
  if a.largest ^ 3 ≤ budget then
    match canRaise a budget next with
    | none => false
    | some false => true
    | some true => visitChild a.raise inherited
  else true

def newTargets (a : Core) (cert : Option Margins) : Option (List ℕ) :=
  cert.bind (smallTargets a)

def closesAllNew (a : Core) (budget next : ℕ) (cert : Option Margins)
    (targets : Option (List ℕ)) : Bool :=
  cert.any (fun c ↦ liftsAll a c budget && suffixClosed a next budget targets)

abbrev ReplayCut := Core → Option Margins → Bool

/-- Replay each child unless its exact input was checked in a separate shard. -/
def visitUsing (cap : ℕ) (seeds : SeedData) (cut : ReplayCut) : ℕ → Core → Option Margins → Bool
  | 0, _, _ => false
  | fuel + 1, a, inherited =>
    if cut a inherited then true else
    if a.sigma ≥ 2 * a.value then true else
    let budget := (cap - 1) / a.value
    let cert := nextMargin seeds a inherited
    let visitChild := visitUsing cap seeds cut fuel
    checkCore a cert budget &&
      match nextPrime a.largest with
      | none => false
      | some next =>
          testRaise visitChild a budget next inherited &&
            let targets := newTargets a cert
            (closesAllNew a budget next cert targets || scan visitChild a budget cert 4096 next)

def visit (cap : ℕ) (seeds : SeedData) : ℕ → Core → Option Margins → Bool :=
  visitUsing cap seeds (fun _ _ ↦ false)

theorem visitUsing_checks {cap steps : ℕ} {seeds : SeedData} {cut : ReplayCut} {a : Core}
    {inherited : Option Margins} (hcut : cut a inherited = false)
    (hd : a.sigma < 2 * a.value) (h : visitUsing cap seeds cut (steps + 1) a inherited = true) :
    let budget := (cap - 1) / a.value
    let cert := nextMargin seeds a inherited
    let targets := newTargets a cert
    checkCore a cert budget = true ∧ ∃ next,
      nextPrime a.largest = some next ∧
      testRaise (visitUsing cap seeds cut steps) a budget next inherited = true ∧
      (closesAllNew a budget next cert targets = true ∨
        scan (visitUsing cap seeds cut steps) a budget cert 4096 next = true) := by
  rw [visitUsing, hcut, if_neg (by decide : ¬false = true), if_neg (not_le.mpr hd), Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hc := h.2
  cases hn : nextPrime a.largest with
  | none => simp [hn] at hc
  | some next =>
      simp only [hn, Bool.and_eq_true, Bool.or_eq_true] at hc
      exact ⟨next, rfl, hc.1, hc.2⟩

theorem testRaise_capture {visitChild : Core → Option Margins → Bool} {a : Core} {budget next : ℕ}
    {inherited : Option Margins} (hfit : a.largest ^ 3 ≤ budget)
    (hpossible : canRaise a budget next ≠ some false)
    (h : testRaise visitChild a budget next inherited = true) : visitChild a.raise inherited = true := by
  rw [testRaise, if_pos hfit] at h
  cases hb : canRaise a budget next with
  | none => simp [hb] at h
  | some answer =>
      cases answer with
      | false => exact (hpossible hb).elim
      | true => simpa [hb] using h

def checkRepeated (cap : ℕ) (seeds : SeedData) : Bool :=
  visit cap seeds 46 Core.start none

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

def checkSeedHint (a : Core) (c : Margins) (length : ℕ) : Bool :=
  let weights := Codex470Interval.weightsOf a.factors
  if length = 0 then Codex470Interval.checkCert weights c.margin c.gap
  else Codex470Interval.checkFast weights c.margin c.gap length

theorem checkSeedHint_sound {a : Core} {c : Margins} {length : ℕ}
    (h : checkSeedHint a c length = true) :
    Codex470Interval.Checked (Codex470Interval.weightsOf a.factors) c.margin c.gap := by
  unfold checkSeedHint at h
  split at h
  · exact Codex470Interval.checkCert_sound h
  · exact Codex470Interval.checkFast_sound h

def verifiedSeedsWith (hints : SeedData) (length : Core → ℕ) : SeedData := fun a ↦ do
  let c ← hints a
  if checkSeedHint a c (length a) then some c else none

def verifiedSeeds (hints : SeedData) : SeedData := verifiedSeedsWith hints fun _ ↦ 0

theorem verifiedSeedsWith_sound {hints : SeedData} {length : Core → ℕ} {a : Core} {c : Margins}
    (valid : a.Valid) (h : verifiedSeedsWith hints length a = some c) : C2Lift.Cert a.value c.margin c.gap := by
  cases hint : hints a with
  | none => simp [verifiedSeedsWith, hint] at h
  | some guess =>
      by_cases checked : checkSeedHint a guess (length a) = true
      · have hc : guess = c := by simpa [verifiedSeedsWith, hint, checked] using h
        rw [← hc, valid.factorValue_eq]
        exact Codex470Interval.checked_lift valid.factorPrimes (checkSeedHint_sound checked)
      · simp [verifiedSeedsWith, hint, checked] at h

theorem verifiedSeeds_sound {hints : SeedData} {a : Core} {c : Margins}
    (valid : a.Valid) (h : verifiedSeeds hints a = some c) : C2Lift.Cert a.value c.margin c.gap :=
  verifiedSeedsWith_sound valid h

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

theorem Power.Valid.ext {f g : Power} (hf : f.Valid) (hg : g.Valid)
    (hp : f.prime = g.prime) (he : f.exponent = g.exponent) : f = g := by
  cases f with
  | mk p e value sig =>
      cases g with
      | mk p' e' value' sig' =>
          change p = p' at hp
          change e = e' at he
          subst p'
          subst e'
          exact congrArg₂ (Power.mk p e) (hf.value_eq.trans hg.value_eq.symm)
            (hf.sigma_eq.trans hg.sigma_eq.symm)

theorem Core.Valid.ext {a b : Core} (ha : a.Valid) (hb : b.Valid) (h : a.powers = b.powers) :
    a = b := by
  cases a with
  | mk av asig af =>
      cases b with
      | mk bv bsig bf =>
          change af = bf at h
          subst bf
          exact congrArg₂ (fun v s ↦ Core.mk v s af) (ha.value_eq.trans hb.value_eq.symm)
            (ha.sigma_eq.trans hb.sigma_eq.symm)

/-- Exponents below the current largest prime are frozen. Its own exponent can still rise. -/
def Placed (a b : Core) : Prop :=
  ∃ (above below : List Power) (current full : Power),
    a.powers = current :: below ∧ b.powers = above ++ full :: below ∧
    current.prime = full.prime ∧ current.exponent ≤ full.exponent

def Core.weight (a : Core) : ℕ := (a.powers.map Power.exponent).sum

theorem Placed.weight_le {a b : Core} (h : Placed a b) : a.weight ≤ b.weight := by
  obtain ⟨above, below, current, full, ha, hb, _, hexp⟩ := h
  simp only [Core.weight, ha, hb, List.map_cons, List.map_append, List.sum_append, List.sum_cons]
  omega

theorem Placed.dvd {a b : Core} (ha : a.Valid) (hb : b.Valid) (h : Placed a b) : a.value ∣ b.value := by
  obtain ⟨above, below, current, full, haList, hbList, hp, he⟩ := h
  have hc := ha.validPowers current (by simp [haList])
  have hf := hb.validPowers full (by simp [hbList])
  have hd : current.value ∣ full.value := by
    rw [hc.value_eq, hf.value_eq, hp]
    exact pow_dvd_pow _ he
  obtain ⟨u, hu⟩ := hd
  refine ⟨(above.map Power.value).prod * u, ?_⟩
  simp only [ha.value_eq, hb.value_eq, haList, hbList, List.map_cons, List.prod_cons, List.map_append,
    List.prod_append, hu]
  ring

theorem Placed.largest_le {a b : Core} (hb : b.Valid) (h : Placed a b) : a.largest ≤ b.largest := by
  obtain ⟨above, below, current, full, haList, hbList, hp, _⟩ := h
  rw [Core.largest, haList, List.head!_cons, hp]
  exact hb.le_largest (by simp [hbList])

theorem Placed.frozen {a b : Core} {p : ℕ} (h : Placed (a.extend p) b) :
    ∃ large f, b.powers = large ++ f :: a.powers ∧ f.prime = p := by
  obtain ⟨above, below, current, full, haList, hbList, hp, _⟩ := h
  simp only [Core.extend, List.cons.injEq] at haList
  obtain ⟨rfl, rfl⟩ := haList
  exact ⟨above, full, hbList, hp.symm⟩

theorem Core.Valid.three_le_largest {a : Core} (ha : a.Valid) : 3 ≤ a.largest := by
  cases h : a.powers with
  | nil => exact (ha.nonempty h).elim
  | cons f rest =>
      have hf := ha.validPowers f (by simp [h])
      have ht := hf.prime.two_le
      have ho := Nat.odd_iff.mp hf.odd
      simpa [Core.largest, h] using (show 3 ≤ f.prime by omega)

theorem Core.weight_extend {a : Core} {p : ℕ} : (a.extend p).weight = a.weight + 1 := by
  simp [Core.weight, Core.extend, Power.first, Nat.add_comm]

theorem Core.weight_raise {a : Core} (h : a.Valid) : a.raise.weight = a.weight + 1 := by
  cases hlist : a.powers with
  | nil => exact (h.nonempty hlist).elim
  | cons p rest => simp [Core.weight, Core.raise, hlist, Power.raise, Nat.add_right_comm]

theorem Placed.step {a b : Core} (ha : a.Valid) (hb : b.Valid) (h : Placed a b) :
    a = b ∨ Placed a.raise b ∨ ∃ p, p.Prime ∧ Odd p ∧ a.largest < p ∧ Placed (a.extend p) b := by
  obtain ⟨above, below, current, full, haList, hbList, hp, hle⟩ := h
  rcases lt_or_eq_of_le hle with hlt | heq
  · right
    left
    refine ⟨above, below, current.raise, full, ?_, hbList, hp, ?_⟩
    · simp [Core.raise, haList]
    · change current.exponent + 1 ≤ full.exponent
      omega
  · have hf : full.Valid := hb.validPowers full (by simp [hbList])
    have hc : current.Valid := ha.validPowers current (by simp [haList])
    have same := hc.ext hf hp heq
    by_cases habove : above = []
    · left
      exact ha.ext hb (by simp [haList, hbList, habove, same])
    · obtain ⟨p, before, hlast⟩ : ∃ p before, above = before ++ [p] := by
        exact ⟨above.getLast habove, above.dropLast, (List.dropLast_append_getLast habove).symm⟩
      have hpabove : p ∈ above := by simp [hlast]
      have hpfull : p.Valid := hb.validPowers p (by simp [hbList, hpabove])
      have hgt : full.prime < p.prime := by
        have hordered := hb.ordered
        simp only [hbList, List.map_append, List.map_cons, List.pairwise_append] at hordered
        exact hordered.2.2 _ (List.mem_map.mpr ⟨p, hpabove, rfl⟩) _ (by simp)
      right
      right
      refine ⟨p.prime, hpfull.prime, hpfull.odd, ?_, before, current :: below,
        Power.first p.prime, p, ?_, ?_, rfl, hpfull.positiveExponent⟩
      · simpa [Core.largest, haList, same] using hgt
      · simp [Core.extend, haList]
      · simp [hbList, hlast, same, List.append_assoc]

theorem Core.Valid.weight_bound {a : Core} (h : a.Valid) : 3 ^ a.weight ≤ a.value := by
  rw [Core.weight, h.value_eq]
  have aux : ∀ powers : List Power, (∀ p ∈ powers, p.Valid) →
      3 ^ (powers.map Power.exponent).sum ≤ (powers.map Power.value).prod := by
    intro fs hp
    induction fs with
    | nil => decide
    | cons f rest ih =>
        have hf := hp f (by simp)
        have hodd : f.prime % 2 = 1 := Nat.odd_iff.mp hf.odd
        have htwo := hf.prime.two_le
        simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, hf.value_eq]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (ih (fun p hm ↦ hp p (by simp [hm])))
  exact aux _ h.validPowers

def Core.ofNumber (n : ℕ) : Core :=
  ⟨n, ArithmeticFunction.sigma 1 n,
    (n.primeFactors.sort (· ≥ ·)).map fun p ↦ Power.ofExponent p (n.factorization p)⟩

theorem Core.valid_ofNumber {n : ℕ} (hn : 1 < n) (hodd : Odd n) : (Core.ofNumber n).Valid := by
  let support := n.primeFactors.sort (· ≥ ·)
  let powers := support.map fun p ↦ Power.ofExponent p (n.factorization p)
  have hn0 : n ≠ 0 := by omega
  have hordered : (powers.map Power.prime).Pairwise (· > ·) := by
    change ((support.map _).map Power.prime).Pairwise _
    rw [List.map_map]
    change (support.map id).Pairwise _
    rw [List.map_id]
    exact (Finset.sortedGT_sort n.primeFactors).pairwise
  have hp : ∀ f ∈ powers, f.Valid := by
    intro f hf
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hf
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort _).mp hm
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
    exact ⟨hprime, hodd.of_dvd_nat hdvd, hprime.factorization_pos_of_dvd hn0 hdvd, rfl, rfl⟩
  have hv : (powers.map Power.value).prod = n := by
    simp only [powers, List.map_map, Function.comp_def, Power.ofExponent]
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hs := (powerProducts hordered hp).2.2
  rw [hv] at hs
  have hnonempty : powers ≠ [] := by
    intro he
    simp [he] at hv
    omega
  exact ⟨hnonempty, hordered, hp, hv.symm, hs⟩

theorem Placed.start {b : Core} (hb : b.Valid) (three : 3 ∣ b.value) : Placed Core.start b := by
  have hm : 3 ∈ b.value.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, three, hb.value_pos.ne'⟩
  rw [hb.primeFactors, List.mem_toFinset] at hm
  obtain ⟨p, hm, hp⟩ := List.mem_map.mp hm
  obtain ⟨higher, lower, hsplit⟩ := List.append_of_mem hm
  have hpv := hb.validPowers p hm
  have hlo : lower = [] := by
    cases lower with
    | nil => rfl
    | cons q qs =>
        exfalso
        have ho := hb.ordered
        rw [hsplit, List.map_append, List.pairwise_append] at ho
        have hlt := (List.pairwise_cons.mp ho.2.1).1 q.prime (by simp)
        have hv := hb.validPowers q (by simp [hsplit])
        have hq := hv.prime.two_le
        have hqo := Nat.odd_iff.mp hv.odd
        omega
  refine ⟨higher, [], Power.first 3, p, rfl, ?_, hp.symm, hpv.positiveExponent⟩
  rwa [hlo] at hsplit

/-- Local implications needed to replay one admissible repeated-prime candidate through the tree. -/
structure TraversalRules (cap : ℕ) (b : Core) (Closed : Prop) : Prop where
  deficient : ∀ a, a.Valid → Placed a b → a.sigma < 2 * a.value
  terminal : ∀ cert, (∀ c ∈ cert, C2Lift.Cert b.value c.margin c.gap) →
    checkCore b cert ((cap - 1) / b.value) = true → Closed
  raise : ∀ a next, a.Valid → Placed a b → Placed a.raise b → nextPrime a.largest = some next →
    let budget := (cap - 1) / a.value
    a.largest ^ 3 ≤ budget ∧ canRaise a budget next ≠ some false
  extend : ∀ a p next cert, a.Valid → Placed a b → Placed (a.extend p) b →
    p.Prime → Odd p → a.largest < p → nextPrime a.largest = some next →
    (∀ c ∈ cert, C2Lift.Cert a.value c.margin c.gap) →
    let budget := (cap - 1) / a.value
    let targets := newTargets a cert
    p ^ 3 ≤ budget ∧ closesAllNew a budget next cert targets = false ∧
    (∀ r, 3 ≤ r → r % 2 = 1 → r ≤ p →
      mayBeAbundant budget a.sigma a.value r a.powers.length ≠ some false)

def SeedData.Sound (seeds : SeedData) : Prop :=
  ∀ a c, a.Valid → seeds a = some c → C2Lift.Cert a.value c.margin c.gap

theorem nextMargin_sound {seeds : SeedData} {a : Core} {inherited : Option Margins}
    (valid : a.Valid) (hseed : SeedData.Sound seeds) (hin : ∀ c ∈ inherited, c.Stable a) :
    ∀ c ∈ nextMargin seeds a inherited, C2Lift.Cert a.value c.margin c.gap := by
  intro c hc
  cases inherited with
  | none => exact hseed a c valid (by simpa [nextMargin] using hc)
  | some margin =>
      have he : margin = c := by simpa [nextMargin, eq_comm] using hc
      subst margin
      exact (hin c (by simp)).cert

theorem visitUsing_follows {cap fuel : ℕ} {seeds : SeedData} {cut : ReplayCut} {a b : Core}
    {inherited : Option Margins}
    {Closed : Prop} (rules : TraversalRules cap b Closed) (hb : b.Valid) (hseed : SeedData.Sound seeds)
    (hcut : ∀ a inherited, a.Valid → Placed a b → (∀ c ∈ inherited, c.Stable a) → cut a inherited = true → Closed)
    (ha : a.Valid) (placed : Placed a b) (range : b.weight < a.weight + fuel)
    (hin : ∀ c ∈ inherited, c.Stable a) (h : visitUsing cap seeds cut fuel a inherited = true) : Closed := by
  induction fuel generalizing a inherited with
  | zero => simp [visitUsing] at h
  | succ fuel ih =>
      by_cases hstop : cut a inherited = true
      · exact hcut a inherited ha placed hin hstop
      have hstop' : cut a inherited = false := Bool.eq_false_iff.mpr hstop
      let budget := (cap - 1) / a.value
      let cert := nextMargin seeds a inherited
      have hdef := rules.deficient a ha placed
      have hcert : ∀ c ∈ cert, C2Lift.Cert a.value c.margin c.gap := nextMargin_sound ha hseed hin
      obtain ⟨hcore, next, hnext, hraise, hscan⟩ := visitUsing_checks hstop' hdef h
      rcases placed.step ha hb with rfl | hstep | ⟨p, hp, ho, hgt, hstep⟩
      · exact rules.terminal cert hcert hcore
      · obtain ⟨fit, can⟩ := rules.raise a next ha placed hstep hnext
        apply ih ha.raise hstep _ (fun c hc ↦ (hin c hc).raise ha)
          (testRaise_capture fit can hraise)
        have := Core.weight_raise ha
        omega
      · have hpmod := Nat.odd_iff.mp ho
        have hmod : a.largest % 2 = 1 := by
          cases hpowers : a.powers with
          | nil => exact (ha.nonempty hpowers).elim
          | cons f rest =>
              have hfo := (ha.validPowers f (by simp [hpowers])).odd
              simpa [Core.largest, hpowers] using Nat.odd_iff.mp hfo
        have hn := nextPrime_bounds hnext
        have hle : next ≤ p := hn.2.2.2 p hp (by omega) (by omega)
        obtain ⟨fit, cut, hab⟩ := rules.extend a p next cert ha placed hstep hp ho hgt hnext hcert
        have hscan' := hscan.resolve_left (fun htrue ↦ Bool.noConfusion (cut.symm.trans htrue))
        have hnmod : next % 2 = 1 := by omega
        have hn3 : 3 ≤ next := by have := hn.1.two_le; omega
        have hchild := scan_capture hp hpmod hnmod hn3 hle fit hab hscan'
        have hkeep : ∀ c ∈ cert.filter (fun c ↦ liftAt a c p), c.Stable (a.extend p) := by
          intro c hc
          cases hcOpt : cert with
          | none => simp [hcOpt] at hc
          | some m =>
              by_cases hl : liftAt a m p = true
              · have he : c = m := by simpa [hcOpt, Option.filter, hl, eq_comm] using hc
                subst c
                exact liftAt_sound ha hdef hp hgt (hcert m (by simp [hcOpt])) hl
              · simp [hcOpt, Option.filter, hl] at hc
        have hval := ha.extend hp ho (fun f hf ↦ (ha.le_largest hf).trans_lt hgt)
        apply ih hval hstep _ hkeep hchild
        have := Core.weight_extend (a := a) (p := p)
        omega

theorem visit_follows {cap fuel : ℕ} {seeds : SeedData} {a b : Core} {inherited : Option Margins}
    {Closed : Prop} (rules : TraversalRules cap b Closed) (hb : b.Valid) (hseed : SeedData.Sound seeds)
    (ha : a.Valid) (placed : Placed a b) (range : b.weight < a.weight + fuel)
    (hin : ∀ c ∈ inherited, c.Stable a) (h : visit cap seeds fuel a inherited = true) : Closed :=
  visitUsing_follows rules hb hseed (fun _ _ _ _ _ contradiction ↦ Bool.noConfusion contradiction)
    ha placed range hin h

theorem checkRepeated_of_rules {seeds : SeedData} {b : Core} {Closed : Prop}
    (rules : TraversalRules (10 ^ 21) b Closed) (hb : b.Valid) (hseed : SeedData.Sound seeds)
    (hval : b.value < 10 ^ 21) (placed : Placed Core.start b)
    (h : checkRepeated (10 ^ 21) seeds = true) : Closed := by
  have hr : b.weight < 46 := by
    by_contra! hbig
    have hbase : 10 ^ 21 ≤ (3 : ℕ) ^ 46 := by decide
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hbig
    exact (not_lt_of_ge (hbase.trans (hpow.trans hb.weight_bound))) hval
  exact visit_follows rules hb hseed Core.start_valid placed (by omega) (by simp) h

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

theorem geometric_mul_pred {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    geometric p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simpa [geometric] using Nat.sub_add_cancel hp
  | succ e ih =>
      calc
        geometric p (e + 1) * (p - 1) + 1 =
            (geometric p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by rw [geometric]; ring
        _ = p ^ (e + 1) * ((p - 1) + 1) := by rw [ih]; ring
        _ = p ^ (e + 1 + 1) := by rw [Nat.sub_add_cancel hp, ← pow_succ]

theorem Power.Valid.ratioLimit {f : Power} (hf : f.Valid) :
    f.sigma * (f.prime - 1) ≤ f.value * f.prime := by
  have hh := geometric_mul_pred hf.prime.one_lt.le f.exponent
  rw [pow_succ, ← hf.sigma_eq, ← hf.value_eq] at hh
  omega

theorem ratioLimit_list {fs : List Power} (valid : ∀ f ∈ fs, f.Valid) :
    (fs.map Power.sigma).prod * (fs.map (fun f ↦ f.prime - 1)).prod ≤
      (fs.map Power.value).prod * (fs.map Power.prime).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
      have hf := (valid f (by simp)).ratioLimit
      have hrest := ih (fun x hx ↦ valid x (by simp [hx]))
      simp only [List.map_cons, List.prod_cons]
      calc
        _ = (f.sigma * (f.prime - 1)) *
            ((rest.map Power.sigma).prod * (rest.map (fun f ↦ f.prime - 1)).prod) := by ring
        _ ≤ (f.value * f.prime) * ((rest.map Power.value).prod * (rest.map Power.prime).prod) :=
          Nat.mul_le_mul hf hrest
        _ = _ := by ring

theorem powerValues_pos {fs : List Power} (h : ∀ f ∈ fs, f.Valid) :
    0 < (fs.map Power.value).prod := by
  apply List.prod_pos
  intro d hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
  have hv := h f hf
  rw [hv.value_eq]
  exact pow_pos hv.prime.pos _

theorem powerValues_ge_support {fs : List Power} (h : ∀ f ∈ fs, f.Valid) :
    (fs.map Power.prime).prod ≤ (fs.map Power.value).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
      have hf := h f (by simp)
      simp only [List.map_cons, List.prod_cons]
      rw [hf.value_eq]
      exact Nat.mul_le_mul (Nat.le_self_pow hf.positiveExponent.ne' _) (ih fun p hp ↦ h p (by simp [hp]))

theorem ratioLimit_abundant {fs : List Power} {m s : ℕ} (hvalid : ∀ f ∈ fs, f.Valid)
    (h : 2 * m * (fs.map Power.value).prod < s * (fs.map Power.sigma).prod) :
    2 * m * (fs.map (fun f ↦ f.prime - 1)).prod < s * (fs.map Power.prime).prod := by
  have hden : 0 < (fs.map fun f ↦ f.prime - 1).prod := by
    apply List.prod_pos
    intro d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
    have htwo := (hvalid f hf).prime.two_le
    omega
  apply (Nat.mul_lt_mul_right (powerValues_pos hvalid)).mp
  calc
    _ = (2 * m * (fs.map Power.value).prod) * (fs.map (fun f ↦ f.prime - 1)).prod := by ring
    _ < (s * (fs.map Power.sigma).prod) * (fs.map (fun f ↦ f.prime - 1)).prod :=
      Nat.mul_lt_mul_of_pos_right h hden
    _ ≤ s * (fs.map Power.prime).prod * (fs.map Power.value).prod := by
      rw [mul_assoc, mul_assoc, mul_comm (fs.map Power.prime).prod]
      exact Nat.mul_le_mul_left s (ratioLimit_list hvalid)

theorem powerSizeFloor {f : Power} {fs : List Power} (h : ∀ t ∈ f :: fs, t.Valid)
    (exponent : 2 ≤ f.exponent) :
    sizeFloor ((f :: fs).reverse.map Power.prime) ≤ ((f :: fs).map Power.value).prod := by
  have hf := h f (by simp)
  have hpow := Nat.pow_le_pow_right hf.prime.pos exponent
  have htail := powerValues_ge_support (fs := fs) (fun t ht ↦ h t (by simp [ht]))
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, sizeFloor,
    List.getLastD_concat, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    List.map_reverse, List.prod_reverse, hf.value_eq]
  rw [mul_assoc, ← pow_two, mul_comm (fs.map Power.prime).prod]
  exact Nat.mul_le_mul hpow htail

theorem geometric_mod_two {p : ℕ} (hodd : p % 2 = 1) (e : ℕ) :
    geometric p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
      have hh : (p ^ (e + 1)) % 2 = 1 := by simp [Nat.pow_mod, hodd]
      rw [geometric, Nat.add_mod, ih, hh]
      omega

theorem exponents_even_of_odd_prod {fs : List Power} (h : ∀ f ∈ fs, f.Valid)
    (hodd : (fs.map Power.sigma).prod % 2 = 1) : ∀ f ∈ fs, 2 ≤ f.exponent := by
  intro f hf
  have hv := h f hf
  by_contra! hsmall
  have he : f.exponent = 1 := by have := hv.positiveExponent; omega
  have htwo : 2 ∣ f.sigma := by
    rw [Nat.dvd_iff_mod_eq_zero, hv.sigma_eq, geometric_mod_two (Nat.odd_iff.mp hv.odd), he]
  have hd : f.sigma ∣ (fs.map Power.sigma).prod := List.dvd_prod (List.mem_map.mpr ⟨f, hf, rfl⟩)
  have hf := Nat.mod_eq_zero_of_dvd (htwo.trans hd)
  omega

theorem minSuffix_power_le {rs : List Power} {least count : ℕ} {square : Bool}
    (hleast : 2 ≤ least) (hcount : count ≤ rs.length)
    (ordered : (rs.map Power.prime).Pairwise (· < ·)) (valid : ∀ f ∈ rs, f.Valid)
    (hprimes : ∀ f ∈ rs, least ≤ f.prime ∧ f.prime % 2 = least % 2)
    (hfinal : ∀ h : rs ≠ [], 2 ≤ (rs.getLast h).exponent)
    (hSquare : square = true → ∀ f ∈ rs, 2 ≤ f.exponent) :
    minSuffix least count square ≤ (rs.map Power.value).prod := by
  match count with
  | 0 => exact Nat.one_le_of_lt (powerValues_pos valid)
  | 1 =>
      have hr : rs ≠ [] := by intro h; simp [h] at hcount
      let q := rs.getLast hr
      have hm := List.getLast_mem hr
      have hq := valid q hm
      have hq2 : least ^ 2 ≤ q.value := by
        rw [hq.value_eq]
        exact (Nat.pow_le_pow_left (hprimes q hm).1 2).trans (Nat.pow_le_pow_right hq.prime.pos (hfinal hr))
      exact hq2.trans (Nat.le_of_dvd (powerValues_pos valid) (List.dvd_prod (List.mem_map.mpr ⟨q, hm, rfl⟩)))
  | k + 2 =>
      cases rs with
      | nil => simp at hcount
      | cons f tail =>
          have hf := valid f (by simp)
          have hlo := hprimes f (by simp)
          have horder := List.pairwise_cons.mp ordered
          have htail : ∀ t ∈ tail, least + 2 ≤ t.prime ∧ t.prime % 2 = (least + 2) % 2 := by
            intro t ht
            have hts := hprimes t (by simp [ht])
            have hlt := horder.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
            exact ⟨by omega, by omega⟩
          have hnext : minSuffix (least + 2) (k + 1) square ≤ (tail.map Power.value).prod := by
            apply minSuffix_power_le (by omega) (by simp only [List.length_cons] at hcount; omega)
              horder.2 (fun t ht ↦ valid t (by simp [ht])) htail
            · intro ht
              have hb := hfinal (List.cons_ne_nil _ _)
              rwa [List.getLast_cons ht] at hb
            · exact fun ht t hm ↦ hSquare ht t (by simp [hm])
          have hfirst : (if square then least ^ 2 else least) ≤ f.value := by
            rw [hf.value_eq]
            cases square with
            | false => exact hlo.1.trans (Nat.le_self_pow hf.positiveExponent.ne' _)
            | true =>
                change least ^ 2 ≤ f.prime ^ f.exponent
                exact (Nat.pow_le_pow_left hlo.1 2).trans
                  (Nat.pow_le_pow_right hf.prime.pos (hSquare rfl f (by simp)))
          simpa only [minSuffix, List.map_cons, List.prod_cons] using Nat.mul_le_mul hfirst hnext
termination_by count

theorem Core.ofNumber_exp {n : ℕ} {f : Power} (h : f ∈ (Core.ofNumber n).powers) :
    f.exponent = n.factorization f.prime := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem Core.Valid.largest_mem {a : Core} (valid : a.Valid) : a.largest ∈ a.value.primeFactors := by
  rw [valid.primeFactors, List.mem_toFinset]
  cases he : a.powers with
  | nil => exact (valid.nonempty he).elim
  | cons f rest => simp [Core.largest, he]

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

open ArithmeticFunction

structure RepeatedTarget (b : Core) (q k e : ℕ) : Prop where
  valid : b.Valid
  three : 3 ∣ b.value
  odd : Odd (b.value * q ^ k)
  small : b.value * q ^ k < 10 ^ 21
  abundant : (b.value * q ^ k).Abundant
  primitive : ∀ d ∈ (b.value * q ^ k).properDivisors, d.Deficient
  excess : (sigma 1 (b.value * q ^ k) : ℤ) = 2 * (b.value : ℤ) * (q : ℤ) ^ k + e
  terminal : TerminalFacts b q k e ((10 ^ 21 - 1) / b.value)
  noInterval : ∀ c : Margins, C2Lift.Cert b.value c.margin c.gap →
    e < c.margin ∧ b.sigma.gcd (2 * b.value) < c.margin

theorem RepeatedTarget.b_lt {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e) :
    b.value < b.value * q ^ k := by
  have hq := h.terminal.prime.two_le
  have he := h.terminal.exponent
  have hpow : 1 < q ^ k := (by omega : 1 < q).trans_le (Nat.le_self_pow (by omega) q)
  have hmul := Nat.mul_lt_mul_of_pos_left hpow h.valid.value_pos
  rwa [Nat.mul_one] at hmul

theorem RepeatedTarget.deficient {b a : Core} {q k e : ℕ} (h : RepeatedTarget b q k e)
    (ha : a.Valid) (hplaced : Placed a b) : a.sigma < 2 * a.value := by
  have hd := hplaced.dvd ha h.valid
  have hle := Nat.le_of_dvd h.valid.value_pos hd
  have hm : a.value ∈ (b.value * q ^ k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hd.trans (dvd_mul_right _ _), hle.trans_lt h.b_lt⟩
  have hdef : (∑ d ∈ a.value.properDivisors, d) < a.value := h.primitive a.value hm
  rw [ha.sigma_actual, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem RepeatedTarget.abundant_nat {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e) :
    2 * (b.value * q ^ k) < sigma 1 (b.value * q ^ k) := by
  simpa [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp h.abundant

theorem RepeatedTarget.terminal_sound {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e)
    {cert : Option Margins} (hcert : ∀ c ∈ cert, C2Lift.Cert b.value c.margin c.gap)
    (hcheck : checkCore b cert ((10 ^ 21 - 1) / b.value) = true) :
    ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e :=
  checkCore_sound h.valid h.terminal hcert h.noInterval hcheck

theorem Placed.raised {a b : Core} (ha : a.Valid) (h : Placed a.raise b) :
    ∃ (above below : List Power) (current full : Power),
      a.powers = current :: below ∧ b.powers = above ++ full :: below ∧
      current.prime = full.prime ∧ current.exponent < full.exponent := by
  cases he : a.powers with
  | nil => exact (ha.nonempty he).elim
  | cons f rest =>
      obtain ⟨above, below, current, full, hf, hb, hp, hexp⟩ := h
      simp only [Core.raise, he, List.cons.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨above, rest, f, full, rfl, hb, hp, by change f.exponent + 1 ≤ full.exponent at hexp; omega⟩

theorem Core.raise_value {a : Core} (ha : a.Valid) : a.raise.value = a.value * a.largest := by
  cases he : a.powers with
  | nil => exact (ha.nonempty he).elim
  | cons f rest => simp [Core.raise, Core.largest, he]

theorem RepeatedTarget.raise_fit {a b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e)
    (ha : a.Valid) (hplaced : Placed a b) (hraise : Placed a.raise b) :
    a.largest ^ 3 ≤ (10 ^ 21 - 1) / a.value := by
  have hpq : a.largest < q := (hplaced.largest_le h.valid).trans_lt h.terminal.largest
  have hp2 : a.largest ^ 2 ≤ q ^ k := (Nat.pow_le_pow_left hpq.le 2).trans
    (Nat.pow_le_pow_right h.terminal.prime.pos h.terminal.exponent)
  have hb : a.value * a.largest ≤ b.value := by
    rw [← Core.raise_value ha]
    exact Nat.le_of_dvd h.valid.value_pos (hraise.dvd ha.raise h.valid)
  have hsmall := (Nat.mul_le_mul hb hp2).trans_lt h.small
  apply (Nat.le_div_iff_mul_le ha.value_pos).mpr
  have heq : a.largest ^ 3 * a.value = (a.value * a.largest) * a.largest ^ 2 := by ring
  rw [heq]
  omega

theorem RepeatedTarget.no_coprime_cut {a b : Core} {q k e u least : ℕ}
    (h : RepeatedTarget b q k e) (ha : a.Valid) (hp : Placed a b) (split : b.value = a.value * u)
    (cop : a.value.Coprime u) (hu : u ≠ 0) (hq : ∀ p ∈ u.primeFactors, p < q)
    (minimum : minSuffix least (max 2 (6 - a.powers.length))
      (sigma 1 (u * q ^ k) % 2 == 1) ≤ u * q ^ k)
    {cert : Option Margins} (checked : ∀ c ∈ cert, C2Lift.Cert a.value c.margin c.gap) :
    closesAllNew a ((10 ^ 21 - 1) / a.value) least cert (newTargets a cert) = false := by
  cases cert with
  | none => rfl
  | some c =>
      let budget := (10 ^ 21 - 1) / a.value
      apply Bool.eq_false_iff.mpr
      intro hc
      have hcert := checked c (by simp)
      have hdec : liftsAll a c budget = true ∧ suffixClosed a least budget (smallTargets a c) = true := by
        simpa [closesAllNew, budget, newTargets] using hc
      have hPS := ha.properSum_eq
      have width : 2 * c.margin ≤ a.properSum + 1 := by
        have h1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 2 * c.gap + 1 by have := hcert.hg; omega)
          (show (0 : ℤ) ≤ 2 * c.margin + 8 * c.gap + 8 by have := hcert.hg; omega)
        have hs := hcert.size
        omega
      obtain ⟨hhalf, hsizeCut, hwidth⟩ := liftAll_bound ha.value_pos (by decide) width hdec.1
      let B := firstNonlifting a.properSum c - 1
      have hw : (B : ℤ) * c.gap ≤ C2Lift.PS a.value - 2 * c.margin + 1 := by
        have hc := (show (↑(B * c.gap + 2 * c.margin) : ℤ) ≤ ↑(a.properSum + 1) by exact_mod_cast hwidth)
        push_cast at hc
        omega
      have hprimeWidths : ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * c.gap ≤ C2Lift.PS a.value - 2 * c.margin + 1 :=
        C2Lift.repeated_bridge (by have := hcert.hg; omega) h.terminal.exponent hq
          (by simpa only [← split] using h.small) (by simpa only [← split] using h.odd) hsizeCut hw
      have bad := C2Lift.bad_at_prefix (E := (e : ℤ)) ha.value_pos hcert
        (by rw [← hPS]; exact_mod_cast hhalf) cop hu hprimeWidths
        (by
          rw [← split, ← h.valid.sigma_actual]
          intro certB
          obtain ⟨he, hg⟩ := h.noInterval c certB
          exact ⟨by exact_mod_cast he, by exact_mod_cast hg⟩)
        (by
          rw [← split]
          rintro ⟨s, hs, hsum⟩
          exact h.terminal.missing ⟨s, hs, Int.ofNat.inj (by simpa [Nat.cast_sum] using hsum)⟩)
        (by rw [← split, ← h.valid.sigma_actual]; exact_mod_cast h.terminal.excess_dvd)
      let x := u * q ^ k
      have hx : a.value * x = b.value * q ^ k := by rw [split, ← mul_assoc]
      have hxodd : Odd x := h.odd.of_dvd_nat (hx ▸ dvd_mul_left x a.value)
      have hcp : a.value.Coprime x := cop.mul_right
        ((ha.coprime_larger h.terminal.prime ((hp.largest_le h.valid).trans_lt h.terminal.largest)).pow_right k)
      have hσ : sigma 1 (a.value * x) = a.sigma * sigma 1 x := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcp, ha.sigma_actual]
      have he_nat : sigma 1 (a.value * x) = 2 * (a.value * x) + e := by
        rw [hx]
        exact_mod_cast (by
          rw [Nat.cast_mul, Nat.cast_pow]
          simpa only [mul_assoc] using h.excess :
          (sigma 1 (b.value * q ^ k) : ℤ) = 2 * ((b.value * q ^ k : ℕ) : ℤ) + e)
      have hpar : a.sigma % 4 = 0 → e % 4 = 2 := by
        intro h4
        have hm : sigma 1 (a.value * x) % 4 = 0 := by
          rw [hσ, Nat.mul_mod, h4]
          simp
        rw [he_nat] at hm
        have hodd := Nat.odd_iff.mp h.odd
        rw [← hx] at hodd
        omega
      have hmissing : ¬∃ s ⊆ a.value.divisors, ∑ d ∈ s, d = e := by
        rintro ⟨s, hs, hsum⟩
        apply bad.2.2.2
        exact ⟨s, hs, by rw [← Nat.cast_sum, hsum]⟩
      have he : e < c.margin := by exact_mod_cast bad.1
      have hd : a.sigma.gcd (2 * a.value) ∣ e := by
        rw [ha.sigma_actual]
        exact_mod_cast bad.2.1
      have hupper : x ≤ budget := by
        apply (Nat.le_div_iff_mul_le ha.value_pos).mpr
        rw [mul_comm, hx]
        have := h.small
        omega
      have he_int : (sigma 1 (a.value * x) : ℤ) = 2 * (a.value : ℤ) * x + e := by
        exact_mod_cast (by simpa only [mul_assoc] using he_nat)
      have hCong := cofactor_congruence ha.sigma_actual hcp he_int
      cases htargets : smallTargets a c with
      | none => simp [htargets, suffixClosed] at hdec
      | some es =>
          have hm := smallTargets_cover ha.factorValue_eq ha.factorPrimes h.terminal.excess_pos he hd hpar hmissing htargets
          have hzero := suffixClosed_sound hm (by omega : sigma 1 x % 2 ≤ 1) hxodd hupper minimum hCong
          rw [htargets, hzero] at hdec
          exact Bool.noConfusion hdec.2

theorem Placed.split_frozen {a b : Core} {p : ℕ} (ha : a.Valid) (hb : b.Valid)
    (hgt : a.largest < p) (h : Placed (a.extend p) b) :
    ∃ u, 0 < u ∧ b.value = a.value * u ∧ a.value.Coprime u ∧
      p ∈ u.primeFactors ∧ (∀ r ∈ u.primeFactors, p ≤ r ∧ r ≤ b.largest) := by
  obtain ⟨above, full, hList, hprime⟩ := h.frozen
  let powers := above ++ [full]
  have hList' : b.powers = powers ++ a.powers := by simp [powers, hList, List.append_assoc]
  have hordered := hb.ordered
  rw [hList', List.map_append, List.pairwise_append] at hordered
  have hvalid : ∀ f ∈ powers, f.Valid := by
    intro f hf
    exact hb.validPowers f (hList' ▸ List.mem_append_left _ hf)
  let u := (powers.map Power.value).prod
  have hu := powerProducts hordered.1 hvalid
  have hp : p ∈ u.primeFactors := by
    rw [hu.2.1, List.mem_toFinset]
    exact List.mem_map.mpr ⟨full, by simp [powers], hprime⟩
  have hbound : ∀ r ∈ u.primeFactors, p ≤ r ∧ r ≤ b.largest := by
    intro r hr
    rw [hu.2.1, List.mem_toFinset] at hr
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    have hfB : f ∈ b.powers := hList' ▸ List.mem_append_left _ hf
    refine ⟨?_, hb.le_largest hfB⟩
    simp only [powers, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · have hbOrdered := hb.ordered
      rw [hList, List.map_append, List.pairwise_append] at hbOrdered
      exact hprime ▸ (hbOrdered.2.2 _ (List.mem_map.mpr ⟨f, hf, rfl⟩) _ (by simp)).le
    · rw [hprime]
  refine ⟨u, hu.1, ?_, ?_, hp, hbound⟩
  · rw [hb.value_eq, ha.value_eq, hList', List.map_append, List.prod_append]
    exact Nat.mul_comm u _
  · apply Nat.coprime_of_dvd
    intro r hr hra hru
    have hm : r ∈ a.value.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hra, ha.value_pos.ne'⟩
    rw [ha.primeFactors, List.mem_toFinset] at hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    have hle := ha.le_largest hf
    have hrp := (hbound _ (Nat.mem_primeFactors.mpr ⟨hr, hru, hu.1.ne'⟩)).1
    omega

theorem RepeatedTarget.extend_fit {a b : Core} {q k e u p : ℕ} (h : RepeatedTarget b q k e)
    (ha : a.Valid) (split : b.value = a.value * u) (hu : 0 < u)
    (hp : p ∈ u.primeFactors) (hpq : p < q) : p ^ 3 ≤ (10 ^ 21 - 1) / a.value := by
  have hpu := Nat.le_of_dvd hu (Nat.dvd_of_mem_primeFactors hp)
  have hp2 : p ^ 2 ≤ q ^ k := (Nat.pow_le_pow_left hpq.le 2).trans
    (Nat.pow_le_pow_right h.terminal.prime.pos h.terminal.exponent)
  apply (Nat.le_div_iff_mul_le ha.value_pos).mpr
  have hcalc : p ^ 3 * a.value ≤ b.value * q ^ k := by
    calc
      _ = a.value * p * p ^ 2 := by ring
      _ ≤ a.value * u * q ^ k := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpu) hp2
      _ = _ := by rw [split]
  have := h.small
  omega

theorem RepeatedTarget.q_odd {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e) : Odd q :=
  h.odd.of_dvd_nat ((dvd_pow_self _ (by have := h.terminal.exponent; omega)).trans (dvd_mul_left _ _))

theorem RepeatedTarget.card_ge {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e) :
    6 ≤ (b.value * q ^ k).primeFactors.card := by
  have hk : k ≠ 0 := by have := h.terminal.exponent; omega
  have hq := h.terminal.prime
  have hcop := (h.valid.coprime_larger hq h.terminal.largest).pow_right k
  rw [Nat.primeFactors_mul h.valid.value_pos.ne' (pow_ne_zero _ hq.ne_zero),
    Finset.card_union_of_disjoint hcop.disjoint_primeFactors, Nat.primeFactors_prime_pow hk hq,
    Finset.card_singleton, h.valid.support]
  have := h.terminal.support
  omega

theorem RepeatedTarget.extend_rules {a b : Core} {q k e p next : ℕ} {cert : Option Margins}
    (h : RepeatedTarget b q k e) (ha : a.Valid) (placed : Placed a b) (new : Placed (a.extend p) b)
    (hp : p.Prime) (hOddP : Odd p) (hgt : a.largest < p) (hnext : nextPrime a.largest = some next)
    (hcert : ∀ c ∈ cert, C2Lift.Cert a.value c.margin c.gap) :
    let budget := (10 ^ 21 - 1) / a.value
    p ^ 3 ≤ budget ∧ closesAllNew a budget next cert (newTargets a cert) = false ∧
    (∀ r, 3 ≤ r → r % 2 = 1 → r ≤ p →
      mayBeAbundant budget a.sigma a.value r a.powers.length ≠ some false) := by
  obtain ⟨u, hu, split, hcopU, hpu, hbounds⟩ := new.split_frozen ha h.valid hgt
  let x := u * q ^ k
  let budget := (10 ^ 21 - 1) / a.value
  have hx : a.value * x = b.value * q ^ k := by rw [split, ← mul_assoc]
  have hpq : p < q := (hbounds p hpu).2.trans_lt h.terminal.largest
  have hq := h.terminal.prime
  have hk := h.terminal.exponent
  have hk0 : k ≠ 0 := by omega
  have hqpow : 1 < q ^ k := hq.one_lt.trans_le (Nat.le_self_pow hk0 _)
  have hxgt : 1 < x := hqpow.trans_le (Nat.le_mul_of_pos_left _ hu)
  have hxodd : Odd x := h.odd.of_dvd_nat (hx ▸ dvd_mul_left x a.value)
  let cx := Core.ofNumber x
  have hv : cx.Valid := Core.valid_ofNumber hxgt hxodd
  have xvalue : cx.value = x := rfl
  have hPF : x.primeFactors = u.primeFactors ∪ {q} := by
    unfold x
    rw [Nat.primeFactors_mul hu.ne' (pow_ne_zero _ hq.ne_zero), Nat.primeFactors_prime_pow hk0 hq]
  have hpX : p ∈ x.primeFactors := by rw [hPF]; exact Finset.mem_union_left _ hpu
  have hqX : q ∈ x.primeFactors := by simp [hPF]
  have hxBounds : ∀ t ∈ x.primeFactors, p ≤ t ∧ t ≤ q := by
    intro t ht
    rw [hPF] at ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact ⟨(hbounds t ht).1, (hbounds t ht).2.trans h.terminal.largest.le⟩
    · obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨hpq.le, le_rfl⟩
  have hcop : a.value.Coprime x := hcopU.mul_right
    ((ha.coprime_larger hq ((placed.largest_le h.valid).trans_lt h.terminal.largest)).pow_right k)
  have hcTotal : 6 ≤ a.powers.length + cx.powers.length := by
    rw [← ha.support, ← hv.support, xvalue, ← Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      ← Nat.primeFactors_mul ha.value_pos.ne' (by omega : x ≠ 0), hx]
    exact h.card_ge
  have hcTwo : 2 ≤ cx.powers.length := by
    rw [← hv.support, xvalue]
    exact Finset.one_lt_card.mpr ⟨p, hpX, q, hqX, hpq.ne⟩
  have hxLargest : cx.largest = q := by
    have hQV : q ∈ cx.value.primeFactors := by rwa [xvalue]
    rw [hv.primeFactors, List.mem_toFinset] at hQV
    obtain ⟨f, hf, hfq⟩ := List.mem_map.mp hQV
    have hl := hv.le_largest hf
    have hr := hv.largest_mem
    rw [xvalue] at hr
    exact le_antisymm (hxBounds _ hr).2 (hfq ▸ hl)
  have headPower : ∃ f fs, cx.powers = f :: fs ∧ 2 ≤ f.exponent := by
    cases hf : cx.powers with
    | nil => exact (hv.nonempty hf).elim
    | cons f fs =>
        refine ⟨f, fs, rfl, ?_⟩
        have hmem : f ∈ (Core.ofNumber x).powers := by change f ∈ cx.powers; simp [hf]
        have hh : f.prime = q := by simpa [Core.largest, hf] using hxLargest
        have hfac : k ≤ x.factorization q := (hq.pow_dvd_iff_le_factorization (by omega : x ≠ 0)).mp
          (dvd_mul_left _ _)
        rw [Core.ofNumber_exp hmem, hh]
        omega
  have hupper : x ≤ budget := by
    apply (Nat.le_div_iff_mul_le ha.value_pos).mpr
    rw [mul_comm, hx]
    have := h.small
    omega
  have hmNext := nextPrime_bounds hnext
  have hAmod : a.largest % 2 = 1 := by
    have hm := ha.largest_mem
    rw [ha.primeFactors, List.mem_toFinset] at hm
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
    exact he ▸ Nat.odd_iff.mp (ha.validPowers f hf).odd
  have hnextmod : next % 2 = 1 := hmNext.2.2.1.trans hAmod
  have hnextle : next ≤ p := hmNext.2.2.2 p hp (by have := Nat.odd_iff.mp hOddP; omega)
    (by rw [hAmod]; exact Nat.odd_iff.mp hOddP)
  have hkmin : minSuffix next (max 2 (6 - a.powers.length)) (sigma 1 x % 2 == 1) ≤ x := by
    rw [← xvalue, hv.value_eq, ← List.prod_reverse, ← List.map_reverse]
    apply minSuffix_power_le hmNext.1.two_le (by rw [List.length_reverse]; omega)
    · simpa only [List.map_reverse, List.pairwise_reverse] using hv.ordered
    · exact fun f hf ↦ hv.validPowers f (List.mem_reverse.mp hf)
    · intro f hf
      have hm := List.mem_reverse.mp hf
      have hpf : f.prime ∈ x.primeFactors := by
        rw [← xvalue, hv.primeFactors, List.mem_toFinset]
        exact List.mem_map.mpr ⟨f, hm, rfl⟩
      exact ⟨hnextle.trans (hxBounds _ hpf).1, (Nat.odd_iff.mp (hv.validPowers f hm).odd).trans hnextmod.symm⟩
    · intro hn
      obtain ⟨f, fs, hfs, hfe⟩ := headPower
      simpa [hfs, List.reverse_cons] using hfe
    · intro hs f hf
      have hxprod : (cx.powers.reverse.map Power.value).prod = x := by
        rw [List.map_reverse, List.prod_reverse, ← hv.value_eq, xvalue]
      rw [hxprod] at hs
      have hall : (cx.powers.map Power.sigma).prod % 2 = 1 := by
        rw [← hv.sigma_eq, hv.sigma_actual, xvalue]
        exact beq_iff_eq.mp hs
      exact exponents_even_of_odd_prod hv.validPowers hall f (List.mem_reverse.mp hf)
  refine ⟨h.extend_fit ha split hu hpu hpq, h.no_coprime_cut ha placed split hcopU hu.ne'
    (fun t ht ↦ (hbounds t ht).2.trans_lt h.terminal.largest) hkmin hcert, ?_⟩
  let rs := cx.powers.reverse.map Power.prime
  have hOrdering : rs.Pairwise (· < ·) := by
    simpa only [rs, List.map_reverse, List.pairwise_reverse] using hv.ordered
  have hSize : sizeFloor rs ≤ budget := by
    obtain ⟨f, fs, hfs, hfe⟩ := headPower
    have hsize := powerSizeFloor (f := f) (fs := fs)
      (fun t ht ↦ hv.validPowers t (by rwa [hfs])) hfe
    have hval : ((f :: fs).map Power.value).prod = x := by rw [← hfs, ← hv.value_eq, xvalue]
    dsimp [rs]
    rw [hfs]
    exact hsize.trans (hval ▸ hupper)
  have hab : 2 * a.value * x < a.sigma * sigma 1 x := by
    have hh := h.abundant_nat
    rw [← hx, isMultiplicative_sigma.map_mul_of_coprime hcop, ← ha.sigma_actual] at hh
    simpa only [mul_assoc] using hh
  have hr := ratioLimit_abundant (m := a.value) (s := a.sigma) hv.validPowers
    (by rwa [← hv.value_eq, ← hv.sigma_eq, hv.sigma_actual, xvalue])
  have hRat : 2 * a.value * (rs.map (· - 1)).prod < a.sigma * rs.prod := by
    simpa [rs, List.map_reverse, List.map_map, Function.comp_def] using hr
  have hsupport : 6 ≤ a.powers.length + rs.length := by simpa [rs] using hcTotal
  intro r hr3 hro hrl hb
  have hin : ∀ t ∈ rs, t.Prime ∧ r ≤ t ∧ t % 2 = r % 2 := by
    intro t ht
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    have hm := List.mem_reverse.mp hf
    have hfv := hv.validPowers f hm
    have hpf : f.prime ∈ x.primeFactors := by
      rw [← xvalue, hv.primeFactors, List.mem_toFinset]
      exact List.mem_map.mpr ⟨f, hm, rfl⟩
    exact ⟨hfv.prime, hrl.trans (hxBounds _ hpf).1, (Nat.odd_iff.mp hfv.odd).trans hro.symm⟩
  exact Bool.noConfusion (mayBeAbundant_sound (by omega) hOrdering hin hSize hsupport hRat hb)

theorem raise_ratio {f : Power} {base baseSum x xSum : ℕ} (hf : f.Valid)
    (h : 2 * (base * f.value) * x < (baseSum * f.sigma) * xSum) :
    2 * (base * (f.prime - 1)) * x < (baseSum * f.prime) * xSum := by
  have hval : 0 < f.value := by rw [hf.value_eq]; exact pow_pos hf.prime.pos _
  have hpred : 0 < f.prime - 1 := by have := hf.prime.two_le; omega
  apply (Nat.mul_lt_mul_right hval).mp
  calc
    _ = (2 * (base * f.value) * x) * (f.prime - 1) := by ring
    _ < ((baseSum * f.sigma) * xSum) * (f.prime - 1) := Nat.mul_lt_mul_of_pos_right h hpred
    _ = (baseSum * xSum) * (f.sigma * (f.prime - 1)) := by ring
    _ ≤ (baseSum * xSum) * (f.value * f.prime) := Nat.mul_le_mul_left _ hf.ratioLimit
    _ = _ := by ring

theorem RepeatedTarget.raise_rules {a b : Core} {q k e next : ℕ} (h : RepeatedTarget b q k e)
    (ha : a.Valid) (placed : Placed a b) (raised : Placed a.raise b)
    (hnext : nextPrime a.largest = some next) :
    let budget := (10 ^ 21 - 1) / a.value
    a.largest ^ 3 ≤ budget ∧ canRaise a budget next ≠ some false := by
  refine ⟨h.raise_fit ha placed raised, ?_⟩
  intro hcan
  obtain ⟨above, below, current, full, haList, hbList, hprime, hexp⟩ := raised.raised ha
  let p := current.prime
  let budget := (10 ^ 21 - 1) / a.value
  let base := (below.map Power.value).prod
  let baseSum := (below.map Power.sigma).prod
  let last := Power.ofExponent q k
  let tail := last :: above
  let x := (tail.map Power.value).prod
  let xsum := (tail.map Power.sigma).prod
  let rs := tail.reverse.map Power.prime
  have hc := ha.validPowers current (by simp [haList])
  have hf := h.valid.validPowers full (by simp [hbList])
  have hlast : last.Valid := ⟨h.terminal.prime, h.q_odd,
    by change 0 < k; have := h.terminal.exponent; omega, rfl, rfl⟩
  have hp : a.largest = p := by simp [Core.largest, haList, p]
  have hval : a.value = current.value * base := by
    rw [ha.value_eq, haList]
    rfl
  have hsig : a.sigma = current.sigma * baseSum := by
    rw [ha.sigma_eq, haList]
    rfl
  have hvPos : 0 < current.value := by rw [hc.value_eq]; exact pow_pos hc.prime.pos _
  have htail : ∀ f ∈ tail, f.Valid := by
    intro f hf'
    change f ∈ last :: above at hf'
    rcases List.mem_cons.mp hf' with rfl | hm
    · exact hlast
    · exact h.valid.validPowers f (by simp [hbList, hm])
  have hAboveLt : ∀ f ∈ above, p < f.prime ∧ f.prime < q := by
    intro f hf
    have hb := h.valid.ordered
    rw [hbList, List.map_append, List.pairwise_append] at hb
    have hl := hb.2.2 _ (List.mem_map.mpr ⟨f, hf, rfl⟩) full.prime (by simp)
    refine ⟨?_, (h.valid.le_largest (by simp [hbList, hf])).trans_lt h.terminal.largest⟩
    change current.prime < f.prime
    rwa [hprime]
  have hOrdered : (tail.map Power.prime).Pairwise (· > ·) := by
    have hb := h.valid.ordered
    rw [hbList, List.map_append, List.pairwise_append] at hb
    simp only [tail, List.map_cons, List.pairwise_cons]
    refine ⟨?_, hb.1⟩
    intro t ht
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact (hAboveLt f hf).2
  have hrOrdered : rs.Pairwise (· < ·) := by
    simpa only [rs, List.map_reverse, List.pairwise_reverse] using hOrdered
  have hpf : b.value * q ^ k = base * full.value * x := by
    rw [h.valid.value_eq, hbList]
    simp only [tail, x, base, last, Power.ofExponent, List.map_cons, List.map_append,
      List.prod_cons, List.prod_append]
    ring
  have hσf : sigma 1 (b.value * q ^ k) = baseSum * full.sigma * xsum := by
    have hcop := (h.valid.coprime_larger h.terminal.prime h.terminal.largest).pow_right k
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ← h.valid.sigma_actual, ← geometric_eq_sigma h.terminal.prime,
      h.valid.sigma_eq, hbList]
    simp only [tail, xsum, baseSum, last, Power.ofExponent, List.map_cons, List.map_append,
      List.prod_cons, List.prod_append]
    ring
  have hbaseRatio : 2 * (base * (p - 1)) * x < (baseSum * p) * xsum := by
    change 2 * (base * (current.prime - 1)) * x < (baseSum * current.prime) * xsum
    rw [hprime]
    apply raise_ratio hf
    have ha := h.abundant_nat
    rw [hσf, hpf] at ha
    simpa only [mul_assoc] using ha
  have hr := ratioLimit_abundant (m := base * (p - 1)) (s := baseSum * p) htail hbaseRatio
  have hrRatio : 2 * (base * (p - 1)) * (rs.map (· - 1)).prod < (baseSum * p) * rs.prod := by
    simpa [rs, List.map_reverse, List.map_map, Function.comp_def] using hr
  have hSupports : 6 ≤ a.powers.length + rs.length := by
    have hs := h.terminal.support
    simp only [hbList, List.length_append, List.length_cons] at hs
    simp only [haList, rs, tail, List.length_map, List.length_reverse, List.length_cons]
    omega
  have hsize : sizeFloor rs ≤ budget / p := by
    have hpow : current.value * p ≤ full.value := by
      rw [hc.value_eq, hf.value_eq, ← hprime, ← pow_succ]
      exact Nat.pow_le_pow_right hc.prime.pos (by omega)
    have hmul : a.value * p * x ≤ b.value * q ^ k := by
      rw [hpf, hval]
      calc
        _ = base * (current.value * p) * x := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    have hbound : x ≤ budget / p := by
      apply (Nat.le_div_iff_mul_le hc.prime.pos).mpr
      apply (Nat.le_div_iff_mul_le ha.value_pos).mpr
      have hin : x * p * a.value = a.value * p * x := by ring
      rw [hin]
      have := h.small
      omega
    exact (powerSizeFloor htail h.terminal.exponent).trans hbound
  have hNext := nextPrime_bounds hnext
  have hMod := Nat.odd_iff.mp hc.odd
  have hpNextMod : next % 2 = 1 := by rw [hNext.2.2.1, hp]; exact hMod
  have hall : ∀ t ∈ rs, t.Prime ∧ next ≤ t ∧ t % 2 = next % 2 := by
    intro t ht
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    have hm := List.mem_reverse.mp hf
    have hv := htail f hm
    have hmod := Nat.odd_iff.mp hv.odd
    have hgt : p < f.prime := by
      change f ∈ last :: above at hm
      rcases List.mem_cons.mp hm with rfl | hma
      · exact hp ▸ (placed.largest_le h.valid).trans_lt h.terminal.largest
      · exact (hAboveLt f hma).1
    exact ⟨hv.prime, hNext.2.2.2 _ hv.prime (by omega) (by omega), hmod.trans hpNextMod.symm⟩
  have hb : mayBeAbundant (budget / p) (baseSum * p) (base * (p - 1)) next a.powers.length = some false := by
    simpa only [canRaise, budget, hp, haList, List.head!_cons, hval, hsig,
      Nat.mul_div_cancel_left _ hvPos, Nat.mul_div_cancel_left _ hc.sigma_pos] using hcan
  exact Bool.noConfusion (mayBeAbundant_sound hNext.1.two_le hrOrdered hall hsize hSupports hrRatio hb)

theorem RepeatedTarget.rules {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e) :
    TraversalRules (10 ^ 21) b
      (∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e) :=
  ⟨fun _ ↦ h.deficient, fun _ ↦ h.terminal_sound,
    fun _ _ ↦ h.raise_rules, fun _ _ _ _ ↦ h.extend_rules⟩

theorem checkRepeated_target {seeds : SeedData} {b : Core} {q k e : ℕ}
    (h : RepeatedTarget b q k e) (hseed : SeedData.Sound seeds)
    (hcheck : checkRepeated (10 ^ 21) seeds = true) :
    ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e :=
  checkRepeated_of_rules h.rules h.valid hseed (h.b_lt.trans h.small)
    (Placed.start h.valid h.three) hcheck

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

structure PackedSeeds where
  rows : ℕ
  keyBits : ℕ
  marginBits : ℕ
  gapBits : ℕ
  lengthBits : ℕ
  data : ℕ

def PackedSeeds.row (block : PackedSeeds) (index : ℕ) : ℕ × Margins × ℕ :=
  let width := block.keyBits + block.marginBits + block.gapBits + block.lengthBits
  let word := (block.data >>> (index * width)) &&& ((1 <<< width) - 1)
  let key := word &&& ((1 <<< block.keyBits) - 1)
  let rest := word >>> block.keyBits
  let margin := rest &&& ((1 <<< block.marginBits) - 1)
  let rest := rest >>> block.marginBits
  let gap := rest &&& ((1 <<< block.gapBits) - 1)
  (key, ⟨margin, gap⟩, rest >>> block.gapBits)

def PackedSeeds.search (block : PackedSeeds) (key : ℕ) : ℕ → ℕ → ℕ → Option (Margins × ℕ)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
      if lo < hi then
        let middle := (lo + hi) / 2
        let (k, margins, length) := block.row middle
        if key = k then some (margins, length)
        else if key < k then block.search key fuel lo middle
        else block.search key fuel (middle + 1) hi
      else none

def packedHint (directory : ℕ → ℕ → Option PackedSeeds) (a : Core) : Option (Margins × ℕ) := do
  let first :: second :: _ := a.powers.reverse | none
  let block ← directory first.exponent second.prime
  let base := first.value * second.prime
  block.search (a.value / base) 24 0 block.rows

def checkedPackedHints (directory : ℕ → ℕ → Option PackedSeeds) : SeedData := fun a ↦ do
  let (margins, length) ← packedHint directory a
  if checkSeedHint a margins length then some margins else none

theorem checkedPackedHints_sound (directory : ℕ → ℕ → Option PackedSeeds) :
    SeedData.Sound (checkedPackedHints directory) := by
  intro a c ha h
  cases hrow : packedHint directory a with
  | none => simp [checkedPackedHints, hrow] at h
  | some entry =>
      rcases entry with ⟨m, k⟩
      by_cases hm : checkSeedHint a m k = true
      · have he : m = c := by simpa [checkedPackedHints, hrow, hm] using h
        rw [← he, ha.factorValue_eq]
        exact Codex470Interval.checked_lift ha.factorPrimes (checkSeedHint_sound hm)
      · simp [checkedPackedHints, hrow, hm] at h

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

def threeCore (e : ℕ) : Core := ⟨3 ^ e, geometric 3 e, [Power.ofExponent 3 e]⟩

theorem threeCore_valid {e : ℕ} (he : 0 < e) : (threeCore e).Valid := by
  refine ⟨by simp [threeCore], by simp [threeCore], ?_, ?_, ?_⟩
  · intro f hf
    simp only [threeCore, List.mem_singleton] at hf
    subst f
    exact ⟨by change Nat.Prime 3; decide, by change Odd (3 : ℕ); decide, he, rfl, rfl⟩
  · simp [threeCore, Power.ofExponent]
  · simp [threeCore, Power.ofExponent]

theorem threeCore_start : Core.start = threeCore 1 := by rfl

theorem threeCore_raise (e : ℕ) : (threeCore e).raise = threeCore (e + 1) := by
  change Core.mk (3 ^ e * 3) (geometric 3 e / geometric 3 e * (Power.ofExponent 3 e).raise.sigma)
    [(Power.ofExponent 3 e).raise] = threeCore (e + 1)
  rw [Power.raise_eq, Nat.div_self (geometric_pos 3 e), one_mul, ← pow_succ]
  rfl

theorem place_threeCore {b e : ℕ} (h : (Core.ofNumber b).Valid) (h3 : 3 ∣ b)
    (hle : e ≤ b.factorization 3) : Placed (threeCore e) (Core.ofNumber b) := by
  have hm : 3 ∣ (Core.ofNumber b).value := h3
  obtain ⟨above, below, first, full, hfirst, hfull, hprime, _⟩ := Placed.start h hm
  change [Power.first 3] = first :: below at hfirst
  simp only [List.cons.injEq] at hfirst
  obtain ⟨rfl, rfl⟩ := hfirst
  have hLast : full ∈ (Core.ofNumber b).powers := by simp [hfull]
  have hfac : full.exponent = b.factorization full.prime := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hLast
    rfl
  have hp : full.prime = 3 := hprime.symm
  refine ⟨above, [], Power.ofExponent 3 e, full, rfl, hfull, hp.symm, ?_⟩
  rw [hfac, hp]
  exact hle

/-- Search the single-prime prefixes only and check that each possible new prime has a replay key. -/
def frontCover (keys : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
      let a := threeCore e
      let budget := (10 ^ 21 - 1) / a.value
      if a.sigma ≥ 2 * a.value then true else
      match nextPrime a.largest with
      | none => false
      | some p =>
          testRaise (fun _ _ ↦ frontCover keys fuel (e + 1)) a budget p none &&
          scan (fun child _ ↦ keys e child.largest) a budget none 4096 p

theorem frontCover_follows {keys : ℕ → ℕ → Bool} {seeds : SeedData} {b : Core}
    {q k e count fuel : ℕ} (target : RepeatedTarget b q k e) (hseed : seeds.Sound)
    (shards : ∀ e p, keys e p = true →
      visit (10 ^ 21) seeds 46 ((threeCore e).extend p) none = true)
    (hcount : 0 < count) (placed : Placed (threeCore count) b)
    (hrange : b.weight < (threeCore count).weight + fuel)
    (hfront : frontCover keys fuel count = true) :
    ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e := by
  induction fuel generalizing count with
  | zero => simp [frontCover] at hfront
  | succ fuel ih =>
      let a := threeCore count
      let budget := (10 ^ 21 - 1) / a.value
      have ha : a.Valid := threeCore_valid hcount
      have hdef := target.deficient ha placed
      rw [frontCover, if_neg (not_le.mpr hdef)] at hfront
      change (match nextPrime a.largest with
        | none => false
        | some p => testRaise (fun _ _ ↦ frontCover keys fuel (count + 1)) a budget p none &&
            scan (fun child _ ↦ keys count child.largest) a budget none 4096 p) = true at hfront
      cases hnext : nextPrime a.largest with
      | none => simp [hnext] at hfront
      | some next =>
          simp only [hnext, Bool.and_eq_true] at hfront
          rcases placed.step ha target.valid with heq | raised | ⟨p, hp, ho, hgt, new⟩
          · have hlen : a.powers.length = 1 := rfl
            rw [heq] at hlen
            have := target.terminal.support
            omega
          · obtain ⟨hfit, hpossible⟩ := target.raise_rules ha placed raised hnext
            have hc := testRaise_capture hfit hpossible hfront.1
            have hr : (threeCore (count + 1)).weight = a.weight + 1 := by
              rw [← threeCore_raise]
              exact Core.weight_raise ha
            change b.weight < a.weight + (fuel + 1) at hrange
            apply ih (by omega) _ (by omega) hc
            simpa only [a, threeCore_raise] using raised
          · obtain ⟨hfit, _, hab⟩ := target.extend_rules (cert := none) ha placed new hp ho hgt hnext (by simp)
            have hpmod := Nat.odd_iff.mp ho
            have hmod : a.largest % 2 = 1 := by change (3 : ℕ) % 2 = 1; decide
            have hn := nextPrime_bounds hnext
            have hle := hn.2.2.2 p hp (by omega) (by omega)
            have hn2 := hn.1.two_le
            have hkey := scan_capture hp hpmod (by omega) (by omega) hle hfit hab hfront.2
            have hkey' : keys count p = true := hkey
            have hsmall : b.weight < 46 := by
              by_contra! hbig
              have hbase : 10 ^ 21 ≤ (3 : ℕ) ^ 46 := by decide
              have hh := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hbig
              exact (not_lt_of_ge (hbase.trans (hh.trans target.valid.weight_bound)))
                (target.b_lt.trans target.small)
            have hchild : (a.extend p).Valid := ha.extend hp ho (fun f hf ↦ (ha.le_largest hf).trans_lt hgt)
            exact visit_follows target.rules target.valid hseed hchild new (by omega) (by simp)
              (shards count p hkey')

theorem repeatedTarget_from_shards {keys : ℕ → ℕ → Bool} {seeds : SeedData} {b : Core}
    {q k e : ℕ} (target : RepeatedTarget b q k e) (hseed : seeds.Sound)
    (front : frontCover keys 46 1 = true)
    (shards : ∀ e p, keys e p = true →
      visit (10 ^ 21) seeds 46 ((threeCore e).extend p) none = true) :
    ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e := by
  have placed := Placed.start target.valid target.three
  rw [threeCore_start] at placed
  have hsmall : b.weight < 46 := by
    by_contra! hbig
    have hbase : 10 ^ 21 ≤ (3 : ℕ) ^ 46 := by decide
    have hh := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hbig
    exact (not_lt_of_ge (hbase.trans (hh.trans target.valid.weight_bound))) (target.b_lt.trans target.small)
  exact frontCover_follows target hseed shards (by decide) placed (by omega) front

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

def ReplaySound (a : Core) (inherited : Option Margins) : Prop :=
  ∀ {b : Core} {q k e : ℕ}, RepeatedTarget b q k e → a.Valid → Placed a b →
    (∀ c ∈ inherited, c.Stable a) →
    ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e

structure CertifiedShard where
  core : Core
  inherited : Option Margins
  sound : ReplaySound core inherited

def cutAtShard (find : ℕ → Option CertifiedShard) : ReplayCut := fun a c ↦
  (find a.value).any (fun entry ↦ decide (entry.core = a ∧ entry.inherited = c))

theorem cutAtShard_sound {find : ℕ → Option CertifiedShard} {a : Core} {inherited : Option Margins}
    (h : cutAtShard find a inherited = true) : ReplaySound a inherited := by
  cases lookup : find a.value with
  | none => simp [cutAtShard, lookup] at h
  | some entry =>
      have hKey : entry.core = a ∧ entry.inherited = inherited := by
        simpa [cutAtShard, lookup] using h
      rw [← hKey.1, ← hKey.2]
      intro b q k e target valid placed kept
      exact entry.sound target valid placed kept

theorem RepeatedTarget.weight_lt {b : Core} {q k e : ℕ} (h : RepeatedTarget b q k e) :
    b.weight < 46 := by
  by_contra! hbig
  have hbase : 10 ^ 21 ≤ (3 : ℕ) ^ 46 := by decide
  have hh := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hbig
  exact (not_lt_of_ge (hbase.trans (hh.trans h.valid.weight_bound))) (h.b_lt.trans h.small)

theorem replaySound_of_check {seeds : SeedData} {find : ℕ → Option CertifiedShard}
    {a : Core} {inherited : Option Margins} (hseed : seeds.Sound)
    (h : visitUsing (10 ^ 21) seeds (cutAtShard find) 46 a inherited = true) :
    ReplaySound a inherited := by
  intro b q k e target valid placed hInherited
  exact visitUsing_follows target.rules target.valid hseed
    (fun _ _ hv hp hi hc ↦ cutAtShard_sound hc target hv hp hi) valid placed
    (by have := target.weight_lt; omega) hInherited h

theorem repeatedTarget_from_nested_shards {seeds : SeedData} {find : ℕ → Option CertifiedShard}
    {b : Core} {q k e : ℕ} (hseed : seeds.Sound)
    (check : visitUsing (10 ^ 21) seeds (cutAtShard find) 46 Core.start none = true)
    (target : RepeatedTarget b q k e) :
    ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e :=
  replaySound_of_check hseed check target Core.start_valid
    (Placed.start target.valid target.three) (by simp)

end OMA.Codex470Repeated


namespace OMA.Codex470Repeated

open ArithmeticFunction

/-- The reduced divisor-sum proof is from codex-terra's simple-prime terminal checker. -/
theorem valid_primitive_data_repeated {a : Core} (h : a.Valid) (f : Power) (hf : f ∈ a.powers) :
    f.prime.Prime ∧ f.prime ∣ a.value ∧
      sigma 1 (a.value / f.prime) = a.sigma / f.sigma * (f.sigma - f.value) := by
  classical
  let rest := a.powers.erase f
  have hsub : rest.Sublist a.powers := List.erase_sublist
  have hperm : a.powers.Perm (f :: rest) := List.perm_cons_erase hf
  have hF := h.validPowers f hf
  have horder := h.ordered.sublist (hsub.map Power.prime)
  have hr := Codex470Repeated.powerProducts horder (fun t ht ↦ h.validPowers t (hsub.subset ht))
  let z := (rest.map Power.value).prod
  let Sz := (rest.map Power.sigma).prod
  change 0 < z ∧ z.primeFactors = (rest.map Power.prime).toFinset ∧ sigma 1 z = Sz at hr
  have hv : a.value = f.value * z := h.value_eq.trans (List.Perm.prod_eq (hperm.map Power.value))
  have hs : a.sigma = f.sigma * Sz := h.sigma_eq.trans (List.Perm.prod_eq (hperm.map Power.sigma))
  obtain ⟨k, hk⟩ : ∃ k, f.exponent = k + 1 :=
    ⟨f.exponent - 1, (Nat.sub_add_cancel hF.positiveExponent).symm⟩
  have hf_pow : f.value = f.prime * f.prime ^ k := by rw [hF.value_eq, hk, pow_succ']
  have hd : f.prime ∣ a.value := by
    rw [hv, hf_pow]
    exact (dvd_mul_right f.prime _).trans (dvd_mul_right _ _)
  have hf_sigma : f.sigma - f.value = geometric f.prime k := by
    rw [hF.sigma_eq, hk, geometric, hF.value_eq, hk]
    omega
  have hN : (a.powers.map Power.prime).Nodup := h.ordered.imp (fun hlt ↦ ne_of_gt hlt)
  have hnew := (hperm.map Power.prime).nodup_iff.mp hN
  have hnmem : f.prime ∉ z.primeFactors := by
    rw [hr.2.1, List.mem_toFinset]
    exact (List.nodup_cons.mp hnew).1
  have hc : (f.prime ^ k).Coprime z := by
    apply Nat.Coprime.pow_left
    apply hF.prime.coprime_iff_not_dvd.mpr
    intro hdiv
    exact hnmem (Nat.mem_primeFactors.mpr ⟨hF.prime, hdiv, hr.1.ne'⟩)
  refine ⟨hF.prime, hd, ?_⟩
  have hquot : a.value / f.prime = f.prime ^ k * z := by
    rw [hv, hf_pow, mul_assoc, Nat.mul_div_cancel_left _ hF.prime.pos]
  rw [hquot, isMultiplicative_sigma.map_mul_of_coprime hc, hr.2.2,
    ← Codex470Repeated.geometric_eq_sigma hF.prime]
  rw [hs, Nat.mul_div_cancel_left _ hF.sigma_pos, hf_sigma, mul_comm]

end OMA.Codex470Repeated

namespace OMA.Codex470Repeated
open Finset ArithmeticFunction

set_option maxHeartbeats 1000000 in
/-- The hypotheses of the repeated-final-prime leaf give a `RepeatedTarget`.
`hprim` is the per-prime quotient formula (Terra's `valid_primitive_data`). -/
theorem repeatedTarget_of_leaf
    (hprim : ∀ {a : Core}, a.Valid → ∀ f ∈ a.powers, f.prime.Prime ∧ f.prime ∣ a.value ∧
      sigma 1 (a.value / f.prime) = a.sigma / f.sigma * (f.sigma - f.value))
    (b q j : ℕ) (bp : 1 < b) (hq : q.Prime) (q3 : 3 ≤ q) (cop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (size : b*q^(j+2) < 10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d ∈ (b*q^(j+2)).properDivisors, d.Deficient) (three : 3 ∣ b*q^(j+2))
    (count : 5 < (b*q^(j+2)).primeFactors.card)
    (dPos : 0 < (b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ)))
    (rPos : 0 < (2 * (∑ d ∈ b.properDivisors, (d : ℤ))) % ((b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ))))
    (quot : (q : ℤ) = (2 * (∑ d ∈ b.properDivisors, (d : ℤ))) / ((b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ))) + 2)
    (low : (2 * (∑ d ∈ b.properDivisors, (d : ℤ))) % ((b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ))) * (q:ℤ)^(j+1)
      < 2 * (∑ d ∈ b.properDivisors, (d : ℤ)) + ((b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ))))
    (high : 2 * (∑ d ∈ b.properDivisors, (d : ℤ)) + ((b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ)))
      < (2 * (∑ d ∈ b.properDivisors, (d : ℤ))) % ((b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ))) * (q:ℤ)^(j+2))
    (missing : ¬ ∃ s ⊆ b.divisors,
      (∑ d ∈ s, (d : ℤ)) = (sigma 1 (b*q^(j+2)) : ℤ) - 2*((b*q^(j+2) : ℕ) : ℤ))
    (divides : ((Nat.gcd (sigma 1 b) (2*b) : ℕ) : ℤ) ∣ (sigma 1 (b*q^(j+2)) : ℤ) - 2*((b*q^(j+2) : ℕ) : ℤ))
    (positive : 0 < (sigma 1 (b*q^(j+2)) : ℤ) - 2*((b*q^(j+2) : ℕ) : ℤ))
    (noInterval : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g →
      (2*g+1)*(2*L+8*g+8) ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - L →
        ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y) →
      (∀ k : ℤ, 0 ≤ k → k < (∑ d ∈ b.properDivisors, (d : ℤ)) →
        ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k-g < i ∧ i ≤ k) →
      (sigma 1 (b*q^(j+2)) : ℤ) - 2*((b*q^(j+2) : ℕ) : ℤ) < L ∧
        ((Nat.gcd (sigma 1 b) (2*b) : ℕ) : ℤ) < L) :
    ∃ e : ℕ, (e : ℤ) = (sigma 1 (b*q^(j+2)) : ℤ) - 2*((b*q^(j+2) : ℕ) : ℤ) ∧
      RepeatedTarget (Core.ofNumber b) q (j+2) e := by
  set E : ℤ := (sigma 1 (b*q^(j+2)) : ℤ) - 2*((b*q^(j+2) : ℕ) : ℤ) with hE
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = E := ⟨E.toNat, Int.toNat_of_nonneg positive.le⟩
  have b0 : b ≠ 0 := by omega
  have bpos : 0 < b := by omega
  have oddb : Odd b := Nat.Odd.of_mul_left odd
  have valid : (Core.ofNumber b).Valid := Core.valid_ofNumber bp oddb
  -- natural-number forms of P, D, r, q
  have hPS : (∑ d ∈ b.properDivisors, (d : ℤ)) = (sigma 1 b : ℤ) - b := C2Lift.ps_eq b
  have hbS : b ≤ sigma 1 b := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have hS2 : sigma 1 b < 2 * b := by
    have := dPos; rw [hPS] at this; omega
  obtain ⟨Pn, hPn⟩ : ∃ Pn, sigma 1 b = b + Pn := ⟨sigma 1 b - b, by omega⟩
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2 * b = sigma 1 b + Dn := ⟨2 * b - sigma 1 b, by omega⟩
  have hDpos : 0 < Dn := by omega
  have cP : 2 * (∑ d ∈ b.properDivisors, (d : ℤ)) = ((2 * Pn : ℕ) : ℤ) := by
    rw [hPS, hPn]; push_cast; ring
  have cD : (b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ)) = ((Dn : ℕ) : ℤ) := by
    rw [hPS]; have : (2 * b : ℤ) = sigma 1 b + Dn := by exact_mod_cast hDn
    linarith
  rw [cP, cD] at rPos quot low high
  have rPos' : 0 < 2 * Pn % Dn := by exact_mod_cast rPos
  have quot' : q = 2 * Pn / Dn + 2 := by exact_mod_cast quot
  have low' : 2 * Pn % Dn * q^(j+1) < sigma 1 b := by
    have : 2 * Pn % Dn * q^(j+1) < 2 * Pn + Dn := by exact_mod_cast low
    omega
  have high' : sigma 1 b < 2 * Pn % Dn * q^(j+2) := by
    have : 2 * Pn + Dn < 2 * Pn % Dn * q^(j+2) := by exact_mod_cast high
    omega
  have eqP : (Core.ofNumber b).properSum = Pn := by
    show sigma 1 b - b = Pn; omega
  have eqD : (Core.ofNumber b).deficit = Dn := by
    show 2 * b - sigma 1 b = Dn; omega
  have eqR : repeatedRemainder (Core.ofNumber b) = 2 * Pn % Dn := by
    unfold repeatedRemainder; rw [eqP, eqD]
  have eqQ : repeatedPrime (Core.ofNumber b) = q := by
    unfold repeatedPrime; rw [eqP, eqD]; exact quot'.symm
  -- 3 ∣ b
  have three_b : 3 ∣ b := by
    rcases (Nat.prime_three.dvd_mul).mp three with h | h
    · exact h
    · have q_eq : q = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow h)).symm
      obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
      have plt := largest p (Nat.mem_primeFactors.mpr ⟨pp, pd, b0⟩)
      have p2 : p = 2 := by have := pp.two_le; omega
      subst p2
      obtain ⟨c, hc⟩ := pd
      have := Nat.odd_iff.mp oddb
      omega
  -- sigma of n
  have copk : b.Coprime (q^(j+2)) := cop.pow_right _
  have hsig : sigma 1 (b*q^(j+2)) = sigma 1 b * geometric q (j+2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime copk, geometric_eq_sigma hq]
  have hexc : sigma 1 b * geometric q (j+2) = 2 * (b * q^(j+2)) + e := by
    have : (sigma 1 (b*q^(j+2)) : ℤ) = 2 * ((b*q^(j+2) : ℕ) : ℤ) + e := by rw [he, hE]; ring
    rw [← hsig]; exact_mod_cast this
  have epos : 0 < e := by
    have : (0 : ℤ) < e := by rw [he]; exact positive
    exact_mod_cast this
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  have hgeo : geometric (q'+2) (j+2) * (q'+1) + 1 = (q'+2) * (q'+2)^(j+2) := by
    have := geometric_mul_pred (p := q'+2) (by omega) (j+2)
    rw [pow_succ, mul_comm ((q'+2)^(j+2))] at this
    exact this
  have hdm : Dn * q' + 2 * Pn % Dn = 2 * Pn := by
    have h1 := Nat.div_add_mod (2 * Pn) Dn
    have h2 : 2 * Pn / Dn = q' := by omega
    rw [h2] at h1; exact h1
  have key : 2 * Pn % Dn * (q'+2)^(j+2) = sigma 1 b + (q'+1) * e := by
    zify at hgeo hdm hexc hPn hDn ⊢
    linear_combination ((q'+2 : ℤ))^(j+2) * hdm - 2 * ((q'+2 : ℤ))^(j+2) * hPn
      + (q' : ℤ) * ((q'+2 : ℤ))^(j+2) * hDn + ((q' : ℤ) + 1) * hexc - (sigma 1 b : ℤ) * hgeo
  have kfuel : j + 2 < 1 + 46 := by
    by_contra hcon
    have h1 : 3^47 ≤ 3^(j+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3^(j+2) ≤ (q'+2)^(j+2) := Nat.pow_le_pow_left q3 _
    have h3 : (q'+2)^(j+2) ≤ b * (q'+2)^(j+2) := Nat.le_mul_of_pos_left _ bpos
    have h4 : (3:ℕ)^47 > 10^21 := by norm_num
    omega
  have hbud : (q'+2)^(j+2) ≤ (10^21 - 1) / b := by
    rw [Nat.le_div_iff_mul_le bpos]
    have : (q'+2)^(j+2) * b = b * (q'+2)^(j+2) := mul_comm _ _
    omega
  have hcard : b.primeFactors.card + 1 = (b*(q'+2)^(j+2)).primeFactors.card := by
    rw [Nat.Coprime.primeFactors_mul copk, Finset.card_union_of_disjoint copk.disjoint_primeFactors,
      Nat.primeFactors_prime_pow (by omega) hq, Finset.card_singleton]
  have hlen : (Core.ofNumber b).powers.length = b.primeFactors.card := by
    simp [Core.ofNumber]
  have hsg : (Core.ofNumber b).sigma = sigma 1 b := rfl
  have hvl : (Core.ofNumber b).value = b := rfl
  refine ⟨e, he, ⟨valid, by rw [hvl]; exact three_b, by rw [hvl]; exact odd, by rw [hvl]; exact size,
    by rw [hvl]; exact abundant, by rw [hvl]; exact primitive, ?_, ?_, ?_⟩⟩
  · rw [hvl]
    have : (sigma 1 (b*(q'+2)^(j+2)) : ℤ) = 2 * ((b*(q'+2)^(j+2) : ℕ) : ℤ) + e := by rw [he, hE]; ring
    rw [this]; push_cast; ring
  · refine ⟨by rw [hlen]; omega, by rw [eqR]; exact rPos', eqQ, ?_, hq, ?_, ?_, by omega, ?_, ?_,
      epos, ?_, ?_⟩
    · have := valid.largest_mem
      rw [hvl] at this
      exact largest _ this
    · have h1 : (q'+2) * (q'+2) ≤ (q'+2)^(j+2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [hvl]; exact h1.trans hbud
    · rw [eqR, Power.first_eq, hsg, hvl]
      exact firstPowerAbove_eq (by omega) (by omega) kfuel hbud low' high'
    · unfold primitiveAtCore
      rw [List.all_eq_true]
      intro t ht
      obtain ⟨tp, tdvd, hred⟩ := hprim valid t ht
      rw [hvl] at tdvd hred
      rw [hsg] at hred
      have tdvd' : t.prime ∣ b := tdvd
      have hred' : sigma 1 (b / t.prime) = sigma 1 b / t.sigma * (t.sigma - t.value) := hred
      have ddvd : b / t.prime ∣ b := Nat.div_dvd_of_dvd tdvd'
      have dlt : b / t.prime < b := Nat.div_lt_self bpos tp.one_lt
      have dmem : b / t.prime * (q'+2)^(j+2) ∈ (b * (q'+2)^(j+2)).properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right ddvd _,
          Nat.mul_lt_mul_of_pos_right dlt (by positivity)⟩
      have hdef := primitive _ dmem
      unfold Nat.Deficient at hdef
      have hs : sigma 1 (b / t.prime * (q'+2)^(j+2)) =
          sigma 1 (b / t.prime) * geometric (q'+2) (j+2) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.coprime_dvd_left ddvd copk),
          geometric_eq_sigma hq]
      have hsum : sigma 1 (b / t.prime * (q'+2)^(j+2)) =
          ∑ d ∈ (b / t.prime * (q'+2)^(j+2)).properDivisors, d + b / t.prime * (q'+2)^(j+2) := by
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      simp only [decide_eq_true_eq, hsg, hvl, Power.ofExponent]
      rw [← hred', ← hs, hsum, mul_assoc]
      omega
    · rw [eqR, hsg, key, Nat.add_sub_cancel_left, show q' + 2 - 1 = q' + 1 by omega,
        Nat.mul_div_cancel_left _ (by omega)]
    · rw [hsg, hvl]; exact Int.natCast_dvd_natCast.mp (by rw [he]; exact divides)
    · rw [hvl]; rintro ⟨s, hs, hsum⟩
      refine missing ⟨s, hs, ?_⟩
      rw [← he, ← hsum]; push_cast; rfl
  · intro c cert
    rw [hvl] at cert
    rw [hsg, hvl]
    have := noInterval c.margin c.gap cert.hL cert.hg cert.size cert.central cert.gap
    rw [← he] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

end OMA.Codex470Repeated

namespace OMA.Codex470Repeated

open ArithmeticFunction Finset

theorem repeatedLeaf_of_targets
    (close : ∀ {b : Core} {q k e : ℕ}, RepeatedTarget b q k e →
      ∃ s ⊆ (b.value * q ^ k).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro b q j bp hq q3 cop largest
  dsimp only
  intro size odd abundant primitive three count dPos rPos quot low high missing divides positive noInterval
  obtain ⟨e, he, target⟩ := repeatedTarget_of_leaf valid_primitive_data_repeated b q j bp
    hq q3 cop largest size odd abundant primitive three count dPos rPos quot low high missing divides
    positive noInterval
  obtain ⟨s, hs, hsum⟩ := close target
  refine ⟨s, ?_, ?_⟩
  · intro d hd
    have hm := Finset.mem_filter.mp (hs hd)
    refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
    rw [← he]
    exact_mod_cast hm.2
  · rw [← he, ← Nat.cast_sum, hsum]

theorem repeatedLeaf_of_sound_check {seeds : SeedData} (sound : seeds.Sound)
    (hcheck : checkRepeated (10 ^ 21) seeds = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1.H2 :=
  repeatedLeaf_of_targets (fun target ↦ checkRepeated_target target sound hcheck)

theorem repeatedLeaf_of_check {hints : SeedData} {length : Core → ℕ}
    (hcheck : checkRepeated (10 ^ 21) (verifiedSeedsWith hints length) = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1.H2 :=
  repeatedLeaf_of_sound_check (fun _ _ valid checked ↦ verifiedSeedsWith_sound valid checked) hcheck

theorem repeatedLeaf_from_shards {keys : ℕ → ℕ → Bool} {seeds : SeedData}
    (sound : seeds.Sound) (front : frontCover keys 46 1 = true)
    (shards : ∀ e p, keys e p = true → visit (10 ^ 21) seeds 46 ((threeCore e).extend p) none = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1.H2 :=
  repeatedLeaf_of_targets (fun target ↦ repeatedTarget_from_shards target sound front shards)

def WithExponentAtLeast (minimum : ℕ) : Prop :=
  ∀ b q j : ℕ, minimum ≤ b.factorization 3 → 1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

theorem repeatedLeaf_from_v3 {keys : ℕ → ℕ → Bool} {seeds : SeedData} {minimum : ℕ}
    (positive : 0 < minimum) (sound : seeds.Sound) (front : frontCover keys 46 minimum = true)
    (shards : ∀ e p, keys e p = true → visit (10 ^ 21) seeds 46 ((threeCore e).extend p) none = true) :
    WithExponentAtLeast minimum := by
  intro b q j big bp hq q3 cop largest
  dsimp only
  intro size odd abundant primitive three count dPos rPos quot low high missing divides epos noInterval
  obtain ⟨e, he, target⟩ := repeatedTarget_of_leaf valid_primitive_data_repeated b q j bp
    hq q3 cop largest size odd abundant primitive three count dPos rPos quot low high missing divides
    epos noInterval
  have hplace := place_threeCore target.valid target.three big
  obtain ⟨s, hs, hsum⟩ := frontCover_follows target sound shards positive hplace
    (by have := target.weight_lt; omega) front
  refine ⟨s, ?_, ?_⟩
  · intro d hd
    have hm := Finset.mem_filter.mp (hs hd)
    refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
    rw [← he]
    exact_mod_cast hm.2
  · rw [← he, ← Nat.cast_sum, hsum]

end OMA.Codex470Repeated
namespace OMA.Codex470Repeated

def replayBlocks : ℕ → ℕ → Option PackedSeeds
  | 20, 5 => some ⟨33, 18, 7, 2, 4, 0x445e751b68628c831174c4b5e1837c8d5105f4588b87a131170e4c664617c3c46c1acb68602663117030d5e18044ac45c05339938078354400d2622e0138cc8c021188d802d2d0c00485e180054c45c007d88b800f3550000a6a900012cc9c001faa20003b11700066646000bc46c001368600022f0c0003622e0005c45c0005⟩
  | 20, 7 => some ⟨23, 18, 8, 2, 4, 0x9c6e751b8c6146417c4c6f91be2041a79c6c39319cb81acb8c601331be2009617c4c08959c6c05339c4c02119cb80169be2001578c6001217c4c00a99c6c0079be2000319c4c00179cb800138c6000117c4c000d9c6c000bbe200007⟩
  | 20, 11 => some ⟨20, 16, 7, 3, 4, 0xab374c6eacd8899ab15be46ac55e67ab35618eac54fe1ab150e5eacd0c6bab142256acd0809ab141d0eac50625ab3404862a400d1ab3402eeac500a9ab14023e2a40013ab340046ac5000d⟩
  | 20, 13 => some ⟨3, 9, 6, 3, 4, 0x26df219b7b766de11⟩
  | 21, 5 => some ⟨30, 18, 7, 2, 4, 0x222f3a8dbc306f9188b87a131170e4c664617c3c46c1acb68602663117030d5e18044ac45c05339938078354400d2622e0138cc8c021188d802d2d0c00485e180054c45c007d88b800f3550000a6a900012cc9c001faa20003b11700066646000bc46c001368600022f0c0003622e0005c45c0005⟩
  | 21, 7 => some ⟨20, 18, 8, 2, 4, 0x9c6e751b7c4c6f919c6c39319cb81acb8c601331be2009617c4c08959c6c05339cb80169be2001578c6001217c4c00a99c6c0079be2000319c4c00179cb800138c6000117c4c000d9c6c000bbe200007⟩
  | 21, 11 => some ⟨17, 15, 7, 3, 4, 0x1562ef91ab16f33d59b618eac59fc3562c397ab34635d58a2256acd10135628743ab14312d59a04862a401a356680bbab14054d58a023eacd0023562800d⟩
  | 21, 13 => some ⟨3, 9, 6, 3, 4, 0x26df219b7b766de11⟩
  | 22, 5 => some ⟨26, 15, 7, 2, 4, 0x7866f9188bbd0988bb93188d9acb686133188b8c35786089588b853399383c1aa2034988b8271991821188d8169686012178600a988b807d88b8079993801faa2001d88b8019991801788d80136860011786000d88b800b88b8005⟩
  | 22, 7 => some ⟨18, 14, 8, 2, 4, 0x9c6f9319cb9acb8c61331be209617c4c8959c6c5339cb8169be201578c601217c4c0a99c6c079be200319c4c0179cb80138c600117c4c00d9c6c00bbe20007⟩
  | 22, 11 => some ⟨10, 12, 7, 3, 4, 0xab371aeac5895ab36026ac5743ab15896acd0bbab142a6ac508fab34046ac500d⟩
  | 22, 13 => some ⟨1, 5, 6, 3, 4, 0x26df1⟩
  | 23, 5 => some ⟨22, 14, 7, 2, 4, 0x222fc98b43133188b986af0c225622e299d51034988b84e332308462360b4b430121786015311701f622e03ccc9c01faa2003b117006664600bc46c0136860022f0c003622e005c45c005⟩
  | 23, 7 => some ⟨15, 14, 8, 2, 4, 0x9c6f9317c4c8959c6c5339cb8169be201578c601217c4c0a99c6c079be200319c4c0179cb80138c600117c4c00d9c6c00bbe20007⟩
  | 23, 11 => some ⟨9, 12, 7, 3, 4, 0x2ac5895ab36026ac5743ab15896acd0bbab142a6ac508fab34046ac500d⟩
  | 23, 13 => some ⟨1, 5, 6, 3, 4, 0x26df1⟩
  | 24, 5 => some ⟨18, 12, 7, 2, 4, 0x1e1912b11753388b938cc8c8462362d2d0c121786054c45c1f622e0f332701faa200ec45c06664602f11b013686008bc3003622e017117005⟩
  | 24, 7 => some ⟨13, 12, 8, 2, 4, 0x1f138959c6d4ce72e169be2055e3181217c4c2a671b079be200c672e0138c60045f1300d9c6c02ef88007⟩
  | 24, 11 => some ⟨7, 11, 7, 3, 4, 0x558bd0eac5c4b5668bbab1454d58a23eacd02356280d⟩
  | 24, 13 => some ⟨1, 5, 6, 3, 4, 0x26df1⟩
  | 25, 5 => some ⟨16, 11, 7, 2, 4, 0x88bd3388ba7188d9696861217860a988b87d88b87999381faa201d88b81999181788d81368601178600d88b80b88b805⟩
  | 25, 7 => some ⟨10, 11, 8, 2, 4, 0x271ba6718c1217c4c54ce361e6f880633970138c6008be2603671b0177c4007⟩
  | 25, 11 => some ⟨4, 8, 7, 3, 4, 0xab36eeac5a9ab163eac50d⟩
  | 26, 5 => some ⟨11, 8, 7, 2, 4, 0x3c32a622efb11779aa20ec45c666462f11b1368608bc303622e1711705⟩
  | 26, 7 => some ⟨8, 8, 8, 2, 4, 0x7c4ea671b79be20c672e138c6045f130d9c6c2ef8807⟩
  | 26, 11 => some ⟨3, 8, 7, 3, 4, 0x2ac5a9ab163eac50d⟩
  | 27, 5 => some ⟨7, 7, 5, 2, 4, 0x22bf98ae662d9369845e60d8ae2e2b85⟩
  | 27, 7 => some ⟨6, 7, 8, 2, 4, 0x271bf3397138c608be263671b177c407⟩
  | 27, 11 => some ⟨1, 4, 7, 3, 4, 0x2ac5d⟩
  | 28, 5 => some ⟨5, 5, 5, 2, 4, 0x8af96991798d8aeb8ae5⟩
  | 28, 7 => some ⟨3, 4, 8, 2, 4, 0x1f13d9c6eef887⟩
  | 28, 11 => some ⟨1, 4, 7, 3, 4, 0x2ac5d⟩
  | 29, 5 => some ⟨3, 4, 5, 2, 4, 0xf3362bdc575⟩
  | 29, 7 => some ⟨1, 4, 5, 2, 4, 0x4fbb⟩
  | 30, 5 => some ⟨1, 4, 5, 2, 4, 0x457b⟩
  | _, _ => none

end OMA.Codex470Repeated
namespace OMA.Codex470Repeated

private def replaySeeds := checkedPackedHints replayBlocks

private abbrev rootResult (e p : ℕ) : Prop :=
  visit (10 ^ 21) replaySeeds 46 ((threeCore e).extend p) none = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_20_5 : PLift (rootResult 20 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_20_7 : PLift (rootResult 20 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_20_11 : PLift (rootResult 20 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_20_13 : PLift (rootResult 20 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_21_5 : PLift (rootResult 21 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_21_7 : PLift (rootResult 21 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_21_11 : PLift (rootResult 21 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_21_13 : PLift (rootResult 21 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_22_5 : PLift (rootResult 22 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_22_7 : PLift (rootResult 22 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_22_11 : PLift (rootResult 22 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_22_13 : PLift (rootResult 22 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_23_5 : PLift (rootResult 23 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_23_7 : PLift (rootResult 23 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_23_11 : PLift (rootResult 23 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_23_13 : PLift (rootResult 23 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_24_5 : PLift (rootResult 24 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_24_7 : PLift (rootResult 24 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_24_11 : PLift (rootResult 24 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_24_13 : PLift (rootResult 24 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_25_5 : PLift (rootResult 25 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_25_7 : PLift (rootResult 25 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_25_11 : PLift (rootResult 25 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_26_5 : PLift (rootResult 26 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_26_7 : PLift (rootResult 26 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_26_11 : PLift (rootResult 26 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_27_5 : PLift (rootResult 27 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_27_7 : PLift (rootResult 27 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_27_11 : PLift (rootResult 27 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_28_5 : PLift (rootResult 28 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_28_7 : PLift (rootResult 28 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_28_11 : PLift (rootResult 28 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_29_5 : PLift (rootResult 29 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_29_7 : PLift (rootResult 29 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_30_5 : PLift (rootResult 30 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def root_31_5 : PLift (rootResult 31 5) := ⟨by decide +kernel⟩

private def verifiedRoots : List { key : ℕ × ℕ // rootResult key.1 key.2 } := [
  ⟨(20, 5), root_20_5.down⟩,
  ⟨(20, 7), root_20_7.down⟩,
  ⟨(20, 11), root_20_11.down⟩,
  ⟨(20, 13), root_20_13.down⟩,
  ⟨(21, 5), root_21_5.down⟩,
  ⟨(21, 7), root_21_7.down⟩,
  ⟨(21, 11), root_21_11.down⟩,
  ⟨(21, 13), root_21_13.down⟩,
  ⟨(22, 5), root_22_5.down⟩,
  ⟨(22, 7), root_22_7.down⟩,
  ⟨(22, 11), root_22_11.down⟩,
  ⟨(22, 13), root_22_13.down⟩,
  ⟨(23, 5), root_23_5.down⟩,
  ⟨(23, 7), root_23_7.down⟩,
  ⟨(23, 11), root_23_11.down⟩,
  ⟨(23, 13), root_23_13.down⟩,
  ⟨(24, 5), root_24_5.down⟩,
  ⟨(24, 7), root_24_7.down⟩,
  ⟨(24, 11), root_24_11.down⟩,
  ⟨(24, 13), root_24_13.down⟩,
  ⟨(25, 5), root_25_5.down⟩,
  ⟨(25, 7), root_25_7.down⟩,
  ⟨(25, 11), root_25_11.down⟩,
  ⟨(26, 5), root_26_5.down⟩,
  ⟨(26, 7), root_26_7.down⟩,
  ⟨(26, 11), root_26_11.down⟩,
  ⟨(27, 5), root_27_5.down⟩,
  ⟨(27, 7), root_27_7.down⟩,
  ⟨(27, 11), root_27_11.down⟩,
  ⟨(28, 5), root_28_5.down⟩,
  ⟨(28, 7), root_28_7.down⟩,
  ⟨(28, 11), root_28_11.down⟩,
  ⟨(29, 5), root_29_5.down⟩,
  ⟨(29, 7), root_29_7.down⟩,
  ⟨(30, 5), root_30_5.down⟩,
  ⟨(31, 5), root_31_5.down⟩
]

private def replayCovers (e p : ℕ) : Bool :=
  verifiedRoots.any (fun entry ↦ entry.val == (e, p))

private theorem replayShard (e p : ℕ) (h : replayCovers e p = true) : rootResult e p := by
  obtain ⟨entry, _, hentry⟩ := List.any_eq_true.mp h
  have he : entry.val = (e, p) := beq_iff_eq.mp hentry
  simpa only [he] using entry.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def frontResult : PLift (frontCover replayCovers 46 20 = true) := ⟨by decide +kernel⟩

theorem highExponent : WithExponentAtLeast 20 :=
  repeatedLeaf_from_v3 (by decide) (checkedPackedHints_sound replayBlocks) frontResult.down replayShard

end OMA.Codex470Repeated

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.Codex470Repeated.highExponent

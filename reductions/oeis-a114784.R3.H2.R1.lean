import OMAReductions.R_oeis_a114784_R3

-- Reduction oeis-a114784.R3.H2.R1 of step oeis-a114784.R3.H2
-- Credit: @MonMothma1ABY

/-!
# A sieve and two factor counts for A114784

For a prime suffix p let F(i) be its extension by i twos and R the lengths
i in [1,N] with least factor of F(i) greater than its fourth root.
Keep the parity of the number of different primes in the running product
starting at F(0). Let O count its changes at members of R.

Write L for the digit length, A = 2 · 10^L and B = A - 9p. Then
9 F(i) = A 10^i - B. For a divisor q with 10^d = 1 modulo q, d ≤ H J,
place the residues of 0,i,...,Hi into H intervals of width J. A collision
makes q divide a nonzero difference A^a 10^b - B^a 10^c with 1 ≤ a ≤ H
and b,c < J. Take H = floor(i/(8(L+1))) and J = floor(i/8).
If q exceeds the fourth root of F(i) then its period exceeds H J.
Thus for i in R with i ≥ 72(L+1), every prime factor is new.

At such a length a change requires an odd number of different prime factors.
A composite then contributes a new prime up to the cube root or the exact
square root. Charge it to that prime once. If D counts the indicated
first divisors and P counts prime values at positive lengths, the proof gives
O ≤ P + D + 72(L+1) uniformly in N.

The three open inputs concern growth of the sifted set, parity changes
and the number of distinct first divisors. The latter two estimates allow
a bounded sifted set. For instance F(1) at p = 233 is 7 · 11 · 29 and
changes the parity, while F(1) at p = 17 is 7 · 31 and avoids the band.
Combining the estimates leaves 2/5 - 3/8 = 1/40 of the sifted count
up to a bounded error depending on p.
-/

namespace OMA.R_oeis_a114784_R3_H2_R1

open Finset
open OMA.S_oeis_a114784
open scoped Classical

/-- Infinitely many fourth-root rough values. This allows products of two
or three primes with multiplicity and has no sign requirement. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let R := fun N : ℕ => {i ∈ Icc 1 N | prefixed i p < (prefixed i p).minFac^4}
    ∀ A : ℕ, ∃ N, A ≤ #(R N)

/-- Along a subsequence, the running parity changes at least two fifths of the time
up to an additive constant depending on the suffix. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let R := fun N : ℕ => {i ∈ Icc 1 N | prefixed i p < (prefixed i p).minFac^4}
    let W := fun i : ℕ => (∏ j ∈ range i, prefixed j p).primeFactors.card % 2
    ∃ u : ℕ, ∀ M : ℕ, ∃ N ≥ M, 2 * #(R N) ≤ 5 * #{i ∈ R N | W (i+1) ≠ W i} + u

/-- Count distinct prime divisors at first occurrence, from the fourth root to the cube root,
also including the square boundary. Only long periods need to be counted.
There is no parity test or lower bound on the number of observations here. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let R := fun N : ℕ => {i ∈ Icc 1 N | prefixed i p < (prefixed i p).minFac^4}
    let w := (Nat.digits 10 p).length + 1
    let D := fun N : ℕ => (R N).biUnion fun i =>
      (prefixed i p).primeFactors.filter fun q =>
        (q^3 ≤ prefixed i p ∨ q^2 = prefixed i p) ∧
        (∀ j < i, ¬ q ∣ prefixed j p) ∧
        (∀ d, 0 < d → d ≤ (i/(8*w)) * (i/8) → ¬ (10:ℤ)^d ≡ 1 [ZMOD (q:ℤ)])
    ∃ v : ℕ, ∀ N, 8 * #(D N) ≤ 3 * #(R N) + v

theorem pref_id (k p : ℕ) :
    9 * prefixed k p + 2 * 10 ^ (Nat.digits 10 p).length =
    2 * 10 ^ (Nat.digits 10 p).length * 10 ^ k + 9 * p := by
  have h : 10 ^ k % 9 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hd := Nat.mod_add_div (10^k) 9
  rw [h] at hd
  have hd' : 9 * ((10 ^ k - 1) / 9) + 1 = 10 ^ k := by omega
  unfold prefixed
  linear_combination 2 * 10 ^ (Nat.digits 10 p).length * hd'

theorem eqn (k p : ℕ) :
    ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) * 10 ^ k -
        (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) = 9 * prefixed k p := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (pref_id k p)
  push_cast at h ⊢
  linarith

theorem relation {p k q a b c T : ℕ}
    (hper : (10 : ℤ) ^ T ≡ 1 [ZMOD (q : ℤ)])
    (hidx : k * a + c ≡ b [MOD T]) (hd : q ∣ prefixed k p) :
    (q : ℤ) ∣ ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)^a * 10^b -
        (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ))^a * 10^c := by
  have he : (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) ≡
      ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) * 10^k [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd, eqn]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have step (m : ℕ) : (10 : ℤ)^m ≡ 10^(m % T) [ZMOD (q : ℤ)] := by
    have hh := (hper.pow (m / T)).mul_left ((10 : ℤ)^(m%T))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hh
    exact hh
  have hpow := step (k*a+c)
  rw [show (k*a+c) % T = b % T from hidx] at hpow
  rw [← Int.modEq_iff_dvd]
  refine ((he.pow a).mul_right ((10 : ℤ)^c)).trans ?_
  rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
  exact (hpow.trans (step b).symm).mul_left _

/-- A short relation between an index and a period. -/
theorem approx {k H J d : ℕ} (hd : 0 < d) (hD : d ≤ H*J) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ H ∧ b < J ∧ c < J ∧ (b = 0 ∨ c = 0) ∧
      k*a + c ≡ b [MOD d] := by
  have hj : 0 < J := Nat.pos_of_mul_pos_left (hd.trans_le hD)
  let u (a : ℕ) := k*a % d
  have h : Set.MapsTo (fun a => u a / J) ↑(range (H+1)) ↑(range H) := by
    intro a _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hj).mpr ((Nat.mod_lt _ hd).trans_le hD))
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) h
  rw [mem_range] at hx hy
  change u x / J = u y / J at he
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm he.symm (by omega)
  have hl := Nat.mul_div_le (u x) J
  have hr := Nat.mul_div_le (u y) J
  have hu := Nat.lt_mul_div_succ (u x) hj
  have hv := Nat.lt_mul_div_succ (u y) hj
  rw [he, mul_add, mul_one] at hu
  rw [he] at hl
  rw [mul_add, mul_one] at hv
  refine ⟨y-x,u y-u x,u x-u y,by omega,by omega,by omega,by omega,by omega,?_⟩
  apply Nat.ModEq.add_left_cancel (show k*x ≡ u x [MOD d] from (Nat.mod_modEq _ _).symm)
  rw [← add_assoc, ← mul_add, Nat.add_sub_of_le hlt.le, show u x + (u y - u x) =
      u y + (u x - u y) by omega]
  exact (Nat.mod_modEq _ _).symm.add_right _

theorem fcop {p : ℕ} (hp : p.Coprime 10) (k : ℕ) : (prefixed k p).Coprime 10 := by
  have hl : 0 < (Nat.digits 10 p).length := by
    by_contra! h
    have h0 : (Nat.digits 10 p).length = 0 := by omega
    have hv := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)
    rw [h0, pow_zero] at hv
    rw [show p = 0 by omega] at hp
    contradiction
  have h : 10 ∣ 2 * ((10^k-1)/9) * 10^(Nat.digits 10 p).length :=
    dvd_mul_of_dvd_right (dvd_pow dvd_rfl hl.ne') _
  obtain ⟨r,hr⟩ := h
  unfold prefixed
  rw [hr, add_comm, Nat.coprime_add_mul_left_left]
  exact hp

theorem Bgood {p : ℕ} (hp : p.Coprime 10) :
    (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)).natAbs.Coprime 10 ∧
        (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)).natAbs ≠ 1 := by
  constructor
  · have hap : 10 ∣ (2 * 10 ^ (Nat.digits 10 p).length : ℕ) := by
      have hl : 0 < (Nat.digits 10 p).length := by
        by_contra! h
        have h0 : (Nat.digits 10 p).length = 0 := by omega
        have hv := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)
        rw [h0, pow_zero] at hv
        rw [show p = 0 by omega] at hp
        contradiction
      exact dvd_mul_of_dvd_right (dvd_pow dvd_rfl hl.ne') _
    apply Nat.coprime_of_dvd
    intro r hpr hr hr'
    have h1 : (r : ℤ) ∣ (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) := Int.natCast_dvd.mpr hr
    have h2 : (r : ℤ) ∣ (2 * 10 ^ (Nat.digits 10 p).length : ℕ) := by exact_mod_cast (hr'.trans hap)
    have h3 : (r : ℤ) ∣ 9*(p : ℤ) := by simpa using dvd_sub h2 h1
    have h4 := Nat.eq_one_of_dvd_coprimes ((show Nat.Coprime 9 10 by decide).mul_left hp)
      (show r ∣ 9*p by exact_mod_cast h3) hr'
    exact hpr.ne_one h4
  · have ht : 10^(Nat.digits 10 p).length % 9 = 1 := by
      generalize (Nat.digits 10 p).length = e
      induction e with
      | zero => decide
      | succ i hi => rw [pow_succ, Nat.mul_mod, hi]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    omega

theorem nzpart {p a : ℕ} (hp : p.Coprime 10) (ha : 0 < a) (b c : ℕ) :
    0 < (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)^a * 10^b -
        (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) ^ a * 10^c).natAbs := by
  by_contra! h
  have he : ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)^a * 10^b =
      (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) ^ a * 10^c := by omega
  have hd : (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) ∣
      ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)^a * 10^b := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow dvd_rfl ha.ne') _
  have h1 := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, show (10 : ℤ).natAbs = 10 by rfl] at h1
  obtain ⟨hcop, hne⟩ := Bgood hp
  have h2 : (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)).natAbs.Coprime
      ((2 * 10 ^ (Nat.digits 10 p).length : ℕ)) :=
    (hcop.of_dvd_right (show 2 ∣ 10 by decide)).mul_right (hcop.pow_right _)
  exact hne (((h2.pow_right a).mul_right (hcop.pow_right b)).eq_one_of_dvd h1)

theorem boundpart (p a b c H J : ℕ) (ha : a ≤ H) (hb : b < J) (hc : c < J) :
    (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)^a * 10^b -
        (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)) ^ a * 10^c).natAbs ≤
      10 ^ (((Nat.digits 10 p).length + 1) * H + J) := by
  have ht := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)
  have hA : (2 * 10 ^ (Nat.digits 10 p).length : ℕ) ≤ 10 ^ ((Nat.digits 10 p).length + 1) := by
    rw [pow_succ]
    omega
  have hB : (((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) - 9 * (p : ℤ)).natAbs ≤
      10 ^ ((Nat.digits 10 p).length + 1) := by
    rw [pow_succ]
    omega
  apply (Int.natAbs_sub_le _ _).trans
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (10 : ℤ).natAbs = 10 by rfl]
  have aux (z i : ℕ) (hz : z ≤ 10 ^ ((Nat.digits 10 p).length + 1)) (hi : i < J) :
      z^a * 10^i ≤ 10 ^ (((Nat.digits 10 p).length + 1)*H+J-1) := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hz a))
    rw [← pow_mul, ← pow_add]
    have hh := Nat.mul_le_mul_left (((Nat.digits 10 p).length + 1)) ha
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (add_le_add (aux _ _ hA hb) (aux _ _ hB hc)).trans
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ (show 2 ≤ 10 by decide)).trans
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ ((Nat.digits 10 p).length + 1)*H+J by omega)]

theorem fpos {p : ℕ} (hp : p.Coprime 10) (k : ℕ) : 0 < prefixed k p := by
  have : 0 < p := by by_contra! h; rw [show p = 0 by omega] at hp; contradiction
  unfold prefixed
  omega

theorem powerLow {p : ℕ} (hp : p.Coprime 10) (k : ℕ) : 10^k ≤ prefixed k p := by
  have h := pref_id k p
  have hd : 10 ≤ 10 ^ (Nat.digits 10 p).length := by
    have hl : 0 < (Nat.digits 10 p).length := by
      by_contra! h
      have hv := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)
      rw [show (Nat.digits 10 p).length = 0 by omega, pow_zero] at hv
      rw [show p = 0 by omega] at hp
      contradiction
    exact Nat.le_self_pow hl.ne' _
  have h1 : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
  have h2 : 0 < p := by by_contra! h; rw [show p = 0 by omega] at hp; contradiction
  have hh : (9:ℤ) ≤ 2 * 10 ^ (Nat.digits 10 p).length := by
    exact_mod_cast (show 9 ≤ 2 * 10 ^ (Nat.digits 10 p).length by omega)
  have hx : (1:ℤ) ≤ 10^k := by exact_mod_cast h1
  zify at h h2 ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx)]

theorem smallCap {p H J d k q : ℕ} (hp : p.Coprime 10) (hd : 0 < d) (hD : d ≤ H*J)
    (he : (10 : ℤ)^d ≡ 1 [ZMOD (q : ℤ)]) (hq : q ∣ prefixed k p) :
    q ≤ 10 ^ (((Nat.digits 10 p).length + 1) * H + J) := by
  obtain ⟨a,b,c,ha,ha',hb,hc,h0,hi⟩ := approx (k := k) hd hD
  have h := Int.natCast_dvd.mp (relation he hi hq)
  exact (Nat.le_of_dvd (nzpart hp ha b c) h).trans (boundpart _ _ _ _ _ _ ha' hb hc)

theorem smallGCD {p H J i j : ℕ} (hp : p.Coprime 10) (hij : i < j) (hle : j ≤ i + H * J) :
    Nat.gcd (prefixed i p) (prefixed j p) ≤ 10 ^ (((Nat.digits 10 p).length + 1) * H + J) := by
  let q := Nat.gcd (prefixed i p) (prefixed j p)
  have hi : q ∣ prefixed i p := Nat.gcd_dvd_left _ _
  have hj : q ∣ prefixed j p := Nat.gcd_dvd_right _ _
  have hq := (fcop hp i).of_dvd_left hi
  have ha : q.Coprime ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) * 10^i) :=
    ((hq.of_dvd_right (show 2 ∣ 10 by decide)).mul_right (hq.pow_right _)).mul_right
      (hq.pow_right _)
  have hs : (q : ℤ) ∣ ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ) * 10^i * (10^(j-i) - 1) := by
    rw [mul_sub, mul_one, mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le]
    have he : ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)*10^j -
        ((2 * 10 ^ (Nat.digits 10 p).length : ℕ) : ℤ)*10^i = 9*prefixed j p - 9*(prefixed i p : ℤ) := by
      linear_combination eqn j p - eqn i p
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hj) _)
      (dvd_mul_of_dvd_right (by exact_mod_cast hi) _)
  apply smallCap (d := j-i) hp (by omega) (by omega) _ hi
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, Int.natCast_dvd]
  rw [Int.natCast_dvd, Int.natAbs_mul] at hs
  apply ha.dvd_of_dvd_mul_left
  simpa [Int.natAbs_mul, Int.natAbs_pow] using hs

/-- One distinct prime factor forces a bounded power on the sifted set. -/
theorem oneBase {n h : ℕ} (hn : 1 < n) (hs : n < n.minFac^h)
    (hf : n.primeFactors.card ≤ 1) (hc : ¬ n.Prime) :
    ∃ a, 2 ≤ a ∧ a < h ∧ n = n.minFac^a := by
  have hp := Nat.minFac_prime hn.ne'
  have e : n = n.minFac ^ n.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd hd'
    exact card_le_one.mp hf d (Nat.mem_primeFactors.mpr ⟨hd,hd',by omega⟩)
      n.minFac (Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd n,by omega⟩)
  have hlt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (e.symm.trans_lt hs)
  refine ⟨_,?_,hlt,e⟩
  by_contra! h
  rcases show n.primeFactorsList.length = 0 ∨ n.primeFactorsList.length = 1 by omega with hh|hh
  · rw [hh, pow_zero] at e
    omega
  · rw [hh, pow_one] at e
    exact hc (e.symm ▸ hp)

theorem horizon {w i : ℕ} (hw : 0 < w) (hi : 72*w ≤ i) :
    i ≤ (i / (8*w)) * (i/8) := by
  have h : 9 ≤ i / (8*w) := (Nat.le_div_iff_mul_le (by omega : 0 < 8*w)).mpr (by omega)
  apply le_trans _ (Nat.mul_le_mul_right (i/8) h)
  omega

/-- Different bounds for the exponent of A and for the decimal shift. -/
theorem separation {p i q : ℕ} (hp : p.Coprime 10)
    (h : prefixed i p < q^4) :
    10^(((Nat.digits 10 p).length + 1) * (i/(8*((Nat.digits 10 p).length + 1))) + i/8) < q := by
  by_contra! he
  have hb := Nat.pow_le_pow_left he 4
  rw [← pow_mul] at hb
  have hw := Nat.mul_div_le i (8*((Nat.digits 10 p).length + 1))
  rw [mul_assoc] at hw
  exact (h.trans_le (hb.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans
    (powerLow hp i)))).false

theorem longPeriod {p i q : ℕ} (hp : p.Coprime 10)
    (h : prefixed i p < q^4) (hd : q ∣ prefixed i p) :
    ∀ d, 0 < d → d ≤ (i/(8*((Nat.digits 10 p).length + 1))) * (i/8) → ¬ (10:ℤ)^d ≡ 1 [ZMOD (q:ℤ)] := by
  intro d hd' hle he
  exact (separation hp h).not_ge (smallCap hp hd' hle he hd)

theorem newDivisor {p i q : ℕ} (hp : p.Coprime 10) (hi : 72 * ((Nat.digits 10 p).length + 1) ≤ i)
    (h : prefixed i p < q^4) (hd : q ∣ prefixed i p) : ∀ j < i, ¬q ∣ prefixed j p := by
  have hw : 0 < ((Nat.digits 10 p).length + 1) := by omega
  have hl := horizon hw hi
  intro j hj hq
  have hb := smallGCD (H:=i/(8*((Nat.digits 10 p).length + 1))) (J:=i/8) hp hj (by omega)
  exact (separation hp h).not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (fpos hp j))
    (Nat.dvd_gcd hq hd)).trans hb)

theorem band_of_odd {n : ℕ} (hn : 1 < n) (h : n < n.minFac^4)
    (ho : n.primeFactors.card % 2 = 1) (hc : ¬ n.Prime) :
    n.minFac^3 ≤ n ∨ n.minFac^2 = n := by
  by_cases hol : n.primeFactors.card ≤ 1
  · obtain ⟨a,ha,ha',he⟩ := oneBase hn h hol hc
    rcases show a = 2 ∨ a = 3 by omega with rfl|rfl
    · exact .inr he.symm
    · exact .inl he.ge
  · have ht : 3 ≤ n.primeFactors.card := by omega
    have hlow : n.minFac^n.primeFactors.card ≤ ∏ r ∈ n.primeFactors, r := by
      apply pow_card_le_prod
      intro r hr
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
      exact Nat.minFac_le_of_dvd hp.two_le hd
    exact .inl ((Nat.pow_le_pow_right (Nat.minFac_prime hn.ne').pos ht).trans
      (hlow.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))))

theorem history {p i q : ℕ} (hq : q.Prime) :
    q ∣ (∏ j ∈ range i, prefixed j p) ↔ ∃ j < i, q ∣ prefixed j p := by
  induction i with
  | zero => simp [hq.not_dvd_one]
  | succ i ih =>
    rw [prod_range_succ, hq.dvd_mul, ih]
    constructor
    · rintro (⟨j,hj,hd⟩|hd)
      · exact ⟨j,by omega,hd⟩
      · exact ⟨i,by omega,hd⟩
    · rintro ⟨j,hj,hd⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact .inl ⟨j,h,hd⟩
      · exact .inr hd

theorem changeSign {p i : ℕ}
    (hi : ¬ ∃ q ∈ (prefixed i p).primeFactors, q ∣ (∏ j ∈ range i, prefixed j p)) (hp : p.Coprime 10) :
    (∏ j ∈ range (i+1), prefixed j p).primeFactors.card % 2 ≠
      (∏ j ∈ range i, prefixed j p).primeFactors.card % 2 ↔
      (prefixed i p).primeFactors.card % 2 = 1 := by
  have dis : Disjoint (∏ j ∈ range i, prefixed j p).primeFactors (prefixed i p).primeFactors := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact hi ⟨q,hq',(Nat.mem_primeFactors.mp hq).2.1⟩
  have hpos : 0 < (∏ j ∈ range i, prefixed j p) := prod_pos (fun j _ => fpos hp j)
  rw [prod_range_succ,
      Nat.primeFactors_mul hpos.ne' (fpos hp _).ne', card_union_of_disjoint dis]
  omega

theorem seed {n : ℕ} (hn : 4 ≤ n) :
    (Nat.nth Nat.Prime (n-1)).Prime ∧ 7 ≤ Nat.nth Nat.Prime (n-1) := by
  refine ⟨Nat.prime_nth_prime _,?_⟩
  rw [← Nat.nth_prime_three_eq_seven]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

theorem good {p : ℕ} (hp : p.Prime) (hl : 7 ≤ p) : p.Coprime 10 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 2*5 from hd) with h|h
  · exact (Nat.le_of_dvd (by decide) h).not_gt (by omega)
  · exact (Nat.le_of_dvd (by decide) h).not_gt (by omega)

/- Transfer from parity to a prime count, with a finite correction for old factors. -/
set_option maxHeartbeats 1600000 in
theorem transfer {p : ℕ} (hp : p.Coprime 10) (hl : 1 < p) (N : ℕ) :
    let R := {i ∈ Icc 1 N | prefixed i p < (prefixed i p).minFac^4}
    let w := (Nat.digits 10 p).length + 1
    let W := fun i : ℕ => (∏ j ∈ range i, prefixed j p).primeFactors.card % 2
    let D := R.biUnion fun i =>
      (prefixed i p).primeFactors.filter fun q =>
        (q^3 ≤ prefixed i p ∨ q^2 = prefixed i p) ∧
        (∀ j < i, ¬ q ∣ prefixed j p) ∧
        (∀ d, 0 < d → d ≤ (i/(8*w)) * (i/8) → ¬ (10:ℤ)^d ≡ 1 [ZMOD (q:ℤ)]);
    #{i ∈ R | W (i+1) ≠ W i} ≤ 72*w + #{i ∈ Icc 1 N | (prefixed i p).Prime} + #D := by
  intro R w W D
  let changes := {i ∈ R | W (i+1) ≠ W i}
  let primesIn := {i ∈ Icc 1 N | (prefixed i p).Prime}
  let A := range (72*w) ∪ primesIn
  let T := changes \ A
  have prep (i : ℕ) (hi : i ∈ T) :
      (prefixed i p).minFac ∈ D ∧ (∀ j < i, ¬(prefixed i p).minFac ∣ prefixed j p) := by
    obtain ⟨hc,ha⟩ := mem_sdiff.mp hi
    obtain ⟨hr,hf⟩ := mem_filter.mp (show i ∈ changes from hc)
    obtain ⟨hk,h⟩ := mem_filter.mp (show i ∈ R from hr)
    have hi' : 72*w ≤ i := le_of_not_gt (fun h => ha (mem_union_left _ (mem_range.mpr h)))
    have hn : ¬ (prefixed i p).Prime := fun h => ha (mem_union_right _ (mem_filter.mpr ⟨hk,h⟩))
    have hv : 1 < prefixed i p := by unfold prefixed; omega
    have hfree : ¬ ∃ q ∈ (prefixed i p).primeFactors, q ∣ ∏ j ∈ range i, prefixed j p := by
      rintro ⟨q,hq,hpast⟩
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨j,hj,hqj⟩ := (history pr).mp hpast
      have hbig := h.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pr.two_le hd) _)
      exact newDivisor hp hi' hbig hd j hj hqj
    have hb := band_of_odd hv h ((changeSign hfree hp).mp hf) hn
    have hnew := newDivisor hp hi' h (Nat.minFac_dvd _)
    have hlong := longPeriod hp h (Nat.minFac_dvd _)
    refine ⟨mem_biUnion.mpr ⟨i,hr,mem_filter.mpr ⟨?_,hb,hnew,hlong⟩⟩,hnew⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hv.ne',Nat.minFac_dvd _,by omega⟩
  have ht : #T ≤ #D := by
    apply card_le_card_of_injOn (fun i => (prefixed i p).minFac) (fun i hi => (prep i hi).1)
    intro i hi j hj he
    change (prefixed i p).minFac = (prefixed j p).minFac at he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((prep j hj).2 i h (by rw [← he]; exact Nat.minFac_dvd _))
    · exact h
    · exact False.elim ((prep i hi).2 j h (by rw [he]; exact Nat.minFac_dvd _))
  have hsub : changes ⊆ A ∪ T := by
    intro i hi
    by_cases h : i ∈ A
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have ha : #A ≤ 72*w + #primesIn := by
    simpa using card_union_le (range (72*w)) primesIn
  exact hc.trans (Nat.add_le_add ha ht)

theorem combine {K w u v r o d z : ℕ}
    (hr : 40*K + 40*(72*w) + 8*u + 5*v ≤ r) (ho : 2*r ≤ 5*o+u)
    (hd : 8*d ≤ 3*r + v) (ht : o ≤ 72*w + z + d) : K ≤ z := by
  omega

/-- The slack between 2/5 and 3/8 yields arbitrarily many outputs. -/
theorem many (ha : H1) (hb : H2) (hc : H3) {p : ℕ} (hp : p.Prime) (hl : 7 ≤ p)
    (K : ℕ) : ∃ N, K ≤ #{i ∈ Icc 1 N | (prefixed i p).Prime} := by
  let R := fun N : ℕ => {i ∈ Icc 1 N | prefixed i p < (prefixed i p).minFac^4}
  let w := (Nat.digits 10 p).length + 1
  obtain ⟨u,hu⟩ := hb p hp hl
  obtain ⟨v,hv⟩ := hc p hp hl
  obtain ⟨M,hM⟩ := ha p hp hl (40*K + 40*(72*w) + 8*u + 5*v)
  obtain ⟨N,hN,he⟩ := hu M
  have hs : #(R M) ≤ #(R N) := card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl hN))
  have hf := hM.trans hs
  have hm := hv N
  have ht := transfer (good hp hl) hp.one_lt N
  exact ⟨N,combine hf he hm ht⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a114784_R3.H2 := by
  intro h₁ h₂ h₃ n hn
  obtain ⟨hp,hl⟩ := seed hn
  obtain ⟨N,hN⟩ := many h₁ h₂ h₃ hp hl 1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < _ from hN)
  obtain ⟨hk,hd⟩ := mem_filter.mp hi
  exact ⟨i,(mem_Icc.mp hk).1,hd⟩

end OMA.R_oeis_a114784_R3_H2_R1

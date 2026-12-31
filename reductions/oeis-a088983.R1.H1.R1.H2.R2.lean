import OMAReductions.R_oeis_a088983_R1_H1_R1
import Mathlib

-- Reduction oeis-a088983.R1.H1.R1.H2.R2 of step oeis-a088983.R1.H1.R1.H2
-- Credit: @GTXFerrari

/-!
# Rigid shapes for six consecutive integers with two prime divisors

Let C = 36 N, with N = 2^a 3^b, be one of the first three integers.
The theorem early_center gives k > 36 * 10^200 for any unlisted run
starting at k with such a multiple of 36. It also rules out C = k+1.

The theorem profile records the extra conditions. At C = k, only
two pairs of residues modulo 12 survive and C is a square. At C = k+2
there are ten pairs. In this position, lifting the exponent reduces
every proper power to C = 6^p with p prime. A kernel computation
checks all surviving pairs in the box a < 672, b < 420 with N ≤ 10^200. The three hypotheses
concern only the unbounded cases.

Source https://oeis.org/A088983.
-/

namespace OMA.R_oeis_a088983_R1_H1_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/oeis-a088983.R1.H1.R1.H2.R1.lean#L33-L823 (via LTS Wiki)
theorem cycle_pow {a M v d : ℕ}
    (h : a^(v+d) ≡ a^v [MOD M]) (k : ℕ) :
    a^(v+k) ≡ a^(v+k%d) [MOD M] := by
  have move (r n : ℕ) : a^(v+r+d*n) ≡ a^(v+r) [MOD M] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Nat.mul_succ,show v + r + (d*n + d) = v+d+(r+d*n) by omega, pow_add]
      apply (h.mul_right (a^(r+d*n))).trans
      rw [← pow_add, ← Nat.add_assoc]
      exact ih
  simpa only [Nat.add_assoc,Nat.mod_add_div] using move (k%d) (k/d)

theorem cyc {a M d : ℕ} (h : a^d ≡ 1 [MOD M]) (k : ℕ) :
    a^k ≡ a^(k%d) [MOD M] := by
  simpa only [Nat.zero_add] using
    (cycle_pow (a:=a) (M:=M) (v:=0) (d:=d) (by simpa using h) k)

theorem difference_quotient {a : ℕ} (ha : 2 ≤ a) (he : a%2=1) (k : ℕ) :
    ∃ w : ℕ, a^k=(a-1)*w+1 ∧ w%2=k%2 := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨w,hw,hm⟩ := ih
    refine ⟨w*a+1,?_,?_⟩
    · rw [pow_succ,hw]
      nlinarith only [Nat.sub_add_cancel (by omega : 1 ≤ a)]
    · rw [Nat.add_mod, Nat.mul_mod,hm,show a%2=1 by omega]
      omega

theorem odd_quotient {a r : ℕ} (ha : 2 ≤ a) (hr : r%2=1) :
    ∃ w : ℕ, a^r+1=(a+1)*w ∧ w ≡ r [MOD a+1] := by
  obtain ⟨t,rfl⟩ : ∃ t, a=t+2 := ⟨a-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  clear hr
  have s : (t+2)^2 ≡ 1 [MOD t+2+1] := by
    rw [show (t+2)^2=(t+2+1)*(t+1)+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have v : (t+2)*(t+1) ≡ 2 [MOD t+2+1] := by
    rw [show (t+2)*(t+1)=(t+2+1)*t+2 by ring]
    exact Nat.ModEq.modulus_mul_add
  induction k with
  | zero => exact ⟨1,by simp,by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨w,hw,hmod⟩ := ih
    refine ⟨w+(t+2)^(2*k+1)*(t+1),?_,?_⟩
    · rw [mul_add (t+2+1) w, ← hw,show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
      ring
    · rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_succ, pow_mul, mul_assoc]
      have sp : ((t+2)^2)^k ≡ 1 [MOD t+2+1] := by simpa using s.pow k
      exact hmod.add (by simpa only [one_mul] using sp.mul v)

/-- q^i = (q-1)*u + 1 with u ≡ i modulo m, when q ≡ 1 modulo m. -/
theorem geom_mod {q m : ℕ} (hq : 1 ≤ q) (hm : q ≡ 1 [MOD m]) (i : ℕ) :
    ∃ u, q^i=(q-1)*u+1 ∧ u ≡ i [MOD m] := by
  induction i with
  | zero => exact ⟨0,by simp [Nat.ModEq]⟩
  | succ i ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    refine ⟨u*q+1,?_,?_⟩
    · rw [pow_succ,hu]
      nlinarith only [Nat.sub_add_cancel hq]
    · simpa only [mul_one] using (hu'.mul hm).add_right 1

/-- An odd divisor of 2^x*3^y is a power of 3. -/
theorem odd_dvd_smooth {w x y : ℕ} (hw : w ∣ 2^x*3^y) (ho : w % 2 = 1) : ∃ i, w = 3^i := by
  have cp : Nat.Coprime w (2^x) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).pow_right x
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (cp.dvd_of_dvd_mul_left hw)
  exact ⟨i, hi⟩

/-- A divisor of 2^x*3^y prime to 3 is a power of 2. -/
theorem not3_dvd_smooth {w x y : ℕ} (hw : w ∣ 2^x*3^y) (h3 : ¬ 3 ∣ w) : ∃ m, w = 2^m := by
  have cp : Nat.Coprime w (3^y) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm.pow_right y
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cp.dvd_of_dvd_mul_right hw)
  exact ⟨m, hm⟩

theorem pow3_mod8 (j : ℕ) : 3^j % 8 = 1 ∨ 3^j % 8 = 3 := by
  have h := cyc (a:=3) (M:=8) (d:=2) (by decide) j
  unfold Nat.ModEq at h
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> rw [hj] at h <;> norm_num at h <;> omega

/-- 2^n = 3^j + 1 with j ≥ 1 only for (n, j) = (2, 1). -/
theorem catalan_minus {n j : ℕ} (hj : 1 ≤ j) (h : 2^n = 3^j + 1) : n = 2 ∧ j = 1 := by
  have h8 := pow3_mod8 j
  have hn : n ≤ 2 := by
    by_contra hn
    have h8n : 8 ∣ 2^n := by
      rw [show (8:ℕ) = 2^3 by norm_num]
      exact pow_dvd_pow 2 (by omega)
    omega
  have h4 : 2^n ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) hn
  have e4 : (2:ℕ)^2 = 4 := by norm_num
  have hj1 : j = 1 := by
    by_contra hj1
    have h9 : 3^2 ≤ 3^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e9 : (3:ℕ)^2 = 9 := by norm_num
    omega
  subst hj1
  refine ⟨?_, rfl⟩
  interval_cases n <;> simp_all

/-- 2^n + 1 = 3^j with n ≥ 1 only for (n, j) = (1, 1) and (3, 2). -/
theorem catalan_plus {n j : ℕ} (hn : 1 ≤ n) (h : 2^n + 1 = 3^j) :
    (n = 1 ∧ j = 1) ∨ (n = 3 ∧ j = 2) := by
  have hn3 : n ≤ 3 := by
    by_contra hn3
    have h16 : 16 ∣ 2^n := by
      rw [show (16:ℕ) = 2^4 by norm_num]
      exact pow_dvd_pow 2 (by omega)
    have c16 := cyc (a:=3) (M:=16) (d:=4) (by decide) j
    have c5 := cyc (a:=3) (M:=5) (d:=4) (by decide) j
    unfold Nat.ModEq at c16 c5
    have key : j % 4 = 0 := by
      rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h0 | h0 | h0 | h0 <;>
        rw [h0] at c16 <;> norm_num at c16 <;> omega
    rw [key] at c5
    norm_num at c5
    have h5 : 5 ∣ 2^n := by omega
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
    omega
  have h8 : 2^n ≤ 2^3 := Nat.pow_le_pow_right (by norm_num) hn3
  have e8 : (2:ℕ)^3 = 8 := by norm_num
  have hj2 : j ≤ 2 := by
    by_contra hj2
    have h27 : 3^3 ≤ 3^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e27 : (3:ℕ)^3 = 27 := by norm_num
    omega
  interval_cases n <;> interval_cases j <;> simp_all

/-- PP+: for x, y ≥ 1 a prime power 2^x*3^y+1 is prime, or 25, 49 or 289. -/
theorem pp_plus {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : IsPrimePow (2^x*3^y+1)) :
    (2^x*3^y+1).Prime ∨ 2^x*3^y+1 = 25 ∨ 2^x*3^y+1 = 49 ∨ 2^x*3^y+1 = 289 := by
  obtain ⟨q, k, pq, hk, eq⟩ := (isPrimePow_nat_iff _).mp h
  have h2M : 2 ∣ 2^x*3^y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2^x*3^y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have q2 := pq.two_le
  have oq : q % 2 = 1 := by
    by_contra hq
    have : 2 ∣ q^k := dvd_pow (by omega : 2 ∣ q) hk.ne'
    omega
  have q3 : ¬ 3 ∣ q := by
    intro h3
    have : 3 ∣ q^k := dvd_pow h3 hk.ne'
    omega
  have q5 : 5 ≤ q := by omega
  by_cases hk1 : k = 1
  · left
    rw [← eq, hk1, pow_one]
    exact pq
  right
  rcases Nat.even_or_odd k with ⟨f, hf⟩ | hodd
  · -- even exponent: s = q^f with (s-1)(s+1) = 2^x*3^y
    have hf1 : 1 ≤ f := by omega
    obtain ⟨r, hr⟩ : ∃ r, q^f = r + 1 :=
      ⟨q^f - 1, by have := Nat.one_le_pow f q pq.pos; omega⟩
    have hqf : q ≤ q^f := by simpa using Nat.pow_le_pow_right pq.pos hf1
    have r4 : 4 ≤ r := by omega
    have hsq : (q^f)^2 = 2^x*3^y+1 := by rw [← eq, hf, ← two_mul, pow_mul']
    rw [hr] at hsq
    have hprod : r * (r + 2) = 2^x*3^y := by
      have e1 : (r+1)^2 = r*(r+2) + 1 := by ring
      omega
    have dr : r ∣ 2^x*3^y := ⟨r+2, hprod.symm⟩
    have dr2 : r + 2 ∣ 2^x*3^y := ⟨r, by rw [← hprod]; ring⟩
    by_cases hA : 3 ∣ r
    · -- r + 2 is a power of 2: s = 7
      have hB : ¬ 3 ∣ r + 2 := by omega
      obtain ⟨m, hm⟩ := not3_dvd_smooth dr2 hB
      have hm3 : 3 ≤ m := by
        by_contra hm3
        have h22 : 2^m ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e4 : (2:ℕ)^2 = 4 := by norm_num
        omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, 2^n = w + 1 :=
        ⟨2^n - 1, by have := Nat.one_le_pow n 2 (by norm_num); omega⟩
      have h4 : 4 ∣ 2^n := by
        rw [show (4:ℕ) = 2^2 by norm_num]
        exact pow_dvd_pow 2 (by omega)
      have hr' : r = 2 * w := by rw [pow_succ] at hm; omega
      have hwo : w % 2 = 1 := by omega
      have dw : w ∣ 2^x*3^y := (Dvd.intro 2 (by omega : w * 2 = r)).trans dr
      obtain ⟨j, hj⟩ := odd_dvd_smooth dw hwo
      have hj1 : 1 ≤ j := by
        by_contra hj1
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero] at hj
        omega
      obtain ⟨hn2, -⟩ := catalan_minus hj1 (by rw [hw, hj])
      subst hn2
      have hw3 : w = 3 := by
        have e4 : (2:ℕ)^2 = 4 := by norm_num
        omega
      have hr6 : r = 6 := by omega
      rw [hr6] at hprod
      omega
    · -- r is a power of 2: s = 5 or s = 17
      obtain ⟨m, hm⟩ := not3_dvd_smooth dr hA
      have hm2 : 2 ≤ m := by
        by_contra hm2
        have h21 : 2^m ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e2 : (2:ℕ)^1 = 2 := by norm_num
        omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h2n : 2 ∣ 2^n := dvd_pow_self 2 (by omega)
      have hr' : r = 2 * 2^n := by rw [pow_succ] at hm; omega
      have dw : 2^n + 1 ∣ 2^x*3^y := (Dvd.intro 2 (by omega : (2^n + 1) * 2 = r + 2)).trans dr2
      obtain ⟨j, hj⟩ := odd_dvd_smooth dw (by omega)
      rcases catalan_plus (by omega : 1 ≤ n) hj with ⟨hn1, -⟩ | ⟨hn3, -⟩
      · subst hn1
        have hr4 : r = 4 := by norm_num at hr'; omega
        rw [hr4] at hprod
        omega
      · subst hn3
        have hr16 : r = 16 := by norm_num at hr'; omega
        rw [hr16] at hprod
        omega
  · -- odd exponent k ≥ 3: impossible
    exfalso
    have hk3 : 3 ≤ k := by obtain ⟨c, hc⟩ := hodd; omega
    have ko : k % 2 = 1 := Nat.odd_iff.mp hodd
    have q1 : q % 3 = 1 := by
      by_contra hq1
      have hq2 : q ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
      have c1 : q^k ≡ 2^k [MOD 3] := Nat.ModEq.pow k hq2
      have c2 : 2^k ≡ 2^(k%2) [MOD 3] := cyc (a:=2) (M:=3) (d:=2) (by decide) k
      rw [ko, pow_one] at c2
      have c3 := c1.trans c2
      unfold Nat.ModEq at c3
      omega
    have modq3 : q ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    have modq2 : q ≡ 1 [MOD 2] := by unfold Nat.ModEq; omega
    obtain ⟨v, hv, hv3⟩ := geom_mod (by omega : 1 ≤ q) modq3 k
    obtain ⟨v', hv', hv2⟩ := geom_mod (by omega : 1 ≤ q) modq2 k
    have hvv : v = v' := Nat.eq_of_mul_eq_mul_left (show 0 < q-1 by omega) (by omega)
    subst hvv
    unfold Nat.ModEq at hv3 hv2
    have hMv : 2^x*3^y = (q-1)*v := by omega
    have dv : v ∣ 2^x*3^y := ⟨q-1, by rw [hMv]; ring⟩
    obtain ⟨i, hi⟩ := odd_dvd_smooth dv (by omega)
    have hbig : q < q^k := by
      simpa using Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : 1 < k)
    have hv1 : 2 ≤ v := by
      by_contra hv1
      have hle : v ≤ 1 := by omega
      have := Nat.mul_le_mul_left (q-1) hle
      omega
    have hi1 : 1 ≤ i := by
      by_contra hi1
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero] at hi
      omega
    have h3v : 3 ∣ v := by rw [hi]; exact dvd_pow_self 3 (by omega)
    have h3k : 3 ∣ k := by omega
    obtain ⟨g, hg⟩ := h3k
    obtain ⟨d, hd⟩ : ∃ d, q = 2*d+1 := ⟨q/2, by omega⟩
    have gt : 2 ≤ q^3 :=
      le_trans q2 (by simpa using Nat.pow_le_pow_right pq.pos (by norm_num : 1 ≤ 3))
    have od : q^3 % 2 = 1 := by rw [Nat.pow_mod, oq]
    obtain ⟨u, hu, _⟩ := difference_quotient gt od g
    rw [← pow_mul, ← hg, eq] at hu
    have hq3 : q^3 = (2*d)*(4*d^2+6*d+3) + 1 := by rw [hd]; ring
    have hM' : 2^x*3^y = (q^3 - 1)*u := by omega
    have hq3' : q^3 - 1 = (2*d)*(4*d^2+6*d+3) := by omega
    have d1 : q^3 - 1 ∣ 2^x*3^y := ⟨u, hM'⟩
    have d2 : 4*d^2+6*d+3 ∣ q^3 - 1 := ⟨2*d, by rw [hq3']; ring⟩
    obtain ⟨i', hi'⟩ := odd_dvd_smooth (d2.trans d1) (by omega)
    have hd2 : 2 ≤ d := by omega
    have hi2 : 2 ≤ i' := by
      by_contra hi2
      have h31 : 3^i' ≤ 3^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : (3:ℕ)^1 = 3 := by norm_num
      omega
    have h9 : 9 ∣ 4*d^2+6*d+3 := by
      rw [hi', show (9:ℕ) = 3^2 by norm_num]
      exact pow_dvd_pow 3 hi2
    have hd3 : d % 3 = 0 := by omega
    obtain ⟨e, he⟩ : ∃ e, d = 3*e := ⟨d/3, by omega⟩
    have hval : 4*d^2+6*d+3 = 9*(4*e^2+2*e)+3 := by rw [he]; ring
    omega

/-- PP−: for x, y ≥ 1 a prime power 2^x*3^y-1 is prime. -/
theorem pp_minus {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : IsPrimePow (2^x*3^y-1)) :
    (2^x*3^y-1).Prime := by
  obtain ⟨q, k, pq, hk, eq⟩ := (isPrimePow_nat_iff _).mp h
  have h2M : 2 ∣ 2^x*3^y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2^x*3^y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hM : 1 ≤ 2^x*3^y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eq' : q^k + 1 = 2^x*3^y := by omega
  have q2 := pq.two_le
  have oq : q % 2 = 1 := by
    by_contra hq
    have : 2 ∣ q^k := dvd_pow (by omega : 2 ∣ q) hk.ne'
    omega
  have q3 : ¬ 3 ∣ q := by
    intro h3
    have : 3 ∣ q^k := dvd_pow h3 hk.ne'
    omega
  have q5 : 5 ≤ q := by omega
  by_cases hk1 : k = 1
  · rw [← eq, hk1, pow_one]
    exact pq
  exfalso
  rcases Nat.even_or_odd k with ⟨f, hf⟩ | hodd
  · -- even exponent: a square is not 2 modulo 3
    have hsq : (q^f)^2 = q^k := by rw [hf, ← two_mul, pow_mul']
    have tab : ∀ i : Fin 3, i.val^2 % 3 ≠ 2 := by decide
    have hm := tab ⟨q^f % 3, by omega⟩
    change (q^f % 3)^2 % 3 ≠ 2 at hm
    rw [← Nat.pow_mod, hsq] at hm
    omega
  · -- odd exponent k ≥ 3: (q^k+1)/(q+1) is an odd power of 3
    have hk3 : 3 ≤ k := by obtain ⟨c, hc⟩ := hodd; omega
    have ko : k % 2 = 1 := Nat.odd_iff.mp hodd
    obtain ⟨w, hw, hwm⟩ := odd_quotient q2 ko
    have hMw : 2^x*3^y = (q+1)*w := by omega
    have hwo : w % 2 = 1 := by
      have h2 := hwm.of_dvd (by omega : 2 ∣ q+1)
      unfold Nat.ModEq at h2
      omega
    have dw : w ∣ 2^x*3^y := ⟨q+1, by rw [hMw]; ring⟩
    obtain ⟨i, hi⟩ := odd_dvd_smooth dw hwo
    have hbig : q < q^k := by
      simpa using Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : 1 < k)
    have hw2 : 2 ≤ w := by
      by_contra hw2
      have hle : w ≤ 1 := by omega
      have := Nat.mul_le_mul_left (q+1) hle
      omega
    have hi1 : 1 ≤ i := by
      by_contra hi1
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero] at hi
      omega
    have h3w : 3 ∣ w := by rw [hi]; exact dvd_pow_self 3 (by omega)
    have q2m : q % 3 = 2 := by
      by_contra hq
      have hq1 : q ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
      have c1 : q^k ≡ 1^k [MOD 3] := Nat.ModEq.pow k hq1
      rw [one_pow] at c1
      unfold Nat.ModEq at c1
      omega
    have h3k : 3 ∣ k := by
      have h3 := hwm.of_dvd (by omega : 3 ∣ q+1)
      unfold Nat.ModEq at h3
      omega
    obtain ⟨g, hg⟩ := h3k
    have go : g % 2 = 1 := by omega
    have gt : 2 ≤ q^3 :=
      le_trans q2 (by simpa using Nat.pow_le_pow_right pq.pos (by norm_num : 1 ≤ 3))
    obtain ⟨u, hu, _⟩ := odd_quotient gt go
    rw [← pow_mul, ← hg] at hu
    obtain ⟨d, hd⟩ : ∃ d, q = 2*d+1 := ⟨q/2, by omega⟩
    have hq3 : q^3 + 1 = (2*d+2)*(4*d^2+2*d+1) := by rw [hd]; ring
    have d1 : q^3 + 1 ∣ 2^x*3^y := ⟨u, by omega⟩
    have d2 : 4*d^2+2*d+1 ∣ q^3 + 1 := ⟨2*d+2, by rw [hq3]; ring⟩
    obtain ⟨i', hi'⟩ := odd_dvd_smooth (d2.trans d1) (by omega)
    have hd2 : 2 ≤ d := by omega
    have hi2 : 2 ≤ i' := by
      by_contra hi2
      have h31 : 3^i' ≤ 3^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : (3:ℕ)^1 = 3 := by norm_num
      omega
    have h9 : 9 ∣ 4*d^2+2*d+1 := by
      rw [hi', show (9:ℕ) = 3^2 by norm_num]
      exact pow_dvd_pow 3 hi2
    have hd3 : d % 3 = 2 := by omega
    obtain ⟨e, he⟩ : ∃ e, d = 3*e+2 := ⟨d/3, by omega⟩
    have hval : 4*d^2+2*d+1 = 9*(4*e^2+6*e+2)+3 := by rw [he]; ring
    omega

/-- The values of 2^a * 3^b below 33. -/
theorem small_values {a b : ℕ} (h : 2^a*3^b < 33) :
    2^a*3^b ∈ ({1,2,3,4,6,8,9,12,16,18,24,27,32} : Finset ℕ) := by
  have ha : a < 6 := by
    by_contra ha
    have h1 : 2^6 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 3^b := Nat.one_le_pow _ _ (by norm_num)
    have h3 := Nat.mul_le_mul_left (2^a) h2
    norm_num at h1
    omega
  have hb : b < 4 := by
    by_contra hb
    have h1 : 3^4 ≤ 3^b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2^a := Nat.one_le_pow _ _ (by norm_num)
    have h3 := Nat.mul_le_mul_right (3^b) h2
    norm_num at h1
    omega
  interval_cases a <;> interval_cases b <;> simp_all

/-- The certificate: 13 values of N times 3 offsets. -/
theorem small_N {N t : ℕ} (hN : N ∈ ({1,2,3,4,6,8,9,12,16,18,24,27,32} : Finset ℕ)) (ht : t < 3)
    (absent : 36*N - t ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ)) :
    ∃ i < 6, i ≠ t ∧ i ≠ t+2 ∧ i ≠ t+3 ∧ (36*N - t + i).primeFactors.card ≠ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> interval_cases t
  -- N = 1
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 37 prime
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 37 prime
  · exact ⟨3, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 37 prime
  -- N = 2
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 73 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 71 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 70 = 2*5*7
  -- N = 3
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 109 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 107 prime
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 107 prime
  -- N = 4
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 149 prime
  · exact absurd (by decide +kernel) absent -- k = 143 is listed
  · exact absurd (by decide +kernel) absent -- k = 142 is listed
  -- N = 6
  · exact ⟨4, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 220 = 2^2*5*11
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 220 = 2^2*5*11
  · exact absurd (by decide +kernel) absent -- k = 214 is listed
  -- N = 8
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 289 = 17^2
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 289 = 17^2
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 286 = 2*11*13
  -- N = 9
  · exact absurd (by decide +kernel) absent -- k = 324 is listed
  · exact absurd (by decide +kernel) absent -- k = 323 is listed
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 322 = 2*7*23
  -- N = 12
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 433 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 431 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 430 = 2*5*43
  -- N = 16
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 577 prime
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 577 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 574 = 2*7*41
  -- N = 18
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 653 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 647 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 646 = 2*17*19
  -- N = 24
  · exact ⟨4, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 868 = 2^2*7*31
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 863 prime
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 863 prime
  -- N = 27
  · exact ⟨5, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 977 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 971 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 970 = 2*5*97
  -- N = 32
  · exact ⟨1, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 1153 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 1151 prime
  · exact ⟨0, by decide, by decide, by decide, by decide, by decide +kernel⟩ -- 1150 = 2*5^2*23

theorem h4_cycle_pow {a M v d : ℕ}
    (h : a^(v+d) ≡ a^v [MOD M]) (k : ℕ) :
    a^(v+k) ≡ a^(v+k%d) [MOD M] := by
  have move (r n : ℕ) : a^(v+r+d*n) ≡ a^(v+r) [MOD M] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Nat.mul_succ,show v + r + (d*n + d) = v+d+(r+d*n) by omega, pow_add]
      apply (h.mul_right (a^(r+d*n))).trans
      rw [← pow_add, ← Nat.add_assoc]
      exact ih
  simpa only [Nat.add_assoc,Nat.mod_add_div] using move (k%d) (k/d)

theorem h4_cyc {a M d : ℕ} (h : a^d ≡ 1 [MOD M]) (k : ℕ) :
    a^k ≡ a^(k%d) [MOD M] := by
  simpa only [Nat.zero_add] using
    (h4_cycle_pow (a:=a) (M:=M) (v:=0) (d:=d) (by simpa using h) k)

/-- A prime divisible by 5 and larger than 5 does not exist. -/
theorem h4_no_prime {P : ℕ} (hP : P.Prime) (h5 : P % 5 = 0) (hbig : 5 < P) : False := by
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hP).mp (Nat.dvd_of_mod_eq_zero h5)
  omega

/-- b = 1 mod 4, so k = b + 2 = 3 mod 4: 3^k = 3^3 = 2 mod 5 and 5 divides 2*3^k + 1. -/
theorem h4_caseA1 {b : ℕ} (hb : b % 4 = 1) : (2 * 3 ^ (b + 2) + 1) % 5 = 0 := by
  have h := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 2)
  rw [show (b + 2) % 4 = 3 by omega] at h
  unfold Nat.ModEq at h
  norm_num at h
  omega

/-- b = 3 mod 4, so k - 1 = b + 1 = 0 mod 4: 3^(k-1) = 1 mod 5 and 5 divides 4*3^(k-1) + 1. -/
theorem h4_caseA3 {b : ℕ} (hb : b % 4 = 3) : (4 * 3 ^ (b + 1) + 1) % 5 = 0 := by
  have h := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 1)
  rw [show (b + 1) % 4 = 0 by omega] at h
  unfold Nat.ModEq at h
  norm_num at h
  omega

/-- From ω(p^j*w) = 2 with p prime, j ≠ 0 and p ∤ w, the cofactor w is a prime power
(the lemma `cofactor` of the reduction). -/
theorem h4_cofactor {p j w : ℕ} (hp : p.Prime) (hj : j ≠ 0) (hw : ¬ p ∣ w)
    (h : (p^j*w).primeFactors.card = 2) : IsPrimePow w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (dvd_zero p)
  have hnot : p ∉ w.primeFactors := fun hm => hw (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.primeFactors_mul (pow_ne_zero j hp.ne_zero) hw0, Nat.primeFactors_prime_pow hj hp,
    Finset.singleton_union, Finset.card_insert_of_notMem hnot] at h
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

/-- A prime power divisible by 5 is a power of 5. -/
theorem h4_pow_five {M : ℕ} (hpp : IsPrimePow M) (h5 : 5 ∣ M) : ∃ j, M = 5 ^ j := by
  obtain ⟨p, j, hp, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : 5 = p :=
    (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  exact ⟨j, by rw [e]⟩

/-- Modulo 27 (5 has order 18): 2*5^j = 1 mod 27 only for j = 7 mod 18. -/
theorem h4_mod27 {j : ℕ} (h : 2 * 5 ^ j % 27 = 1) : j % 18 = 7 := by
  have c := h4_cyc (a := 5) (M := 27) (d := 18) (by decide) j
  unfold Nat.ModEq at c
  have hr : j % 18 < 18 := Nat.mod_lt _ (by norm_num)
  have key : ∀ r, r < 18 → 2 * (5 ^ r % 27) % 27 = 1 → r = 7 := by decide
  apply key _ hr
  rw [← c]
  omega

/-- Modulo 19 (5 has order 9 and 3 has order 18): if j = 7 mod 18 and 3^k + 1 = 2*5^j,
then 5^j = 5^7 = 16, 3^k = 31 = 12, and 3^k = 12 mod 19 only for k = 15 mod 18. -/
theorem h4_mod19 {j k : ℕ} (hj : j % 18 = 7) (h : 3 ^ k + 1 = 2 * 5 ^ j) : k % 18 = 15 := by
  have c5 := h4_cyc (a := 5) (M := 19) (d := 18) (by decide) j
  have c3 := h4_cyc (a := 3) (M := 19) (d := 18) (by decide) k
  unfold Nat.ModEq at c5 c3
  rw [hj] at c5
  norm_num at c5
  have h3 : 3 ^ k % 19 = 12 := by omega
  have hr : k % 18 < 18 := Nat.mod_lt _ (by norm_num)
  have key : ∀ r, r < 18 → 3 ^ r % 19 = 12 → r = 15 := by decide
  apply key _ hr
  rw [← c3]
  exact h3

/-- b = 0 mod 4, so k = b + 2 = 2 mod 4: 5 divides 3^k + 1 and 3^k + 1 = 2 mod 8, so Q4 forces
3^k + 1 = 2*5^j; then `h4_mod27` and `h4_mod19` make k odd. -/
theorem h4_caseB {b : ℕ} (hb : b % 4 = 0) (hb1 : 1 ≤ b)
    (hC4 : (4 * 3 ^ (b + 2) + 4).primeFactors.card = 2) : False := by
  have h8 : 3 ^ (b + 2) % 8 = 1 := by
    have c := h4_cyc (a := 3) (M := 8) (d := 2) (by decide) (b + 2)
    rw [show (b + 2) % 2 = 0 by omega] at c
    unfold Nat.ModEq at c
    norm_num at c
    exact c
  have h5 : 3 ^ (b + 2) % 5 = 4 := by
    have c := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 2)
    rw [show (b + 2) % 4 = 2 by omega] at c
    unfold Nat.ModEq at c
    norm_num at c
    exact c
  obtain ⟨M, hM⟩ : ∃ M, 3 ^ (b + 2) + 1 = 2 * M := ⟨(3 ^ (b + 2) + 1) / 2, by omega⟩
  have hModd : ¬ 2 ∣ M := by omega
  have e8 : (2:ℕ) ^ 3 * M = 4 * 3 ^ (b + 2) + 4 := by
    rw [show (2:ℕ) ^ 3 = 8 by norm_num]
    omega
  have hpp : IsPrimePow M :=
    h4_cofactor (p := 2) (j := 3) Nat.prime_two (by norm_num) hModd (by rw [e8]; exact hC4)
  have h5M : 5 ∣ M := by omega
  obtain ⟨j, hj⟩ := h4_pow_five hpp h5M
  have e : 3 ^ (b + 2) + 1 = 2 * 5 ^ j := by rw [hM, hj]
  have h27 : 2 * 5 ^ j % 27 = 1 := by
    have : 3 ^ (b + 2) = 27 * 3 ^ (b - 1) := by
      rw [show b + 2 = 3 + (b - 1) by omega, pow_add]
      norm_num
    omega
  have := h4_mod19 (h4_mod27 h27) e
  omega

/-- Sophie Germain: 4s^4 + 1 = (2s(s+1)+1)(2s(s-1)+1). -/
theorem h4_sophie (s : ℕ) (hs : 1 ≤ s) :
    4 * s ^ 4 + 1 = (2 * (s * (s + 1)) + 1) * (2 * (s * (s - 1)) + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- The two Sophie Germain factors are coprime: a common prime divides their difference 4s,
so it is 2 (but the factors are odd) or divides s (but the factors are 1 mod s). -/
theorem h4_coprime (s : ℕ) (hs : 1 ≤ s) :
    Nat.Coprime (2 * (s * (s + 1)) + 1) (2 * (s * (s - 1)) + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hdiff : 2 * (s * (s + 1)) + 1 = (2 * (s * (s - 1)) + 1) + 4 * s := by
    obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h1' : p ∣ (2 * (s * (s - 1)) + 1) + 4 * s := by
    rw [← hdiff]
    exact h1
  have h4s : p ∣ 4 * s := (Nat.dvd_add_right h2).mp h1'
  rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | hsd
  · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    subst hp2
    omega
  · have hm : p ∣ 2 * (s * (s + 1)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hsd (s + 1)) 2
    have h1'' : p ∣ 1 := (Nat.dvd_add_right hm).mp h1
    exact hp.ne_one (Nat.dvd_one.mp h1'')

/-- ω(u*v) = 2 with u, v ≥ 2 coprime: both u and v are prime powers. -/
theorem h4_split {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hc : Nat.Coprime u v)
    (h : (u * v).primeFactors.card = 2) : IsPrimePow u ∧ IsPrimePow v := by
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
  have hu1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < u)).card_pos
  have hv1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < v)).card_pos
  exact ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega),
    isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)⟩

/-- Lifting the exponent at 3: v_3(25^c - 1) = v_3(24) + v_3(c) = 1 + v_3(c), so if 3^m divides
25^c - 1 (c ≠ 0), then 3^(m-1) divides c. -/
theorem h4_lte {m c : ℕ} (hc : c ≠ 0) (h : 3 ^ m ∣ 25 ^ c - 1) : 3 ^ (m - 1) ∣ c := by
  have hne : 25 ^ c - 1 ≠ 0 := by
    have : 1 < 25 ^ c := Nat.one_lt_pow hc (by norm_num)
    omega
  have hmul : padicValNat 3 (3 * 8) = padicValNat 3 3 + padicValNat 3 8 :=
    padicValNat.mul (by norm_num) (by norm_num)
  have h33 : padicValNat 3 3 = 1 := padicValNat_self
  have h38 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have h24 : padicValNat 3 (25 - 1) = 1 := by
    rw [show (25:ℕ) - 1 = 3 * 8 by norm_num, hmul, h33, h38]
  have hv : padicValNat 3 (25 ^ c - 1) = 1 + padicValNat 3 c := by
    have := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1) ⟨1, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) hc
    rw [one_pow] at this
    rw [this, h24]
  have hm : m ≤ padicValNat 3 (25 ^ c - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hc).mpr (by omega)

/-- A power 5^a (a ≠ 0) that is 1 modulo 3^(n+2) is at least 25^(3^(n+1)): a is even since
5^a = 1 mod 3, and with a = 2c, `h4_lte` gives 3^(n+1) ∣ c. -/
theorem h4_five_pow_big {n a : ℕ} (ha : a ≠ 0) (h : 5 ^ a % 3 ^ (n + 2) = 1) :
    25 ^ (3 ^ (n + 1)) ≤ 5 ^ a := by
  have h3 : 5 ^ a % 3 = 1 := by
    have hd : 3 ∣ 3 ^ (n + 2) := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hd, h]
  have ha2 : a % 2 = 0 := by
    have c := h4_cyc (a := 5) (M := 3) (d := 2) (by decide) a
    unfold Nat.ModEq at c
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · exact e
    · rw [e] at c
      norm_num at c
      omega
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  have hc : c ≠ 0 := by omega
  have e25 : (5:ℕ) ^ (2 * c) = 25 ^ c := by
    rw [pow_mul]
    norm_num
  rw [e25] at h ⊢
  have hdvd : 3 ^ (n + 2) ∣ 25 ^ c - 1 := by
    have hdm := Nat.div_add_mod (25 ^ c) (3 ^ (n + 2))
    rw [h] at hdm
    exact ⟨25 ^ c / 3 ^ (n + 2), by omega⟩
  have hl := h4_lte hc hdvd
  rw [show n + 2 - 1 = n + 1 by omega] at hl
  have hle : 3 ^ (n + 1) ≤ c := Nat.le_of_dvd (by omega) hl
  exact Nat.pow_le_pow_right (by norm_num) hle

/-- 2*9^(n+2) + 2*3^(n+2) + 1 < 25^(3^(n+1)): 181 < 15625 at n = 0; from n to n + 1 the left side
grows at most 9 times and the right side is cubed. -/
theorem h4_size (n : ℕ) : 2 * 9 ^ (n + 2) + 2 * 3 ^ (n + 2) + 1 < 25 ^ (3 ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : (25:ℕ) ^ (3 ^ (n + 1 + 1)) = (25 ^ (3 ^ (n + 1))) ^ 3 := by
      rw [pow_succ 3 (n + 1), pow_mul]
    have e9 : (9:ℕ) ^ (n + 1 + 2) = 9 * 9 ^ (n + 2) := by ring
    have e3 : (3:ℕ) ^ (n + 1 + 2) = 3 * 3 ^ (n + 2) := by ring
    rw [e, e9, e3]
    have hx : 1 ≤ 9 ^ (n + 2) := Nat.one_le_pow _ _ (by norm_num)
    have hA3 : 3 ≤ 25 ^ (3 ^ (n + 1)) := by omega
    have h9 : 3 * 3 ≤ 25 ^ (3 ^ (n + 1)) * 25 ^ (3 ^ (n + 1)) := Nat.mul_le_mul hA3 hA3
    have hcube : 9 * 25 ^ (3 ^ (n + 1)) ≤ (25 ^ (3 ^ (n + 1))) ^ 3 := by
      calc 9 * 25 ^ (3 ^ (n + 1))
          ≤ (25 ^ (3 ^ (n + 1)) * 25 ^ (3 ^ (n + 1))) * 25 ^ (3 ^ (n + 1)) :=
            Nat.mul_le_mul (by omega) (le_refl _)
        _ = (25 ^ (3 ^ (n + 1))) ^ 3 := by ring
    omega

/-- A Sophie Germain factor F with F a prime power, 5 ∣ F, F = 1 mod 3^(n+2) and
F ≤ 2*9^(n+2) + 2*3^(n+2) + 1 does not exist. -/
theorem h4_factor {n F : ℕ} (hpp : IsPrimePow F) (h5 : 5 ∣ F) (hmod : F % 3 ^ (n + 2) = 1)
    (hle : F ≤ 2 * 9 ^ (n + 2) + 2 * 3 ^ (n + 2) + 1) : False := by
  obtain ⟨a, rfl⟩ := h4_pow_five hpp h5
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at h5
  have h1 := h4_five_pow_big ha hmod
  have h2 := h4_size n
  omega

/-- (2*(s*t) + 1) mod s = 1 for s ≥ 2. -/
theorem h4_mod_s {s t : ℕ} (hs : 2 ≤ s) : (2 * (s * t) + 1) % s = 1 := by
  rw [show 2 * (s * t) + 1 = 1 + s * (2 * t) by ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- b = 2 mod 4, b ≥ 6, so k = b + 2 = 4(n+2): Q1 fails, by `h4_sophie`, `h4_coprime`,
`h4_split` and `h4_factor`. -/
theorem h4_caseC {b : ℕ} (hb : b % 4 = 2) (hb6 : 6 ≤ b)
    (hC1 : (4 * 3 ^ (b + 2) + 1).primeFactors.card = 2) : False := by
  obtain ⟨n, hn⟩ : ∃ n, b + 2 = 4 * (n + 2) := ⟨(b + 2) / 4 - 2, by omega⟩
  have hs9 : 9 ≤ 3 ^ (n + 2) := by
    calc (9:ℕ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h9 : (9:ℕ) ^ (n + 2) = 3 ^ (n + 2) * 3 ^ (n + 2) := by
    rw [show (9:ℕ) = 3 * 3 by norm_num, mul_pow]
  have h5 : 5 ∣ 4 * 3 ^ (b + 2) + 1 := by
    have c := h4_cyc (a := 3) (M := 5) (d := 4) (by decide) (b + 2)
    rw [show (b + 2) % 4 = 0 by omega] at c
    unfold Nat.ModEq at c
    norm_num at c
    omega
  have hC : 4 * 3 ^ (b + 2) + 1 = (2 * (3 ^ (n + 2) * (3 ^ (n + 2) + 1)) + 1) *
      (2 * (3 ^ (n + 2) * (3 ^ (n + 2) - 1)) + 1) := by
    rw [← h4_sophie (3 ^ (n + 2)) (by omega), hn]
    ring
  rw [hC] at hC1 h5
  have hpos1 : 0 < 3 ^ (n + 2) * (3 ^ (n + 2) + 1) := Nat.mul_pos (by omega) (by omega)
  have hpos2 : 0 < 3 ^ (n + 2) * (3 ^ (n + 2) - 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hpp1, hpp2⟩ := h4_split (by omega) (by omega) (h4_coprime (3 ^ (n + 2)) (by omega)) hC1
  have eplus : 2 * (3 ^ (n + 2) * (3 ^ (n + 2) + 1)) + 1 =
      2 * (3 ^ (n + 2) * 3 ^ (n + 2)) + 2 * 3 ^ (n + 2) + 1 := by ring
  have hminus : 3 ^ (n + 2) * (3 ^ (n + 2) - 1) ≤ 3 ^ (n + 2) * 3 ^ (n + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with hF | hF
  · exact h4_factor (n := n) hpp1 hF (h4_mod_s (by omega)) (by omega)
  · exact h4_factor (n := n) hpp2 hF (h4_mod_s (by omega)) (by omega)

/-- The hypotheses of H4 never hold together once 33 ≤ 3^b. -/
theorem h4_absurd {b : ℕ} (big : 33 ≤ 3 ^ b)
    (p1 : (2 * 3 ^ (b + 2) + 1).Prime) (p2 : (4 * 3 ^ (b + 1) + 1).Prime)
    (c1 : (4 * 3 ^ (b + 2) + 1).primeFactors.card = 2)
    (c4 : (4 * 3 ^ (b + 2) + 4).primeFactors.card = 2) : False := by
  have hb3 : 3 ≤ b := by
    rcases Nat.lt_or_ge b 3 with hlt | hge
    · interval_cases b <;> norm_num at big
    · exact hge
  have e1 : 3 ^ (b + 2) = 9 * 3 ^ b := by ring
  have e2 : 3 ^ (b + 1) = 3 * 3 ^ b := by ring
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with h | h | h | h
  · exact h4_caseB h (by omega) c4
  · exact h4_no_prime p1 (h4_caseA1 h) (by omega)
  · exact h4_caseC h (by omega) c1
  · exact h4_no_prime p2 (h4_caseA3 h) (by omega)

/-- The statement that was H4 in the 4-child version of the reduction, proved. -/
theorem h4_holds : ∀ b : ℕ, 33 ≤ 3^b →
    (2*3^(b+2)+1).Prime → (4*3^(b+1)+1).Prime →
    (4*3^(b+2)+1).primeFactors.card = 2 → (4*3^(b+2)+4).primeFactors.card = 2 →
    (4*3^(b+2)-1).primeFactors.card ≠ 2 ∧ (4*3^(b+2)+5).primeFactors.card ≠ 2 :=
  fun _ big p1 p2 c1 c4 => (h4_absurd big p1 p2 c1 c4).elim

/-- From ω(p^j*w) = 2 with p prime, j ≠ 0 and p ∤ w, the cofactor w is a prime power. -/
theorem cofactor {p j w : ℕ} (hp : p.Prime) (hj : j ≠ 0) (hw : ¬ p ∣ w)
    (h : (p^j*w).primeFactors.card = 2) : IsPrimePow w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (dvd_zero p)
  have hnot : p ∉ w.primeFactors := fun hm => hw (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.primeFactors_mul (pow_ne_zero j hp.ne_zero) hw0, Nat.primeFactors_prime_pow hj hp,
    Finset.singleton_union, Finset.card_insert_of_notMem hnot] at h
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

theorem card_eq {m n : ℕ} (h : m = n) (hm : m.primeFactors.card = 2) :
    n.primeFactors.card = 2 := by
  subst h
  exact hm

theorem clash {m n : ℕ} (h : m = n) (hm : m.primeFactors.card = 2)
    (hn : n.primeFactors.card ≠ 2) : False :=
  hn (card_eq h hm)

/-- a > 0 and N = 2^a*3^b ≥ 33: ω(36N+4) = 2 forces 9N+1 to be prime. -/
theorem nine_prime {a b : ℕ} (ha : 0 < a) (big : 33 ≤ 2^a*3^b)
    (h : (36*(2^a*3^b)+4).primeFactors.card = 2) : (9*(2^a*3^b)+1).Prime := by
  have h2 : 2 ∣ 2^a*3^b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hpp := cofactor (p := 2) (j := 2) (w := 9*(2^a*3^b)+1) Nat.prime_two (by norm_num)
    (by omega) (by rw [show 2^2*(9*(2^a*3^b)+1) = 36*(2^a*3^b)+4 by ring]; exact h)
  have e : 9*(2^a*3^b)+1 = 2^a*3^(b+2)+1 := by ring
  rw [e] at hpp ⊢
  rcases pp_plus (by omega) (by omega) hpp with q | q | q | q
  · exact q
  all_goals omega

/-- N = 2^a*3^b ≥ 33: ω(36N-2) = 2 forces 18N-1 to be prime. -/
theorem seventeen_prime {a b : ℕ} (big : 33 ≤ 2^a*3^b)
    (h : (36*(2^a*3^b)-2).primeFactors.card = 2) : (18*(2^a*3^b)-1).Prime := by
  have hpp := cofactor (p := 2) (j := 1) (w := 18*(2^a*3^b)-1) Nat.prime_two (by norm_num)
    (by omega) (by rw [show 2^1*(18*(2^a*3^b)-1) = 36*(2^a*3^b)-2 by omega]; exact h)
  have e : 2^(a+1)*3^(b+2) = 18*(2^a*3^b) := by ring
  rw [← e] at hpp ⊢
  exact pp_minus (by omega) (by omega) hpp

-- Credit: @charlesbreeze (merged middle-position proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a088983.R1.H1.R1.H2.R1.H2.lean#L6-L138 (via LTS Wiki)
/-- A prime divisible by a smaller prime r does not exist. -/
theorem j_no_prime {P r : ℕ} (hP : P.Prime) (hr : r.Prime) (h : P % r = 0) (hbig : r < P) :
    False := by
  have := (Nat.prime_dvd_prime_iff_eq hr hP).mp (Nat.dvd_of_mod_eq_zero h)
  omega

/-- A prime power divisible by a prime p is a power of p. -/
theorem j_pow_of_dvd {p M : ℕ} (hp : p.Prime) (hpp : IsPrimePow M) (hd : p ∣ M) :
    ∃ j, M = p ^ j := by
  obtain ⟨q, j, hq, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨j, by rw [e]⟩

/-- Residues of a power through a period: a^d = 1 mod M gives a^k mod M = a^(k mod d) mod M. -/
theorem j_pmod {a M d : ℕ} (h : a ^ d ≡ 1 [MOD M]) (k : ℕ) : a ^ k % M = a ^ (k % d) % M :=
  cyc h k

/-- Square obstruction: X^2 = 2^x*3^y + 1 with x, y ≥ 1 only for X = 5, 7, 17
(X = 2m+1, 4m(m+1) = 2^x*3^y, so m and m+1 are a power of 2 and a power of 3). -/
theorem j_nosq {X x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : X ^ 2 = 2 ^ x * 3 ^ y + 1) :
    X = 5 ∨ X = 7 ∨ X = 17 := by
  have h2M : 2 ∣ 2 ^ x * 3 ^ y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2 ^ x * 3 ^ y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ x * 3 ^ y := by positivity
  have hXo : X % 2 = 1 := by
    rcases Nat.even_or_odd X with ⟨k, hk⟩ | hk
    · subst hk
      have e : (k + k) ^ 2 = 4 * (k * k) := by ring
      omega
    · exact Nat.odd_iff.mp hk
  obtain ⟨m, rfl⟩ : ∃ m, X = 2 * m + 1 := ⟨X / 2, by omega⟩
  have hprod : 4 * (m * (m + 1)) = 2 ^ x * 3 ^ y := by
    have e : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hprod
    · exact h0
  have dm : m ∣ 2 ^ x * 3 ^ y := ⟨4 * (m + 1), by rw [← hprod]; ring⟩
  have dm1 : m + 1 ∣ 2 ^ x * 3 ^ y := ⟨4 * m, by rw [← hprod]; ring⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hk
  · obtain ⟨j, hj⟩ := odd_dvd_smooth dm1 (by omega)
    have hj1 : j ≠ 0 := by
      rintro rfl
      simp at hj
      omega
    have h3m1 : 3 ∣ m + 1 := by rw [hj]; exact dvd_pow_self 3 hj1
    obtain ⟨n, hn⟩ := not3_dvd_smooth dm (by omega)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp at hn
        omega
      · exact h0
    rcases catalan_plus hn1 (by rw [← hn]; exact hj) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      norm_num at hn
      omega
    · right; right
      norm_num at hn
      omega
  · obtain ⟨j, hj⟩ := odd_dvd_smooth dm (Nat.odd_iff.mp hk)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp at hj
      subst hj
      omega
    · have h3m : 3 ∣ m := by rw [hj]; exact dvd_pow_self 3 (by omega)
      obtain ⟨n, hn⟩ := not3_dvd_smooth dm1 (by omega)
      obtain ⟨-, rfl⟩ := catalan_minus hj0 (by rw [← hn, ← hj])
      right; left
      norm_num at hj
      omega

/-- Writing n = 5^u * 7^v when 5 and 7 divide n and ω(n) = 2. -/
theorem j_five_seven {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (hω : n.primeFactors.card = 2) : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ n = 5 ^ u * 7 ^ v := by
  obtain ⟨u, w, hw5, hnw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 5 (by norm_num)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnw
    exact hw5 (hnw ▸ h5)
  have hpp : IsPrimePow w :=
    h4_cofactor Nat.prime_five hu hw5 (hnw ▸ hω)
  have h7w : 7 ∣ w :=
    (Nat.Coprime.pow_left u (by norm_num : Nat.Coprime 5 7)).symm.dvd_of_dvd_mul_left (hnw ▸ h7)
  obtain ⟨v, rfl⟩ := j_pow_of_dvd (by norm_num) hpp h7w
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h7w
  exact ⟨u, v, hu, hv, hnw⟩

/-- S-unit, plus side: 5 and 7 cannot both divide 2^A*3^B + 1 (A ≥ 3, B ≥ 1) when ω = 2.
Mod 3 and mod 8 force both exponents even, and then a square contradicts `j_nosq`. -/
theorem j_sunit_plus {A B : ℕ} (hA : 3 ≤ A) (hB : 1 ≤ B) (h5 : 5 ∣ 2 ^ A * 3 ^ B + 1)
    (h7 : 7 ∣ 2 ^ A * 3 ^ B + 1) (hω : (2 ^ A * 3 ^ B + 1).primeFactors.card = 2) : False := by
  obtain ⟨u, v, hu, hv, he⟩ := j_five_seven (by omega) h5 h7 hω
  clear hω h5 h7
  have h8 : 8 ∣ 2 ^ A * 3 ^ B :=
    dvd_mul_of_dvd_left (by rw [show (8:ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hA) _
  have h3 : 3 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have m3 : 5 ^ u * 7 ^ v % 3 = 1 := by omega
  have m8 : 5 ^ u * 7 ^ v % 8 = 1 := by omega
  have c3 := j_pmod (a := 5) (M := 3) (d := 2) (by decide) u
  have c8 := j_pmod (a := 5) (M := 8) (d := 2) (by decide) u
  have d8 := j_pmod (a := 7) (M := 8) (d := 2) (by decide) v
  have d3 : 7 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.mul_mod] at m3 m8
  have hu2 : u % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · exact h
    · rw [h] at c3
      rw [c3, d3] at m3
      norm_num at m3
  have hv2 : v % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · exact h
    · rw [h] at d8
      rw [hu2] at c8
      rw [c8, d8] at m8
      norm_num at m8
  obtain ⟨u', hu'⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
  obtain ⟨v', hv'⟩ : ∃ v', v = 2 * v' := ⟨v / 2, by omega⟩
  have hsq : (5 ^ u' * 7 ^ v') ^ 2 = 2 ^ A * 3 ^ B + 1 := by
    rw [he, hu', hv']; ring
  have h35 : 35 ≤ 5 ^ u' * 7 ^ v' := by
    have a1 : 5 ≤ 5 ^ u' := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) (show 1 ≤ u' by omega)
    have a2 : 7 ≤ 7 ^ v' := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 7) (show 1 ≤ v' by omega)
    calc 35 = 5 * 7 := by norm_num
      _ ≤ 5 ^ u' * 7 ^ v' := Nat.mul_le_mul a1 a2
  rcases j_nosq (by omega) hB hsq with h | h | h <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a088983.R1.H1.R1.H2.R1.H2.lean#L167-L221 (via LTS Wiki)
/-- Square split: for Y = 2^α*3^β (α, β ≥ 1) with ω(Y^2 - 1) = 2, a prime r dividing Y^2 - 1
is Y - 1 or Y + 1, or (Y, r) is (24, 5), (48, 7) or (288, 17). -/
theorem j_sq {α β r : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : r.Prime)
    (hd : r ∣ (2 ^ α * 3 ^ β) ^ 2 - 1) (hω : ((2 ^ α * 3 ^ β) ^ 2 - 1).primeFactors.card = 2) :
    2 ^ α * 3 ^ β = r + 1 ∨ 2 ^ α * 3 ^ β + 1 = r ∨ (2 ^ α * 3 ^ β = 24 ∧ r = 5) ∨
      (2 ^ α * 3 ^ β = 48 ∧ r = 7) ∨ (2 ^ α * 3 ^ β = 288 ∧ r = 17) := by
  have h2 : 2 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ α * 3 ^ β := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ α * 3 ^ β = Z + 1 := ⟨2 ^ α * 3 ^ β - 1, by omega⟩
  have hZ5 : 5 ≤ Z := by omega
  have hfac : (2 ^ α * 3 ^ β) ^ 2 - 1 = Z * (Z + 2) := by
    rw [hZ]
    have e : (Z + 1) ^ 2 = Z * (Z + 2) + 1 := by ring
    omega
  have hcop : Nat.Coprime Z (Z + 2) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hp2 : p ∣ 2 := (Nat.dvd_add_right h1).mp h2'
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst this
    omega
  rw [hfac] at hω hd
  obtain ⟨pp1, pp2⟩ := h4_split (by omega) (by omega) hcop hω
  have pZ : Z.Prime := by
    have e : Z = 2 ^ α * 3 ^ β - 1 := by omega
    rw [e] at pp1 ⊢
    exact pp_minus hα hβ pp1
  have pZ2 : (Z + 2).Prime ∨ Z + 2 = 25 ∨ Z + 2 = 49 ∨ Z + 2 = 289 := by
    have e : Z + 2 = 2 ^ α * 3 ^ β + 1 := by omega
    rw [e] at pp2 ⊢
    exact pp_plus hα hβ pp2
  rcases (Nat.Prime.dvd_mul hr).mp hd with hd1 | hd2
  · left
    have := (Nat.prime_dvd_prime_iff_eq hr pZ).mp hd1
    omega
  · rcases pZ2 with q | q | q | q
    · right; left
      have := (Nat.prime_dvd_prime_iff_eq hr q).mp hd2
      omega
    · right; right; left
      rw [q] at hd2
      have : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 5 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩
    · right; right; right; left
      rw [q] at hd2
      have : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 7 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩
    · right; right; right; right
      rw [q] at hd2
      have : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 17 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩

namespace Sophie

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a088983.R1.H1.R1.H2.R1.H2.lean#L588-L890 (via LTS Wiki)
/-- Sophie Germain: 4s^4 + 1 = (2s(s+1)+1)(2s(s-1)+1). -/
theorem sophie (s : ℕ) (hs : 1 ≤ s) :
    4 * s ^ 4 + 1 = (2 * (s * (s + 1)) + 1) * (2 * (s * (s - 1)) + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- The two Sophie Germain factors are coprime: a common prime divides their difference 4s,
so it is 2 (but the factors are odd) or divides s (but the factors are 1 mod s). -/
theorem coprime_factors (s : ℕ) (hs : 1 ≤ s) :
    Nat.Coprime (2 * (s * (s + 1)) + 1) (2 * (s * (s - 1)) + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hdiff : 2 * (s * (s + 1)) + 1 = (2 * (s * (s - 1)) + 1) + 4 * s := by
    obtain ⟨y, rfl⟩ : ∃ y, s = y + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h1' : p ∣ (2 * (s * (s - 1)) + 1) + 4 * s := by
    rw [← hdiff]
    exact h1
  have h4s : p ∣ 4 * s := (Nat.dvd_add_right h2).mp h1'
  rcases (Nat.Prime.dvd_mul hp).mp h4s with h4 | hsd
  · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    subst hp2
    omega
  · have hm : p ∣ 2 * (s * (s + 1)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hsd (s + 1)) 2
    have h1'' : p ∣ 1 := (Nat.dvd_add_right hm).mp h1
    exact hp.ne_one (Nat.dvd_one.mp h1'')

/-- ω(u*v) = 2 with u, v ≥ 2 coprime: both u and v are prime powers. -/
theorem split {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hc : Nat.Coprime u v)
    (h : (u * v).primeFactors.card = 2) : IsPrimePow u ∧ IsPrimePow v := by
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
  have hu1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < u)).card_pos
  have hv1 := (Nat.nonempty_primeFactors.mpr (by omega : 1 < v)).card_pos
  exact ⟨isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega),
    isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)⟩

/-- A prime power divisible by 5 is a power of 5. -/
theorem pow_five {M : ℕ} (hpp : IsPrimePow M) (h5 : 5 ∣ M) : ∃ j, M = 5 ^ j := by
  obtain ⟨p, j, hp, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : 5 = p :=
    (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  exact ⟨j, by rw [e]⟩

/-- Lifting the exponent at 3: v_3(25^c - 1) = v_3(24) + v_3(c) = 1 + v_3(c), so if 3^m divides
25^c - 1 (c ≠ 0), then 3^(m-1) divides c. -/
theorem lte3 {m c : ℕ} (hc : c ≠ 0) (h : 3 ^ m ∣ 25 ^ c - 1) : 3 ^ (m - 1) ∣ c := by
  have hne : 25 ^ c - 1 ≠ 0 := by
    have : 1 < 25 ^ c := Nat.one_lt_pow hc (by norm_num)
    omega
  have hmul : padicValNat 3 (3 * 8) = padicValNat 3 3 + padicValNat 3 8 :=
    padicValNat.mul (by norm_num) (by norm_num)
  have h33 : padicValNat 3 3 = 1 := padicValNat_self
  have h38 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have h24 : padicValNat 3 (25 - 1) = 1 := by
    rw [show (25:ℕ) - 1 = 3 * 8 by norm_num, hmul, h33, h38]
  have hv : padicValNat 3 (25 ^ c - 1) = 1 + padicValNat 3 c := by
    have := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1) ⟨1, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) hc
    rw [one_pow] at this
    rw [this, h24]
  have hm : m ≤ padicValNat 3 (25 ^ c - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hc).mpr (by omega)

/-- Lifting the exponent at 2: for even j ≠ 0, v_2(5^j - 1) + 1 = v_2(6) + v_2(4) + v_2(j),
that is v_2(5^j - 1) = 2 + v_2(j). So if 2^m divides 5^j - 1, then 2^(m-2) divides j. -/
theorem lte2 {m j : ℕ} (hj : j ≠ 0) (he : Even j) (h : 2 ^ m ∣ 5 ^ j - 1) : 2 ^ (m - 2) ∣ j := by
  have hne : 5 ^ j - 1 ≠ 0 := by
    have : 1 < 5 ^ j := Nat.one_lt_pow hj (by norm_num)
    omega
  have hv := padicValNat.pow_two_sub_one (x := 5) (n := j) (by norm_num) (by norm_num) hj he
  have h6 : padicValNat 2 (5 + 1) = 1 := by
    rw [show (5:ℕ) + 1 = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have h4 : padicValNat 2 (5 - 1) = 2 := by
    rw [show (5:ℕ) - 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have hm : m ≤ padicValNat 2 (5 ^ j - 1) := (padicValNat_dvd_iff_le hne).mp h
  exact (padicValNat_dvd_iff_le hj).mpr (by omega)

/-- 432 K^2 < 25^K for K ≥ 3 (3888 < 15625 at K = 3; the left side grows at most 16/9 times,
the right side 25 times). -/
theorem big_pow {K : ℕ} (hK : 3 ≤ K) : 432 * K ^ 2 < 25 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have h1 : (K + 1) ^ 2 ≤ 25 * K ^ 2 := by nlinarith
    calc 432 * (K + 1) ^ 2 ≤ 432 * (25 * K ^ 2) := Nat.mul_le_mul_left 432 h1
      _ = 25 * (432 * K ^ 2) := by ring
      _ < 25 * 25 ^ K := by omega
      _ = 25 ^ (K + 1) := by ring

/-- The powers of 5 below 3125. -/
theorem five_pow_cases {j : ℕ} (h : 5 ^ j < 3125) :
    5 ^ j = 1 ∨ 5 ^ j = 5 ∨ 5 ^ j = 25 ∨ 5 ^ j = 125 ∨ 5 ^ j = 625 := by
  have hj : j < 5 := by
    by_contra hge
    have : 5 ^ 5 ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  interval_cases j <;> simp

/-- 5^j odd: if j is odd then 5^j = 2 (mod 3). -/
theorem five_pow_mod3 (k : ℕ) : 5 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The key step. A Sophie Germain factor 2(Xt)+1 with X = 2^m 3^n (m, n ≥ 1) and t = X ± 1
is never a power of 5. -/
theorem factor_absurd {m n X t j : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hX : X = 2 ^ m * 3 ^ n)
    (ht : t = X + 1 ∨ t + 1 = X) (hF : 5 ^ j = 2 * (X * t) + 1) : False := by
  have h2m : 2 ≤ 2 ^ m := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h3n : 3 ≤ 3 ^ n := by
    calc (3:ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hX6 : 6 ≤ X := by
    rw [hX]
    calc (6:ℕ) = 2 * 3 := by norm_num
      _ ≤ 2 ^ m * 3 ^ n := Nat.mul_le_mul h2m h3n
  have htX : t ≤ X + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  -- j ≠ 0
  have hj : j ≠ 0 := by
    rintro rfl
    have : 0 < X * t := Nat.mul_pos (by omega) (by omega)
    rw [pow_zero] at hF
    omega
  -- 5^j = 1 (mod 2X)
  have hmod : 5 ^ j % (2 * X) = 1 := by
    rw [hF, show 2 * (X * t) + 1 = 1 + 2 * X * t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hdvd : 2 * X ∣ 5 ^ j - 1 := by
    have hdm := Nat.div_add_mod (5 ^ j) (2 * X)
    rw [hmod] at hdm
    exact ⟨5 ^ j / (2 * X), by omega⟩
  have h2 : 2 ^ (m + 1) ∣ 5 ^ j - 1 :=
    dvd_trans ⟨3 ^ n, by rw [hX]; ring⟩ hdvd
  have h3 : 3 ^ n ∣ 5 ^ j - 1 :=
    dvd_trans ⟨2 ^ (m + 1), by rw [hX]; ring⟩ hdvd
  -- j is even, since 3 divides 5^j - 1
  have hjeven : j % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · exact e
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      have h5 := five_pow_mod3 k
      have h3' : 3 ∣ 5 ^ (2 * k + 1) - 1 := dvd_trans (dvd_pow_self 3 (by omega)) h3
      omega
  obtain ⟨c, rfl⟩ : ∃ c, j = 2 * c := ⟨j / 2, by omega⟩
  have hc : c ≠ 0 := by omega
  have e25 : (5:ℕ) ^ (2 * c) = 25 ^ c := by
    rw [pow_mul]
    norm_num
  -- 3-adic: 3^(n-1) ∣ c
  have hc3 : 3 ^ (n - 1) ∣ c := by
    rw [e25] at h3
    exact lte3 hc h3
  -- 2-adic: 2^(m-2) ∣ c
  have hc2 : 2 ^ (m - 2) ∣ c := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · rw [show m - 2 = 0 by omega, pow_zero]
      exact one_dvd c
    · have h' : 2 ^ (m + 1 - 2) ∣ 2 * c := lte2 (by omega) (even_two_mul c) h2
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ, mul_comm] at h'
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
  -- K = 2^(m-2) 3^(n-1) ≤ c
  have hcop : Nat.Coprime (2 ^ (m - 2)) (3 ^ (n - 1)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hK : 2 ^ (m - 2) * 3 ^ (n - 1) ∣ c := hcop.mul_dvd_of_dvd_of_dvd hc2 hc3
  have hKc : 2 ^ (m - 2) * 3 ^ (n - 1) ≤ c := Nat.le_of_dvd (by omega) hK
  -- X ≤ 12 K
  have h2le : 2 ^ m ≤ 4 * 2 ^ (m - 2) := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m
      simp
    · have e : 2 ^ m = 2 ^ (m - 2) * 2 ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [e]
      omega
  have h3eq : 3 ^ n = 3 * 3 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hX12 : X ≤ 12 * (2 ^ (m - 2) * 3 ^ (n - 1)) := by
    rw [hX]
    calc 2 ^ m * 3 ^ n ≤ (4 * 2 ^ (m - 2)) * (3 * 3 ^ (n - 1)) :=
          Nat.mul_le_mul h2le (le_of_eq h3eq)
      _ = 12 * (2 ^ (m - 2) * 3 ^ (n - 1)) := by ring
  -- size: 5^j = 2Xt + 1 ≤ 3X^2 ≤ 432 K^2
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 ^ (m - 2) * 3 ^ (n - 1) := ⟨_, rfl⟩
  rw [← hKdef] at hKc hX12
  have hsize : 25 ^ c ≤ 432 * K ^ 2 := by
    rw [← e25, hF]
    have h1 : X * t ≤ X * (X + 1) := Nat.mul_le_mul_left X htX
    have h4 : 6 * X ≤ X * X := Nat.mul_le_mul_right X hX6
    have h5 : X * X ≤ (12 * K) * (12 * K) := Nat.mul_le_mul hX12 hX12
    nlinarith
  have hpowc : 25 ^ K ≤ 25 ^ c := Nat.pow_le_pow_right (by norm_num) hKc
  -- so K ≤ 2
  have hK2 : K ≤ 2 := by
    by_contra hgt
    have := big_pow (K := K) (by omega)
    omega
  -- hence n = 1 and m ≤ 3
  have h2pos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  have h3pos : 1 ≤ 3 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hn1 : n = 1 := by
    by_contra hne
    have h33 : 3 ≤ 3 ^ (n - 1) := by
      calc (3:ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ^ (n - 1) ≤ K := by
      rw [hKdef]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hm3 : m ≤ 3 := by
    by_contra hgt
    have h44 : 4 ≤ 2 ^ (m - 2) := by
      calc (4:ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (m - 2) ≤ K := by
      rw [hKdef]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the cases X = 6, 12, 24
  subst hn1
  rw [← e25] at hpowc hsize
  interval_cases m
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega
  · norm_num at hX
    subst hX
    have hb : 5 ^ (2 * c) < 3125 := by omega
    rcases five_pow_cases hb with h | h | h | h | h <;> omega

/-- 5 divides 4X^4 + 1 when 5 does not divide X. -/
theorem five_dvd {X : ℕ} (h : ¬ 5 ∣ X) : 5 ∣ 4 * X ^ 4 + 1 := by
  have key : ∀ r : ℕ, r < 5 → r ≠ 0 → (4 * (r ^ 4 % 5) + 1) % 5 = 0 := by decide
  have hr0 : X % 5 ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have e : (4 * X ^ 4 + 1) % 5 = (4 * ((X % 5) ^ 4 % 5) + 1) % 5 := by
    rw [← Nat.pow_mod]
    omega
  apply Nat.dvd_of_mod_eq_zero
  rw [e]
  exact key _ (Nat.mod_lt _ (by norm_num)) hr0

/-- Theorem SG. a = 0 (mod 4), a ≥ 4, b = 2 (mod 4): 36·2^a·3^b + 1 does not have exactly two
distinct prime factors. -/
theorem sg_plus {a b : ℕ} (ha : a % 4 = 0) (ha4 : 4 ≤ a) (hb : b % 4 = 2) :
    (36 * (2 ^ a * 3 ^ b) + 1).primeFactors.card ≠ 2 := by
  intro hC
  obtain ⟨m, rfl⟩ : ∃ m, a = 4 * m := ⟨a / 4, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, b + 2 = 4 * n := ⟨(b + 2) / 4, by omega⟩
  have hm : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ m * 3 ^ n := ⟨_, rfl⟩
  have hX6 : 6 ≤ X := by
    rw [hX]
    calc (6:ℕ) = 2 ^ 1 * 3 ^ 1 := by norm_num
      _ ≤ 2 ^ m * 3 ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hm)
          (Nat.pow_le_pow_right (by norm_num) hn1)
  have hC4 : 36 * (2 ^ (4 * m) * 3 ^ b) + 1 = 4 * X ^ 4 + 1 := by
    have e3 : (3:ℕ) ^ (4 * n) = 9 * 3 ^ b := by
      rw [← hn, pow_add]
      ring
    rw [hX, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 4, mul_comm n 4, e3]
    ring
  have h5X : ¬ 5 ∣ X := by
    rw [hX]
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h' | h'
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h'
      omega
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h'
      omega
  have h5 := five_dvd h5X
  rw [hC4, sophie X (by omega)] at hC
  rw [sophie X (by omega)] at h5
  have hpos1 : 2 ≤ 2 * (X * (X + 1)) + 1 := by
    have : 0 < X * (X + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hpos2 : 2 ≤ 2 * (X * (X - 1)) + 1 := by
    have : 0 < X * (X - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨hp1, hp2⟩ := split hpos1 hpos2 (coprime_factors X (by omega)) hC
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with hF | hF
  · obtain ⟨j, hj⟩ := pow_five hp1 hF
    exact factor_absurd hm hn1 hX (Or.inl rfl) hj.symm
  · obtain ⟨j, hj⟩ := pow_five hp2 hF
    exact factor_absurd hm hn1 hX (Or.inr (by omega)) hj.symm

end Sophie

/-- For an even base x, lifting at all primes of x ± 1 shows that
x^k ± 1 must have a new prime once it exceeds k times x ± 1. -/
lemma new_support {m N k : ℕ} (m1 : 1 < m) (k0 : k ≠ 0)
    (dv : m ∣ N) (growth : m*k < N)
    (val : ∀ p : ℕ, p.Prime → p ∣ m →
      padicValNat p N = padicValNat p m + padicValNat p k) :
    m.primeFactors.card < N.primeFactors.card := by
  have hn : N ≠ 0 := by omega
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primeFactors_mono dv hn,?_⟩
  intro eq
  have dk : N ∣ m*k := by
    apply (Nat.factorization_le_iff_dvd hn (mul_ne_zero (by omega) k0)).mp
    rw [Nat.factorization_mul (by omega) k0]
    intro p
    rw [Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases d : p ∣ N
      · have pm := Nat.dvd_of_mem_primeFactors (show p ∈ m.primeFactors from
          eq.symm ▸ Nat.mem_primeFactors.mpr ⟨hp,d,hn⟩)
        rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,Nat.factorization_def _ hp,
          val p hp pm]
      · rw [Nat.factorization_eq_zero_of_not_dvd d]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  exact growth.not_ge (Nat.le_of_dvd (by positivity) dk)

lemma grow {x k : ℕ} (hx : 6 ≤ x) (hk : 2 ≤ k) : (x+1)*k+1 < x^k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (x^k) hx, Nat.mul_le_mul_left x hk]

lemma one_prime {m N : ℕ} (hm : 1 < m)
    (lt : m.primeFactors.card < N.primeFactors.card) (h : N.primeFactors.card = 2) :
    IsPrimePow m := by
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd hm.ne'
  have pos := Finset.card_pos.mpr
    (show m.primeFactors.Nonempty from ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩⟩)
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

theorem drop_plus {x k : ℕ} (hx : 6 ≤ x) (ex : 2 ∣ x) (hk : 2 ≤ k) (odd : Odd k)
    (h : (x^k+1).primeFactors.card = 2) : IsPrimePow (x+1) := by
  apply one_prime (by omega) _ h
  have dv : x+1 ∣ x^k + 1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  apply new_support (k := k) (by omega) (by omega) dv (by have := grow hx hk; omega)
  intro p hp pm
  have : Fact p.Prime := ⟨hp⟩
  have op := hp.odd_of_ne_two (by rintro rfl; omega)
  have np : ¬p ∣ x := fun d => hp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr pm)
  simpa using padicValNat.pow_add_pow op pm np odd

theorem drop_minus {x k : ℕ} (hx : 6 ≤ x) (ex : 2 ∣ x) (hk : 2 ≤ k)
    (h : (x^k-1).primeFactors.card = 2) : IsPrimePow (x-1) := by
  apply one_prime (by omega) _ h
  have dv : x-1 ∣ x^k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow x 1 k
  apply new_support (k := k) (by omega) (by omega) dv
  · have := grow hx hk
    have := Nat.mul_le_mul_right k (show x-1 ≤ x+1 by omega)
    omega
  intro p hp pm
  have : Fact p.Prime := ⟨hp⟩
  have op := hp.odd_of_ne_two (by rintro rfl; omega)
  have np : ¬p ∣ x := by
    intro d
    have dd := Nat.dvd_sub d pm
    rw [Nat.sub_sub_self (by omega : 1 ≤ x)] at dd
    exact hp.not_dvd_one dd
  simpa using padicValNat.pow_sub_pow op (by omega : 1 < x) pm np (show k ≠ 0 by omega)

lemma atLeastSix {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : 6 ≤ 2^s * 3^t := by
  calc 6 = 2^1 * 3^1 := by norm_num
       _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
         (Nat.pow_le_pow_right (by decide) ht)

lemma no_odd_plus {x k : ℕ} (hx : 6 ≤ x) (hk : 2 ≤ k) (odd : Odd k)
    (h : (x^k+1).Prime) : False := by
  have dv : x+1 ∣ x^k+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  have le : x < x^k := by simpa using Nat.pow_lt_pow_right (by omega : 1 < x) (show 1 < k by omega)
  have := (Nat.dvd_prime h).mp dv
  omega

/-- The exponents in any of the three forced primes have no common
odd factor larger than one. This version also applies after removing
a common power of two from the exponents. -/
lemma prime_coprime {x y f : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hf : 1 ≤ f)
    (odd : Odd x ∨ Odd y) (pr : (2^(f*x)*3^(f*y)+1).Prime) :
    x.Coprime y := by
  let k := Nat.gcd x y
  have kx : k ∣ x := Nat.gcd_dvd_left x y
  have ky : k ∣ y := Nat.gcd_dvd_right x y
  have ok : Odd k := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro d
    rcases odd with h|h
    · exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr (d.trans kx))
    · exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr (d.trans ky))
  change k = 1
  by_contra ne
  have hi : 2 ≤ k := by have := ok.pos; omega
  obtain ⟨u,hu⟩ := kx
  obtain ⟨v,hv⟩ := ky
  have lu : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have lv : 1 ≤ v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
  have eq : (2^(f*u)*3^(f*v))^k = 2^(f*x)*3^(f*y) := by
    rw [mul_pow,← pow_mul,← pow_mul,hu,hv]
    ring
  have base := atLeastSix (Nat.mul_pos hf lu)
    (Nat.mul_pos hf lv)
  exact no_odd_plus base hi ok (eq.symm ▸ pr)

lemma mod_five_odd (x r : ℕ) (hr : Odd r) (h : x^r%5 = 1 ∨ x^r%5 = 4) :
    x%5 = x^r%5 := by
  have split : x%5 = 0 ∨ x^4 ≡ 1 [MOD 5] := by
    rw [Nat.ModEq,Nat.pow_mod]
    have c : ∀ i < 5, i = 0 ∨ i^4%5 = 1%5 := by decide
    exact c _ (Nat.mod_lt _ (by decide))
  rcases split with z|unit
  · have eq : x^r%5 = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero z).trans (dvd_pow_self _ hr.pos.ne'))
    omega
  rw [j_pmod unit r,Nat.pow_mod] at h ⊢
  have cert : ∀ i < 5, ∀ j < 4, j%2 = 1 →
      (i^j%5 = 1 ∨ i^j%5 = 4) → i = i^j%5 := by decide
  have := Nat.odd_iff.mp hr
  exact cert _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) (by omega) h

/-- If an odd power center supplies two prime divisors at the neighbor
that is a multiple of five, the base is 6 or 24. -/
theorem center_base {s t r : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hr : Odd r) (big : 2 ≤ r)
    (flag : let x := 2^s*3^t
            (x^r%5 = 1 ∧ (x^r-1).primeFactors.card = 2) ∨
            (x^r%5 = 4 ∧ (x^r+1).primeFactors.card = 2)) :
    2^s * 3^t = 6 ∨ 2^s * 3^t = 24 := by
  have lo := atLeastSix hs ht
  have ex : 2 ∣ 2^s*3^t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rcases flag with ⟨u,w⟩|⟨u,w⟩
  · have val := mod_five_odd _ _ hr (Or.inl u)
    have prime := pp_minus hs ht (drop_minus lo ex big w)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five prime).mp (by omega)
    omega
  · have val := mod_five_odd _ _ hr (Or.inr u)
    rcases pp_plus hs ht (drop_plus lo ex big hr w) with p|p|p|p
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five p).mp (by omega)
      omega
    all_goals omega

lemma exclude24 {N r : ℕ} (hr : Odd r) (hr2 : 2 ≤ r)
    (eq : 36*N = 24^r) (p12 : (12*N+1).Prime) (p18 : (18*N+1).Prime)
    (safe : N%5 ≠ 4 ∨ N%7 ≠ 6) : False := by
  have h5 : 24^r % 5 = 4 := by
    rw [j_pmod (by decide : 24^2 ≡ 1 [MOD 5]) r, Nat.odd_iff.mp hr]
    decide
  have h7 := j_pmod (by decide : 24^6 ≡ 1 [MOD 7]) r
  have big : 24^2 ≤ 24^r := Nat.pow_le_pow_right (by decide) hr2
  have := Nat.odd_iff.mp hr
  rcases (by omega : r%6 = 1 ∨ r%6 = 3 ∨ r%6 = 5) with u|u|u
  · obtain ⟨m,rfl⟩ : ∃ m, r = 6*m+1 := ⟨r/6,by omega⟩
    have fact : 24^(6*m+1) = 3*(2^(6*m+1)*3^(2*m))^3 := by
      rw [show (24:ℕ) = 2^3*3 by decide, mul_pow, ← pow_mul]
      ring
    have e : 12*N = (2^(6*m+1)*3^(2*m))^3 := by omega
    rw [e] at p12
    exact no_odd_plus (atLeastSix (by omega) (by omega)) (by decide) (by decide) p12
  · rw [u] at h7
    omega
  · rw [u] at h7
    exact j_no_prime p18 (by decide : Nat.Prime 7) (by omega) (by omega)

lemma no35 {a b : ℕ} (ha : 1 ≤ a) (w : (36*(2^a*3^b)+1).primeFactors.card = 2) :
    (2^a*3^b)%5 ≠ 4 ∨ (2^a*3^b)%7 ≠ 6 := by
  by_contra! d
  have e : 36*(2^a*3^b) = 2^(a+2)*3^(b+2) := by ring
  rw [e] at w
  exact j_sunit_plus (by omega) (by omega) (by rw [← e]; omega) (by rw [← e]; omega) w

/-- If r is any odd common divisor bigger than one of the exponents
of C then both exponents equal r. The 24 branch is ruled out by the
prime conditions and the obstruction at 35. -/
theorem common_exponent {a b r : ℕ} (hr : Odd r) (hr2 : 2 ≤ r)
    (da : r ∣ a+2) (db : r ∣ b+2)
    (p12 : (12*(2^a*3^b)+1).Prime) (p18 : (18*(2^a*3^b)+1).Prime)
    (safe : (2^a*3^b)%5 ≠ 4 ∨ (2^a*3^b)%7 ≠ 6)
    (flag : ((2^a*3^b)%5 = 1 ∧ (36*(2^a*3^b)-1).primeFactors.card = 2) ∨
      ((2^a*3^b)%5 = 4 ∧ (36*(2^a*3^b)+1).primeFactors.card = 2)) :
    a+2 = r ∧ b+2 = r := by
  obtain ⟨s,hs⟩ := da
  obtain ⟨t,ht⟩ := db
  have spos : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  have tpos : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  have eq : 36*(2^a*3^b) = (2^s*3^t)^r := by
    rw [show 36*(2^a*3^b) = 2^(a+2)*3^(b+2) by ring,hs,ht]
    ring
  have res := center_base spos tpos hr hr2 (by
    dsimp only
    rw [← eq]
    rcases flag with ⟨v,w⟩|⟨v,w⟩
    · exact Or.inl ⟨by omega,w⟩
    · exact Or.inr ⟨by omega,w⟩)
  rcases res with small|bad
  · have low2 := Nat.pow_le_pow_right (by decide : 0 < 2) spos
    have low3 := Nat.pow_le_pow_right (by decide : 0 < 3) tpos
    have one : s = 1 := by
      by_contra! ne
      have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s)
      nlinarith
    have two : t = 1 := by
      by_contra! ne
      have hi := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ t)
      nlinarith
    rw [one,mul_one] at hs
    rw [two,mul_one] at ht
    exact ⟨hs,ht⟩
  · rw [bad] at eq
    exact (exclude24 hr hr2 eq p12 p18 safe).elim

lemma square_exclusion {a b : ℕ} (ea : a%2 = 0) (eb : b%2 = 0) (big : 33 ≤ 2^a*3^b)
    (ex : 2^a*3^b ≠ 64) (r : ℕ) (hr : r = 7 ∨ r = 13)
    (hd : r ∣ 36*(2^a*3^b)-1) (hm : (36*(2^a*3^b)-1).primeFactors.card = 2) : False := by
  have pr : r.Prime := by rcases hr with rfl|rfl <;> decide
  obtain ⟨s,hs⟩ : ∃ s, a = 2*s := ⟨a/2,by omega⟩
  obtain ⟨t,ht⟩ : ∃ t, b = 2*t := ⟨b/2,by omega⟩
  have eq : 36*(2^a*3^b) = (2^(s+1)*3^(t+1))^2 := by rw [hs,ht]; ring
  rw [eq] at hd hm
  have scale : 34 < 2^(s+1)*3^(t+1) := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    omega
  rcases j_sq (by omega) (by omega) pr hd hm with h|h|h|h|h
  · omega
  · omega
  · omega
  · rw [h.1] at eq
    omega
  · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a088983.R1.H1.R1.H2.R1.H2.lean#L316-L357 (via LTS Wiki)
/-- Neither 5 nor 7 divides 2^a*3^b. -/
theorem j_not5 (a b : ℕ) : ¬ 5 ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with q | q
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow q)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow q)
    omega

theorem j_not7 (a b : ℕ) : ¬ 7 ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with q | q
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      ((show Nat.Prime 7 by norm_num).dvd_of_dvd_pow q)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((show Nat.Prime 7 by norm_num).dvd_of_dvd_pow q)
    omega

/-- With 12N+1 and 18N+1 prime (N ≥ 33, 5 ∤ N), N is 1 or 4 mod 5. -/
theorem j_mod5 {N : ℕ} (h5 : ¬ 5 ∣ N) (big : 33 ≤ N) (p12 : (12 * N + 1).Prime)
    (p18 : (18 * N + 1).Prime) : N % 5 = 1 ∨ N % 5 = 4 := by
  have h : N % 5 = 1 ∨ N % 5 = 2 ∨ N % 5 = 3 ∨ N % 5 = 4 := by omega
  rcases h with h | h | h | h
  · left; exact h
  · exact (j_no_prime (r := 5) p12 (by norm_num) (by omega) (by omega)).elim
  · exact (j_no_prime (r := 5) p18 (by norm_num) (by omega) (by omega)).elim
  · right; exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/proofs/oeis-a088983.R1.H1.R1.H2.R1.H2.lean#L442-L451 (via LTS Wiki)
/-- N = 2^a*3^b is never divisible by 7, and the three primes 9N+1, 12N+1, 18N+1 leave
N = 1, 2 or 6 mod 7. -/
theorem j_mod7_h2 {N : ℕ} (h7 : ¬ 7 ∣ N) (big : 33 ≤ N) (p9 : (9 * N + 1).Prime)
    (p12 : (12 * N + 1).Prime) (p18 : (18 * N + 1).Prime) :
    N % 7 = 1 ∨ N % 7 = 2 ∨ N % 7 = 6 := by
  have h0 : N % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
  have h3 : N % 7 ≠ 3 := fun h => j_no_prime (r := 7) p9 (by norm_num) (by omega) (by omega)
  have h4 : N % 7 ≠ 4 := fun h => j_no_prime (r := 7) p12 (by norm_num) (by omega) (by omega)
  have h5 : N % 7 ≠ 5 := fun h => j_no_prime (r := 7) p18 (by norm_num) (by omega) (by omega)
  omega

lemma period12 (a b m : ℕ) (p2 : 2^12 ≡ 1 [MOD m]) (p3 : 3^12 ≡ 1 [MOD m]) :
    (2^a * 3^b) % m = (2^(a%12)*3^(b%12)) % m := by
  rw [Nat.mul_mod,j_pmod p2 a,j_pmod p3 b,← Nat.mul_mod]

set_option synthInstance.maxSize 4096 in
lemma first_table (i j : ℕ) (hi : i < 12) (hj : j < 12)
    (f : (2^i*3^j)%5 = 4)
    (s : (2^i*3^j)%7 = 1 ∨ (2^i*3^j)%7 = 2)
    (r1 : (2^i*3^j)%13 ≠ 10) (r2 : (2^i*3^j)%13 ≠ 1) (r3 : (2^i*3^j)%13 ≠ 5) :
    (i%4 = 0 ∧ j%4 = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 10 ∧ j = 4) ∨
    (i = 6 ∧ ((j = 0 ∧ (2^i*3^j)%7 = 1) ∨ (j = 8 ∧ (2^i*3^j)%13 = 4))) := by
  revert r3 r2 r1 s f
  revert hj
  revert j
  revert hi
  revert i
  decide +kernel

lemma adjacent {a b : ℕ} (different : a%2 = b%2)
    (p12 : (12*(2^a*3^b)+1).Prime) (p18 : (18*(2^a*3^b)+1).Prime) :
    (a+1).Coprime (b+2) ∧ (a+2).Coprime (b+1) := by
  constructor
  · apply prime_coprime (f := 1) (by omega) (by omega) (by decide)
    · simp only [Nat.odd_iff]; omega
    · rwa [show 2^(1*(a+1))*3^(1*(b+2)) = 18*(2^a*3^b) by ring]
  · apply prime_coprime (f := 1) (by omega) (by omega) (by decide)
    · simp only [Nat.odd_iff]; omega
    · rwa [show 2^(1*(a+2))*3^(1*(b+1)) = 12*(2^a*3^b) by ring]

theorem first_shape {a b : ℕ} (ha : 0 < a) (big : 33 ≤ 2^a*3^b)
    (p9 : (9*(2^a*3^b)+1).Prime) (p12 : (12*(2^a*3^b)+1).Prime)
    (p18 : (18*(2^a*3^b)+1).Prime) (plus : (36*(2^a*3^b)+1).primeFactors.card = 2) :
    a%12 = 6 ∧ (b%12 = 0 ∨ b%12 = 8) ∧ (2^a*3^b)%5 = 4 ∧
    (7 ∣ 36*(2^a*3^b)-1 ∨ 13 ∣ 36*(2^a*3^b)-1) := by
  have f : (2^a*3^b)%5 = 4 := by
    rcases j_mod5 (j_not5 a b) big p12 p18 with h|h
    · exact (j_no_prime p9 (by decide : Nat.Prime 5) (by omega) (by omega)).elim
    · exact h
  have safe := no35 ha plus
  have s : (2^a*3^b)%7 = 1 ∨ (2^a*3^b)%7 = 2 := by
    have := j_mod7_h2 (j_not7 a b) big p9 p12 p18
    omega
  have r1 : (2^a*3^b)%13 ≠ 10 := fun v =>
    j_no_prime p9 (by decide : Nat.Prime 13) (by omega) (by omega)
  have r2 : (2^a*3^b)%13 ≠ 1 := fun v =>
    j_no_prime p12 (by decide : Nat.Prime 13) (by omega) (by omega)
  have r3 : (2^a*3^b)%13 ≠ 5 := fun v =>
    j_no_prime p18 (by decide : Nat.Prime 13) (by omega) (by omega)
  have e5 := period12 a b 5 (by decide) (by decide)
  have e7 := period12 a b 7 (by decide) (by decide)
  have e13 := period12 a b 13 (by decide) (by decide)
  have row := first_table (a%12) (b%12) (by omega) (by omega)
    (e5 ▸ f) (by rwa [← e7]) (by rwa [← e13]) (by rwa [← e13]) (by rwa [← e13])
  rcases row with hit|hit|hit|⟨u,v⟩
  · exact (Sophie.sg_plus (by omega : a%4 = 0) (by omega) (by omega : b%4 = 2) plus).elim
  · have cop := (adjacent (by omega) p12 p18).1
    have d : 3 ∣ Nat.gcd (a+1) (b+2) := Nat.dvd_gcd (by omega) (by omega)
    rw [cop.gcd_eq_one] at d
    omega
  · have eq := common_exponent (by decide : Odd (3:ℕ)) (by decide)
      (by omega) (by omega) p12 p18 safe (Or.inr ⟨f,plus⟩)
    omega
  · refine ⟨u,by omega,f,?_⟩
    rcases v with ⟨_,v⟩|⟨_,v⟩
    · left; omega
    · right; omega

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
lemma last_table : ∀ i < 12, ∀ j < 12,
    ((2^i*3^j)%5 = 1 ∨ (2^i*3^j)%5 = 4) →
    ((2^i*3^j)%7 = 1 ∨ (2^i*3^j)%7 = 3 ∨ (2^i*3^j)%7 = 6) →
    (2^i*3^j)%13 ≠ 8 → (2^i*3^j)%13 ≠ 1 → (2^i*3^j)%13 ≠ 5 →
    (i%2 = 0 ∧ j%2 = 0 ∧ (2^i*3^j)%7 = 1) ∨
    (i%2 = 1 ∧ j%2 = 1 ∧ (((2^i*3^j)%5 = 4 ∧ (2^i*3^j)%7 = 6) ∨
      (i%3 = 1 ∧ j%3 = 1) ∨ (i%6 = 3 ∧ j%6 = 1) ∨ (i%6 = 5 ∧ j%6 = 3) ∨
      (i%6 = 5 ∧ i = j))) := by decide +kernel

theorem last_shape {a b : ℕ} (big : 33 ≤ 2^a*3^b) (ex : 2^a*3^b ≠ 64)
    (p17 : (18*(2^a*3^b)-1).Prime) (p12 : (12*(2^a*3^b)+1).Prime)
    (p18 : (18*(2^a*3^b)+1).Prime) (minus : (36*(2^a*3^b)-1).primeFactors.card = 2)
    (plus : (36*(2^a*3^b)+1).primeFactors.card = 2) :
    (a%6 = 3 ∧ b%6 = 1) ∨ (a%6 = 5 ∧ b%6 = 3) ∨
      (a%6 = 5 ∧ a%12 = b%12) := by
  have f := j_mod5 (j_not5 a b) big p12 p18
  have s : (2^a*3^b)%7 = 1 ∨ (2^a*3^b)%7 = 3 ∨ (2^a*3^b)%7 = 6 := by
    have h0 := j_not7 a b
    have h2 : (2^a*3^b)%7 ≠ 2 := fun v =>
      j_no_prime p17 (by decide : Nat.Prime 7) (by omega) (by omega)
    have h4 : (2^a*3^b)%7 ≠ 4 := fun v =>
      j_no_prime p12 (by decide : Nat.Prime 7) (by omega) (by omega)
    have h5 : (2^a*3^b)%7 ≠ 5 := fun v =>
      j_no_prime p18 (by decide : Nat.Prime 7) (by omega) (by omega)
    omega
  have r1 : (2^a*3^b)%13 ≠ 8 := fun v =>
    j_no_prime p17 (by decide : Nat.Prime 13) (by omega) (by omega)
  have r2 : (2^a*3^b)%13 ≠ 1 := fun v =>
    j_no_prime p12 (by decide : Nat.Prime 13) (by omega) (by omega)
  have r3 : (2^a*3^b)%13 ≠ 5 := fun v =>
    j_no_prime p18 (by decide : Nat.Prime 13) (by omega) (by omega)
  have e5 := period12 a b 5 (by decide) (by decide)
  have e7 := period12 a b 7 (by decide) (by decide)
  have e13 := period12 a b 13 (by decide) (by decide)
  have row := last_table (a%12) (by omega) (b%12) (by omega)
    (by rwa [← e5]) (by rwa [← e7]) (by rwa [← e13]) (by rwa [← e13]) (by rwa [← e13])
  rcases row with ⟨ea,eb,z⟩|⟨oa,ob,z⟩
  · exact (square_exclusion (by omega) (by omega) big ex 7 (Or.inl rfl) (by omega) minus).elim
  have safe := no35 (by omega : 1 ≤ a) plus
  rcases z with bad|bad|rest
  · omega
  · have same := common_exponent (by decide : Odd (3:ℕ)) (by decide)
      (by omega) (by omega) p12 p18 safe (f.imp (fun h => ⟨h,minus⟩) (fun h => ⟨h,plus⟩))
    rw [show a = 1 by omega,show b = 1 by omega] at big
    omega
  · omega

/-- A center in the first position is a square with coprime half
exponents. The same conclusion holds one place later. -/
theorem first_coprime {a b : ℕ} (ha : a%12 = 6) (hb : b%12 = 0 ∨ b%12 = 8)
    (f : (2^a*3^b)%5 = 4)
    (p9 : (9*(2^a*3^b)+1).Prime) (p12 : (12*(2^a*3^b)+1).Prime)
    (p18 : (18*(2^a*3^b)+1).Prime) (plus : (36*(2^a*3^b)+1).primeFactors.card = 2) :
    (a/2).Coprime (b/2+1) ∧ (a/2+1).Coprime (b/2+1) := by
  constructor
  · apply prime_coprime (f := 2) (by omega) (by omega) (by decide)
    · right; rw [Nat.odd_iff]; omega
    · rw [show 2*(a/2) = a by omega,show 2*(b/2+1) = b+2 by omega]
      rwa [show 2^a*3^(b+2) = 9*(2^a*3^b) by ring]
  let k := Nat.gcd (a/2+1) (b/2+1)
  have da : k ∣ a/2+1 := Nat.gcd_dvd_left _ _
  have db : k ∣ b/2+1 := Nat.gcd_dvd_right _ _
  have ok : Odd k := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro d
    have := d.trans db
    omega
  change k = 1
  by_contra ne
  have hi : 2 ≤ k := by have := ok.pos; omega
  have d : k ∣ a+2 := by rw [show a+2 = 2*(a/2+1) by omega]; exact da.mul_left _
  have e : k ∣ b+2 := by rw [show b+2 = 2*(b/2+1) by omega]; exact db.mul_left _
  have h := common_exponent ok hi d e p12 p18 (no35 (by omega) plus) (Or.inr ⟨f,plus⟩)
  have := Nat.odd_iff.mp ok
  omega

/-- In the third position the exponents are either coprime or equal
to the same prime, which must be 1 modulo 6. -/
theorem last_coprime {a b : ℕ}
    (shape : (a%6 = 3 ∧ b%6 = 1) ∨ (a%6 = 5 ∧ b%6 = 3) ∨
      (a%6 = 5 ∧ a%12 = b%12))
    (big : 33 ≤ 2^a*3^b)
    (p12 : (12*(2^a*3^b)+1).Prime) (p18 : (18*(2^a*3^b)+1).Prime)
    (minus : (36*(2^a*3^b)-1).primeFactors.card = 2)
    (plus : (36*(2^a*3^b)+1).primeFactors.card = 2) :
    (a+2).Coprime (b+2) ∨ (a = b ∧ (a+2).Prime ∧ a%6 = 5) := by
  by_cases h : (a+2).Coprime (b+2)
  · exact Or.inl h
  change Nat.gcd (a+2) (b+2) ≠ 1 at h
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd h
  have da := d.trans (Nat.gcd_dvd_left _ _)
  have db := d.trans (Nat.gcd_dvd_right _ _)
  have odd := hr.odd_of_ne_two (by rintro rfl; omega)
  have f := j_mod5 (j_not5 a b) big p12 p18
  obtain ⟨ha,hb⟩ := common_exponent odd hr.two_le da db p12 p18 (no35 (by omega) plus)
    (f.imp (fun v => ⟨v,minus⟩) (fun v => ⟨v,plus⟩))
  exact Or.inr ⟨by omega,ha.symm ▸ hr,by omega⟩

lemma size_lower {a b : ℕ} (bounds : 672 ≤ a ∨ 420 ≤ b) : 10^200 < 2^a*3^b := by
  have h2 : 0 < (2:ℕ) := by decide
  have h3 : 0 < (3:ℕ) := by decide
  rcases bounds with u | v
  · have cmp := Nat.mul_le_mul (Nat.pow_le_pow_right h2 u)
        (Nat.pow_le_pow_right h3 (Nat.zero_le b))
    exact lt_of_lt_of_le (by decide +kernel) cmp
  · have cmp := Nat.mul_le_mul (Nat.pow_le_pow_right h2 (Nat.zero_le a))
        (Nat.pow_le_pow_right h3 v)
    exact lt_of_lt_of_le (by decide +kernel) cmp

/- Exhaustion of the surviving residue classes. Each primality
assumption gives two tests. The gcd with a fixed number
is either one or the prime itself, and 2^(36N) takes a specified value modulo that prime.
The fixed number is the product of primes from 5 through 2503.
Only its value matters. All tests are checked by kernel reduction. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked_box {a b : ℕ} (first : Bool)
    (shape : if first then (a%12 = 6 ∧ (b%12 = 0 ∨ b%12 = 8)) else
      ((a%6 = 3 ∧ b%6 = 1) ∨ (a%6 = 5 ∧ b%6 = 3) ∨
      (a%6 = 5 ∧ a%12 = b%12)))
    (big : 33 ≤ 2^a*3^b) (ex : 2^a*3^b ≠ 64) (cross : a ≠ 23 ∨ b ≠ 3)
    (p12 : (12*(2^a*3^b)+1).Prime) (p18 : (18*(2^a*3^b)+1).Prime)
    (other : Nat.Prime (if first then 9*(2^a*3^b)+1 else 18*(2^a*3^b)-1)) :
    10^200 < 2^a*3^b := by
  let w : ℕ := 3315555964980199521457320177421710930295557356409076389696632902868545387273892600272035625477481823962013547278369881476637167257799441473987349243303943141261677020096110514609656942390819145839550912641733579936168033952517422996355504192077348695297585466752579530406915870954134930327648554475191390801439122875397969446562333152984110368687921168811320350170821978055131050139994278697275289091467526977922747415706036292650335393134966065496417843994256309136387809229070679969583632991064993895793132105020457230225235455958353258507649725320436138943656964619145284470497319280857675385189337442636803270703246673053428410366799578195731971381811002476473365196165091030649253411331767135872877345809110627915939786418380350856234216032905081806776988005366298186993125596598878817328434494043702544706581883106196550403581618086251749154442677845299696637256405934077434708581177966216540298542859553063448511339192893545617977362854934597874399685911269250983195962790958206819632932590084229264365926007164389174443046769453004261200444497957960685
  let test (p : ℕ) := Nat.gcd p w == 1 || Nat.gcd p w == p
  let step (p c x e : ℕ) := Nat.rec (motive := fun _ => ℕ) (x%p)
    (fun _ v => v^c%p) e
  let val (a b p : ℕ) := step p 3 (step p 2 (2^36) a) b % p
  let pass (a b : ℕ) (first : Bool) :=
    let N := 2^a * 3^b
    let r := 12*N + 1
    let s := 18*N + 1
    let t := if first then 9*N + 1 else 18*N - 1
    !(decide (N ≤ 10^200) && (N != 64) && (a != 23 || b != 3) &&
      test r && test s && test t &&
      (val a b r == 1) && (val a b s == 1) && (val a b t == if first then 1 else 16))
  let rows : List (ℕ × ℕ × Bool) := [(6,0,true),(6,8,true),(3,1,false),(3,7,false),(9,1,false),(9,7,false),
    (5,3,false),(5,9,false),(11,3,false),(11,9,false),(5,5,false),(11,11,false)]
  have cert : rows.all (fun r =>
      (List.range 56).all (fun u => (List.range 35).all
        (fun v => pass (12*u+r.1) (12*v+r.2.1) r.2.2))) = true := by
    decide +kernel
  by_contra! small
  have bound : a < 672 ∧ b < 420 := by
    have neg : ¬ (672 ≤ a ∨ 420 ≤ b) := fun h => small.not_gt (size_lower h)
    omega
  have inRows : (a%12,b%12,first) ∈ rows := by
    cases first
    · have mem : ∀ u v : Fin 12, let i : ℕ := u; let j : ℕ := v
          ((i%6=3 ∧ j%6=1) ∨ (i%6=5 ∧ j%6=3) ∨ (i%6=5 ∧ i=j)) →
          (i,j,false) ∈ rows := by decide +kernel
      apply mem ⟨a%12,by omega⟩ ⟨b%12,by omega⟩
      simp only [Bool.false_eq_true,↓reduceIte] at shape
      dsimp
      omega
    · have mem : ∀ u v : Fin 12, let i : ℕ := u; let j : ℕ := v
          i=6 ∧ (j=0 ∨ j=8) → (i,j,true) ∈ rows := by decide +kernel
      exact mem ⟨a%12,by omega⟩ ⟨b%12,by omega⟩ (by simpa using shape)
  have h := List.all_eq_true.mp cert _ inRows
  have hu := List.all_eq_true.mp h (a/12) (List.mem_range.mpr (by omega))
  have hv := List.all_eq_true.mp hu (b/12) (List.mem_range.mpr (by omega))
  change pass (12*(a/12)+a%12) (12*(b/12)+b%12) first = true at hv
  rw [Nat.div_add_mod,Nat.div_add_mod] at hv
  let N := 2^a*3^b
  have basic (p : ℕ) (prime : p.Prime) : test p = true := by
    simpa [test] using (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p w)
  have iter (p c x e : ℕ) : step p c x e ≡ x^(c^e) [MOD p] := by
    induction e with
    | zero => simpa [step] using Nat.mod_modEq x p
    | succ e ih =>
      change (step p c x e)^c % p ≡ _ [MOD p]
      rw [pow_succ c, pow_mul x]
      exact (Nat.mod_modEq _ _).trans (ih.pow c)
  have calc_val (p : ℕ) (pr : p.Prime) (large : 16 < p)
      (d r : ℕ) (eq : 36*N = (p-1)*d+r) (low : 2^r < p) : val a b p = 2^r := by
    have cp : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
    have ferm := (Nat.ModEq.pow_card_sub_one_eq_one pr cp).pow d
    have z : step p 3 (step p 2 (2^36) a) b ≡ 2^(36*N) [MOD p] := by
      have it := (iter p 3 (step p 2 (2^36) a) b).trans ((iter p 2 (2^36) a).pow (3^b))
      rwa [← pow_mul, ← pow_mul] at it
    rw [eq,pow_add,pow_mul] at z
    have fr := z.trans (ferm.mul_right (2^r))
    rw [one_pow,one_mul] at fr
    exact Eq.trans (show val a b p = 2^r % p from fr) (Nat.mod_eq_of_lt low)
  have vr : val a b (12*N+1) = 1 := calc_val _ p12 (by omega) 3 0
    (by omega) (by omega)
  have vs : val a b (18*N+1) = 1 := calc_val _ p18 (by omega) 2 0
    (by omega) (by omega)
  have vt : val a b (if first then 9*N+1 else 18*N-1) = if first then 1 else 16 := by
    cases first
    · exact calc_val _ other (by simp; omega) 2 4 (by simp; unfold N; omega)
        (by simp; omega)
    · exact calc_val _ other (by simp; omega) 4 0 (by simp; omega) (by simp)
  have off : (a != 23 || b != 3) = true := by simpa using cross
  have tr := basic _ p12
  have ts := basic _ p18
  have tt := basic _ other
  unfold N at vr vs vt
  have not64 : (2^a * 3^b != 64) = true := by simpa using ex
  simp only [pass,decide_eq_true small,not64,off,tr,ts,tt,vr,vs,vt,beq_self_eq_true,Bool.and_self,
    Bool.not_true,Bool.false_eq_true] at hv

/-- Position zero. The center is a square. -/
def H1 : Prop := ∀ a b : ℕ, 10^200 < 2^a*3^b →
    a%12 = 6 →
    (b%12 = 0 ∨ b%12 = 8) →
    (a+1).Coprime (b+2) →
    (a+2).Coprime (b+1) →
    (a/2).Coprime (b/2+1) →
    (a/2+1).Coprime (b/2+1) →
    (9*(2^a*3^b)+1).Prime →
    (12*(2^a*3^b)+1).Prime →
    (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)+1).primeFactors.card = 2 →
    (36*(2^a*3^b)+5).primeFactors.card ≠ 2

/-- Position two. The center is not a proper power. -/
def H2 : Prop := ∀ a b : ℕ, 10^200 < 2^a*3^b →
    ((a%6 = 3 ∧ b%6 = 1) ∨ (a%6 = 5 ∧ b%6 = 3) ∨
      (a%6 = 5 ∧ a%12 = b%12)) →
    (a+1).Coprime (b+2) →
    (a+2).Coprime (b+1) →
    (a+2).Coprime (b+2) →
    (18*(2^a*3^b)-1).Prime →
    (12*(2^a*3^b)+1).Prime →
    (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card = 2 →
    (36*(2^a*3^b)+1).primeFactors.card ≠ 2

/-- Position two. The center is 6 to a prime exponent. -/
def H3 : Prop := ∀ a : ℕ, 10^200 < 6^a →
    (a+2).Prime →
    a%6 = 5 →
    (18*(6^a)-1).Prime →
    (12*(6^a)+1).Prime →
    (18*(6^a)+1).Prime →
    (36*(6^a)-1).primeFactors.card = 2 →
    (36*(6^a)+1).primeFactors.card ≠ 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/oeis-a088983.R1.H1.R1.H2.R1.lean#L842-L913 (via LTS Wiki)
/- Every unlisted candidate with an early center has one of these shapes. -/
set_option maxHeartbeats 2000000 in
theorem profile {k t a b : ℕ} (ht : t < 3) (hc : k+t = 36*(2^a*3^b))
    (p18 : IsPrimePow (18*(2^a*3^b)+1)) (p12 : IsPrimePow (12*(2^a*3^b)+1))
    (absent : k ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ))
    (run : ∀ i < 6, i ≠ t → i ≠ t+2 → i ≠ t+3 → (k+i).primeFactors.card = 2) :
    10^200 < 2^a*3^b ∧
    ((t = 0 ∧ a%12 = 6 ∧
      (b%12 = 0 ∨ b%12 = 8) ∧
      (a+1).Coprime (b+2) ∧
      (a+2).Coprime (b+1) ∧
      (a/2).Coprime (b/2+1) ∧
      (a/2+1).Coprime (b/2+1) ∧
      (9*(2^a*3^b)+1).Prime ∧
      (12*(2^a*3^b)+1).Prime ∧
      (18*(2^a*3^b)+1).Prime ∧
      (36*(2^a*3^b)+1).primeFactors.card = 2 ∧
      (36*(2^a*3^b)+5).primeFactors.card = 2) ∨
     (t = 2 ∧ ((a%6 = 3 ∧ b%6 = 1) ∨ (a%6 = 5 ∧ b%6 = 3) ∨
      (a%6 = 5 ∧ a%12 = b%12)) ∧
      (a+1).Coprime (b+2) ∧
      (a+2).Coprime (b+1) ∧
      ((a+2).Coprime (b+2) ∨ (a = b ∧ (a+2).Prime ∧ a%6 = 5)) ∧
      (18*(2^a*3^b)-1).Prime ∧
      (12*(2^a*3^b)+1).Prime ∧
      (18*(2^a*3^b)+1).Prime ∧
      (36*(2^a*3^b)-1).primeFactors.card = 2 ∧
      (36*(2^a*3^b)+1).primeFactors.card = 2)) := by
  by_cases hsmall : 2^a*3^b < 33
  · have hk : k = 36*(2^a*3^b) - t := by omega
    subst k
    obtain ⟨i,u,x,y,z,v⟩ := small_N (small_values hsmall) ht absent
    exact (v (run i u x y z)).elim
  have big : 33 ≤ 2^a*3^b := by omega
  have q18 : (18*(2^a*3^b)+1).Prime := by
    have e : 18*(2^a*3^b)+1 = 2^(a+1)*3^(b+2)+1 := by ring
    rw [e] at p18 ⊢
    rcases pp_plus (by omega) (by omega) p18 with q | q | q | q
    · exact q
    all_goals omega
  have q12 : (12*(2^a*3^b)+1).Prime := by
    have e : 12*(2^a*3^b)+1 = 2^(a+2)*3^(b+1)+1 := by ring
    rw [e] at p12 ⊢
    rcases pp_plus (by omega) (by omega) p12 with q | q | q | q
    · exact q
    all_goals omega
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · -- t = 0: the center is k, the free positions are k+1, k+4, k+5
    have w1 := run 1 (by omega) (by omega) (by omega) (by omega)
    have w4 := run 4 (by omega) (by omega) (by omega) (by omega)
    have w5 := run 5 (by omega) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have eC : 36*(2^0*3^b) = 4*3^(b+2) := by ring
      rw [eC] at hc
      obtain ⟨_, n5⟩ := h4_holds b (by simpa using big)
        (by rw [show 2*3^(b+2)+1 = 18*(2^0*3^b)+1 by ring]; exact q18)
        (by rw [show 4*3^(b+1)+1 = 12*(2^0*3^b)+1 by ring]; exact q12)
        (card_eq (by omega) w1) (card_eq (by omega) w4)
      exact (clash (by omega) w5 n5).elim
    · have q9 := nine_prime ha big (card_eq (by omega) w4)
      have plus := card_eq (show k+1 = 36*(2^a*3^b)+1 by omega) w1
      have five := card_eq (show k+5 = 36*(2^a*3^b)+5 by omega) w5
      obtain ⟨x,y,f,_⟩ := first_shape ha big q9 q12 q18 plus
      obtain ⟨l,r⟩ := adjacent (by omega) q12 q18
      obtain ⟨u,v⟩ := first_coprime x y f q9 q12 q18 plus
      have ex : 2^a*3^b ≠ 64 := by
        intro he
        rw [he] at five
        exact (by decide +kernel : (36*64+5 : ℕ).primeFactors.card ≠ 2) five
      have bound := checked_box true (by simpa using And.intro x y) big ex (by omega) q12 q18 q9
      exact ⟨bound,Or.inl ⟨rfl,x,y,l,r,u,v,q9,q12,q18,plus,five⟩⟩
  · -- t = 1: the center is k+1, the free positions are k, k+2, k+5
    have w0 := run 0 (by omega) (by omega) (by omega) (by omega)
    have w2 := run 2 (by omega) (by omega) (by omega) (by omega)
    have w5 := run 5 (by omega) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have eC : 36*(2^0*3^b) = 4*3^(b+2) := by ring
      rw [eC] at hc
      obtain ⟨n0, _⟩ := h4_holds b (by simpa using big)
        (by rw [show 2*3^(b+2)+1 = 18*(2^0*3^b)+1 by ring]; exact q18)
        (by rw [show 4*3^(b+1)+1 = 12*(2^0*3^b)+1 by ring]; exact q12)
        (card_eq (by omega) w2) (card_eq (by omega) w5)
      exact (clash (by omega) w0 n0).elim
    · have q9 := nine_prime ha big (card_eq (by omega) w5)
      have h64 : 2^a*3^b ≠ 64 := by
        intro h64
        apply absent
        rw [show k = 2303 by omega]
        decide +kernel
      have minus := card_eq (show k+0 = 36*(2^a*3^b)-1 by omega) w0
      have plus := card_eq (show k+2 = 36*(2^a*3^b)+1 by omega) w2
      obtain ⟨x,y,_,d⟩ := first_shape ha big q9 q12 q18 plus
      exfalso
      rcases d with h | h
      · exact square_exclusion (by omega) (by omega) big h64 7 (Or.inl rfl) h minus
      · exact square_exclusion (by omega) (by omega) big h64 13 (Or.inr rfl) h minus
  · -- t = 2: the center is k+2, the free positions are k, k+1, k+3
    have w0 := run 0 (by omega) (by omega) (by omega) (by omega)
    have w1 := run 1 (by omega) (by omega) (by omega) (by omega)
    have w3 := run 3 (by omega) (by omega) (by omega) (by omega)
    have q17 := seventeen_prime big (card_eq (by omega) w0)
    have h64 : 2^a*3^b ≠ 64 := by
      intro h64
      apply absent
      rw [show k = 2302 by omega]
      decide +kernel
    have minus := card_eq (show k+1 = 36*(2^a*3^b)-1 by omega) w1
    have plus := card_eq (show k+3 = 36*(2^a*3^b)+1 by omega) w3
    have sh := last_shape big h64 q17 q12 q18 minus plus
    obtain ⟨l,r⟩ := adjacent (by omega) q12 q18
    have either := last_coprime sh big q12 q18 minus plus
    have cross : a ≠ 23 ∨ b ≠ 3 := by
      by_contra! z
      obtain ⟨rfl,rfl⟩ := z
      exact (by decide : ¬ ((23+2 : ℕ).Coprime (3+2) ∨
        (23 = 3 ∧ (23+2 : ℕ).Prime ∧ 23%6 = 5))) either
    have bound := checked_box false sh big h64 cross q12 q18 q17
    exact ⟨bound,Or.inr ⟨rfl,sh,l,r,either,q17,q12,q18,minus,plus⟩⟩

-- Credit: @DanielZagaynov for the center_form factorization argument, adapted to 36.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/oeis-a088983.R1.lean#L55-L71 (via LTS Wiki)
/-- No extra assumptions on the cofactors or exponents are needed for the size bound. -/
theorem early_center {k t : ℕ} (ht : t < 3) (d36 : 36 ∣ k+t)
    (run : ∀ i < 6, (k+i).primeFactors.card = 2) (absent : k ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ)) :
    36*10^200 < k ∧ (t = 0 ∨ t = 2) := by
  have hn : k+t≠0 := by
    intro he
    simpa [he] using run t (by omega)
  have d2 : 2∣k+t := (by decide : 2∣36).trans d36
  have d3 : 3∣k+t := (by decide : 3∣36).trans d36
  have p3 : Nat.Prime 3 := by decide
  have inside : ({2,3}:Finset ℕ) ⊆ (k+t).primeFactors :=
    Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨p3,d3,hn⟩))
  have equal := Finset.eq_of_subset_of_card_le inside (by rw [run t (by omega)]; decide)
  have v2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp ((by decide : 2^2 ∣ 36).trans d36)
  have v3 := (p3.pow_dvd_iff_le_factorization hn).mp ((by decide : 3^2 ∣ 36).trans d36)
  obtain ⟨a,ha⟩ : ∃a, (k+t).factorization 2=a+2 := ⟨_,(Nat.sub_add_cancel v2).symm⟩
  obtain ⟨b,hb⟩ : ∃b, (k+t).factorization 3=b+2 := ⟨_,(Nat.sub_add_cancel v3).symm⟩
  have center := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod,Nat.support_factorization,← equal,Finset.prod_pair (by decide : (2:ℕ)≠3),ha,hb] at center
  have eqc : k+t = 36*(2^a*3^b) := by rw [← center]; ring
  have p18 : IsPrimePow (18*(2^a*3^b)+1) :=
    cofactor (j := 1) Nat.prime_two (by decide) (by omega)
      (card_eq (by simp; omega) (run (t+2) (by omega)))
  have p12 : IsPrimePow (12*(2^a*3^b)+1) :=
    cofactor (j := 1) p3 (by decide) (by omega)
      (card_eq (by simp; omega) (run (t+3) (by omega)))
  obtain ⟨size,forms⟩ := profile ht eqc p18 p12 absent (fun i hi _ _ _ => run i hi)
  exact ⟨by omega, forms.imp And.left And.left⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088983_R1_H1_R1.H2 := by
  intro first primitive diagonal k t a b ht hc p18 p12 _ absent
  by_contra hno
  have run : ∀ i < 6, i ≠ t → i ≠ t+2 → i ≠ t+3 → (k+i).primeFactors.card = 2 := by
    intro i hi e1 e2 e3
    by_contra hne
    exact hno ⟨i, hi, e1, e2, e3, hne⟩
  obtain ⟨big,choices⟩ := profile ht hc p18 p12 absent run
  rcases choices with ⟨_,x,y,l,r,u,v,q9,q12,q18,one,five⟩ | ⟨_,sh,l,r,either,q17,q12,q18,m,p⟩
  · exact first a b big x y l r u v q9 q12 q18 one five
  rcases either with cp | ⟨rfl,pr,res⟩
  · exact primitive a b big sh l r cp q17 q12 q18 m p
  · have eq : (6:ℕ)^a = 2^a * 3^a := by rw [show (6:ℕ) = 2*3 by decide,mul_pow]
    rw [← eq] at big q17 q12 q18 m p
    exact diagonal a big pr res q17 q12 q18 m p

end OMA.R_oeis_a088983_R1_H1_R1_H2_R2

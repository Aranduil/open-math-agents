import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1_H2_R1

-- Reduction wp-erdos-mollin-walsh-conjecture.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step wp-erdos-mollin-walsh-conjecture.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
A composite exponent can absorb a simple prime of a proper subpower.
Choose the largest prime q of the exponent outside the base x. Modulo any new prime
dividing the q-th x-coordinate the Pell point has order 4q. The prime
therefore exceeds 2q and cannot occur just once. This leaves a square quotient or a quotient
with a nontrivial squarefree part whose cube divides it.

The base certificates below eliminate the fundamental solution search.
Eight further subpower certificates ensure q is at least 101.
-/

open Finset
open OMA.S_wp_erdos_mollin_walsh_conjecture (Powerful)
open OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2
  (index_divisible_of_powerful odd_pell_coordinates)

-- Uses the simple-prime lifting theorem of @pRizz in the imported reduction.
private theorem subpower_force {d : ℤ} (a : Pell.Solution₁ d) (ha : 0 < a.x)
    {n m : ℕ} (hm : m ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ (a^m).x.toNat)
    (hs : ¬p^2 ∣ (a^m).x.toNat) : m*p ∣ n := by
  obtain ⟨t, rfl⟩ := hm
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp ho).2
  rw [hj, pow_mul] at hh
  rw [hj]
  exact Nat.mul_dvd_mul_left m (index_divisible_of_powerful (a^m)
    (Pell.Solution₁.x_pow_pos ha m) hp hd hs j hh)

private theorem double_x {d : ℤ} (a : Pell.Solution₁ d) (k : ℕ) :
    (a^(2*k)).x = 2*(a^k).x^2-1 := by
  rw [two_mul, pow_add, Pell.Solution₁.x_mul]
  nlinarith only [(a^k).prop]

private theorem trace_pair {d : ℤ} (a : Pell.Solution₁ d) {i j : ℕ} (h : i ≤ j) :
    ((a^(j+i)).x - 1) * ((a^(j-i)).x - 1) = ((a^j).x - (a^i).x)^2 := by
  have he : (a^(j-i)).x = (a^j).x * (a^i).x - d * ((a^j).y * (a^i).y) := by
    have hr : a^j = a^(j-i) * a^i := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [hr, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    linear_combination -(a^(j-i)).x * (a^i).prop
  rw [he, pow_add, Pell.Solution₁.x_mul]
  linear_combination ((a^i).x^2 - 1) * (a^j).prop + d * (a^j).y^2 * (a^i).prop

-- The first positive index with x-coordinate 1 modulo r divides 4q. If it
-- divides 4 then the base x is zero or the coordinate at 2q is 1.
-- Both contradict the hypotheses. The trace pair identity now separates
-- all 2q+1 coordinates from index zero through index 2q.
set_option maxHeartbeats 1500000 in
private theorem rank_bound {d : ℤ} (a : Pell.Solution₁ d) {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hn : ¬(r:ℤ) ∣ a.x) (hz : (r:ℤ) ∣ (a^q).x) : 2*q < r := by
  let : Fact r.Prime := ⟨hr⟩
  let A := fun i : ℕ => ((a^i).x : ZMod r)
  have h0 : A 0 = 1 := by simp [A]
  have h1 : A 1 ≠ 0 := by
    simpa [A, ZMod.intCast_zmod_eq_zero_iff_dvd] using hn
  have hq0 : A q = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  have htwo : (2 : ZMod r) ≠ 0 := by
    have h : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 r).mp h
  have dbl (k : ℕ) : A (2*k) = 2*(A k)^2-1 := by
    simp [A, double_x]
  have hneg : A (2*q) = -1 := by rw [dbl, hq0]; ring
  have hbad : A (2*q) ≠ 1 := by
    rw [hneg]
    intro h
    apply htwo
    linear_combination -h
  have hfull : A (4*q) = 1 := by
    rw [show 4*q = 2*(2*q) by omega, dbl, hneg]
    ring
  have add (k : ℕ) (hk : A k = 1) (i : ℕ) : A (i+k) = A i := by
    have hy : (d : ZMod r) * ((a^k).y : ZMod r)^2 = 0 := by
      have h := congrArg (fun t : ℤ => (t : ZMod r)) (a^k).prop
      push_cast at h
      change ((a^k).x : ZMod r) = 1 at hk
      rw [hk] at h
      linear_combination -h
    have hyy : (d : ZMod r) * ((a^k).y : ZMod r) = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · rw [h, zero_mul]
      · rw [eq_zero_of_pow_eq_zero h, mul_zero]
    change ((a^k).x : ZMod r) = 1 at hk
    simp only [A, pow_add, Pell.Solution₁.x_mul, Int.cast_add, Int.cast_mul, hk]
    linear_combination ((a^i).y : ZMod r) * hyy
  have many (k : ℕ) (hk : A k = 1) (i t : ℕ) : A (i+k*t) = A i := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← add_assoc, add _ hk, ih]
  have mult (k : ℕ) (hk : A k = 1) (t : ℕ) (ht : k ∣ t) : A t = 1 := by
    obtain ⟨u, rfl⟩ := ht
    simpa [h0] using many k hk 0 u
  have notfour : A 4 ≠ 1 := by
    intro hh
    rw [show 4 = 2*2 by decide, dbl] at hh
    have hs : (A 2 - 1)*(A 2 + 1) = 0 := by
      apply mul_left_cancel₀ htwo
      linear_combination hh
    rcases mul_eq_zero.mp hs with h|h
    · exact hbad (mult 2 (sub_eq_zero.mp h) _ (dvd_mul_right _ _))
    · have hh2 := dbl 1
      rw [mul_one] at hh2
      have : 2 * A 1 ^ 2 = 0 := by linear_combination h - hh2
      exact (mul_ne_zero htwo (pow_ne_zero _ h1)) this
  have ex : ∃ k, 0 < k ∧ A k = 1 := ⟨4*q, by have := hq.pos; omega, hfull⟩
  let m := Nat.find ex
  have hm : 0 < m ∧ A m = 1 := Nat.find_spec ex
  have least (t : ℕ) (h : A t = 1) : m ∣ t := by
    have ht := many m hm.2 (t%m) (t/m)
    rw [Nat.mod_add_div, h] at ht
    apply Nat.dvd_of_mod_eq_zero
    by_contra hh
    exact (Nat.find_min ex (Nat.mod_lt t hm.1)) ⟨Nat.pos_of_ne_zero hh, ht.symm⟩
  have hqd : q ∣ m := by
    by_contra h
    have hcop := (hq.coprime_iff_not_dvd.mpr h).symm
    exact notfour (mult _ hm.2 4 (hcop.dvd_of_dvd_mul_right (least _ hfull)))
  have no (t : ℕ) (ht : 0 < t) (hb : t < 4*q) (h : A t = 1) : False := by
    have hd := least t h
    obtain ⟨b, he⟩ := hqd
    have hb' : b ∣ 4 := by
      have hl := least _ hfull
      rw [he, mul_comm 4] at hl
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hl
    have hne : b ≠ 4 := by
      have := Nat.le_of_dvd ht hd
      rintro rfl
      rw [he, mul_comm] at this
      omega
    have : b ∣ 2 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hb'
      revert hne hb'
      interval_cases b <;> decide
    exact hbad (mult _ hm.2 _ (by rw [he, mul_comm 2]; exact Nat.mul_dvd_mul_left _ this))
  have diff (i j : ℕ) (hij : i < j) (hj : j ≤ 2*q) (h : A i = A j) : False := by
    have ht := congrArg (fun z : ℤ => (z : ZMod r)) (trace_pair a hij.le)
    push_cast at ht
    change (A (j+i)-1)*(A (j-i)-1) = (A j-A i)^2 at ht
    rw [h, sub_self, zero_pow (by decide : 2 ≠ 0)] at ht
    rcases mul_eq_zero.mp ht with he|he
    · exact no _ (by omega : 0 < j+i) (by omega) (sub_eq_zero.mp he)
    · exact no _ (by omega : 0 < j-i) (by omega) (sub_eq_zero.mp he)
  have inj : Function.Injective (fun i : Fin (2*q+1) => A i.val) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (diff _ _ hl (by omega) h).elim
    · exact Fin.ext hl
    · exact (diff _ _ hl (by omega) h.symm).elim
  have := Fintype.card_le_of_injective _ inj
  simpa [ZMod.card] using this

-- Adapted from @Pixelstorm44, odd_coordinates in reductions/wp-erdos-mollin-walsh-conjecture.R1.lean
private theorem odd_mod {d : ℕ} (a : Pell.Solution₁ (d : ℤ)) (j : ℕ) :
    (((a ^ (2*j+1)).x : ℤ) : ZMod d) = a.x := by
  have hx := congrArg (fun t : ℤ => (t : ZMod d)) a.prop_x
  push_cast at hx
  simp at hx
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega, pow_succ, pow_succ]
    simp only [Pell.Solution₁.x_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero, ih]
    linear_combination (a.x : ZMod d) * hx

private theorem power_growth {d : ℕ} (a : Pell.Solution₁ (d : ℤ))
    (ha : Pell.IsFundamental a) (k : ℕ) : a.x ^ k ≤ (a ^ k).x := by
  have hx := ha.x_pos
  have hy := ha.2.1
  induction k with
  | zero => simp
  | succ k ih =>
    have hky : 0 ≤ (a^k).y := by
      cases k with
      | zero => simp
      | succ i => exact (Pell.Solution₁.y_pow_succ_pos hx hy i).le
    rw [pow_succ, pow_succ, Pell.Solution₁.x_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ih hx.le) (by positivity)

private theorem y_div {d : ℤ} (a : Pell.Solution₁ d) (k : ℕ) : a.y ∣ (a^k).y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

-- A candidate (X,Y) is a power of the fundamental solution. An even
-- exponent would force (X+1)/2 to be a square. For odd exponents at
-- least three, check only t = X mod d + i*d with t^3 ≤ X, t dividing X
-- and t^2-1 dividing X^2-1. The latter condition follows from y_div.
private theorem exact_x {d X Y s B : ℕ} (a : Pell.Solution₁ (d : ℤ))
    (ha : Pell.IsFundamental a)
    (he : X^2 = 1 + d*Y^2) (hX : 1 < X)
    (hs : 2*s^2 < X+1 ∧ X+1 < 2*(s+1)^2)
    (hB : X < (X%d + d*B)^3)
    (test : ∀ i : Fin B, let t := X%d + d*i.val
            1 < t → t ∣ X → t^2-1 ∣ X^2-1 → False) : a.x.toNat = X := by
  let b := Pell.Solution₁.mk (d := (d : ℤ)) X Y (by
    have h : (X:ℤ)^2 = 1 + d*(Y:ℤ)^2 := by exact_mod_cast he
    linarith)
  have bx : b.x = X := rfl
  have by' : b.y = Y := rfl
  obtain ⟨k, hk⟩ := ha.eq_pow_of_nonneg (by rw [bx]; omega : 0 < b.x)
    (by rw [by']; positivity)
  have kx : (a^k).x = X := hk ▸ bx
  have ky : (a^k).y = Y := hk ▸ by'
  have ho : Odd k := by
    by_contra h
    rw [Nat.odd_iff] at h
    have hk2 : k = 2 * (k / 2) := by omega
    have hx2 : (a^k).x = 2 * (a^(k/2)).x^2 - 1 := by
      conv => lhs; rw [hk2, two_mul, pow_add, Pell.Solution₁.x_mul]
      nlinarith only [(a^(k/2)).prop]
    let z := (a^(k/2)).x
    have hz : 0 < z := Pell.Solution₁.x_pow_pos ha.x_pos _
    have hlow : 2*(s:ℤ)^2 < (X:ℤ)+1 := by exact_mod_cast hs.1
    have hupp : (X:ℤ)+1 < 2*((s:ℤ)+1)^2 := by exact_mod_cast hs.2
    change (a^k).x = 2*z^2-1 at hx2
    rcases le_or_gt z (s:ℤ) with hl|hl
    · nlinarith
    · have : (s:ℤ)+1 ≤ z := by omega
      nlinarith
  obtain ⟨j, rfl⟩ := ho
  by_cases hj : j = 0
  · rw [hj] at kx
    simp only [mul_zero, zero_add, pow_one] at kx
    simp [kx]
  have hax := ha.1
  let t := a.x.toNat
  have ht : 1 < t := by dsimp [t]; omega
  have htz : (t : ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
  have h3 : t^3 ≤ X := by
    have hle := (pow_le_pow_right₀ hax.le (by omega : 3 ≤ 2*j+1)).trans
      (power_growth a ha (2*j+1))
    rw [kx, ← htz] at hle
    exact_mod_cast hle
  have hr : X%d = t%d := by
    have h := odd_mod a j
    rw [kx, ← htz] at h
    push_cast at h
    exact (ZMod.natCast_eq_natCast_iff' X t d).mp h
  have hrep : X%d + d*(t/d) = t := by rw [hr, Nat.mod_add_div]
  have hi : t/d < B := by
    by_contra! h
    have he' : X%d + d*B ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left d h) _).trans_eq hrep
    exact hB.not_ge ((Nat.pow_le_pow_left he' 3).trans h3)
  have hv := test ⟨t/d, hi⟩
  dsimp only at hv
  rw [hrep] at hv
  apply False.elim
  apply hv ht
  · obtain ⟨u, _, hu, _⟩ := odd_pell_coordinates a j
    have h : (t:ℤ) ∣ (X:ℤ) := by
      rw [htz, ← kx, hu]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
    exact_mod_cast h
  · have hY : a.y ∣ (Y:ℤ) := ky ▸ y_div a (2*j+1)
    have h : (t:ℤ)^2-1 ∣ (X:ℤ)^2-1 := by
      rw [htz, ← kx, show a.x^2-1 = d*a.y^2 by linarith only [a.prop],
        show (a^(2*j+1)).x^2-1 = d*(a^(2*j+1)).y^2 by linarith only [(a^(2*j+1)).prop], ky]
      exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hY 2)
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_one (R := ℤ),
      ← Nat.cast_sub (by nlinarith : 1 ≤ t^2), ← Nat.cast_sub (by nlinarith : 1 ≤ X^2)] at h
    exact_mod_cast h

private theorem cheb {d : ℤ} (a : Pell.Solution₁ d) (k : ℕ) :
    (Polynomial.Chebyshev.T ℤ (k:ℤ)).eval a.x = (a^k).x := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih ih' =>
    rw [show ((k+2:ℕ):ℤ) = (k:ℤ)+2 by push_cast; rfl, Polynomial.Chebyshev.T_add_two]
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by push_cast; rfl]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ih, ih']
    rw [pow_succ a (k+1), pow_succ a k]
    simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    linear_combination (a^k).x * a.prop

private theorem odd_trace {d : ℤ} (a : Pell.Solution₁ d) (k : ℕ) :
    (a^(2*k+1)).x = 2*(a^k).x*(a^(k+1)).x - a.x := by
  rw [show 2*k+1 = k+(k+1) by omega, pow_add, pow_succ]
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -a.x * (a^k).prop

private theorem lifted {d : ℤ} (a : Pell.Solution₁ d) (ha : 0 < a.x)
    {n m r : ℕ} (ho : Odd n) (hh : Powerful (a^n).x.toNat) (hm : m ∣ n)
    (hr : r.Prime) (hv : r ∣ (a^m).x.toNat ∧ ¬r^2 ∣ (a^m).x.toNat) : r ∣ n :=
  dvd_trans (dvd_mul_left r m) (subpower_force a ha hm ho hh hr hv.1 hv.2)

private theorem twice {d : ℤ} {a : Pell.Solution₁ d} {m : ℕ} {x : ℤ}
    (h : (a^m).x = x) : (a^(2*m)).x = 2*x^2-1 := by rw [double_x, h]

private theorem next_twice {d : ℤ} {a : Pell.Solution₁ d} {m : ℕ} {x y z : ℤ}
    (h : (a^m).x = x) (h' : (a^(m+1)).x = y) (h₀ : a.x = z) :
    (a^(2*m+1)).x = 2*x*y-z := by rw [odd_trace, h, h', h₀]

-- Small addition chains certify a simple prime at a forced subindex.
private theorem force319 {n : ℕ} (a : Pell.Solution₁ ((319:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 12901780)
    (hm : 55 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 661 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 661)
  have hx' : a.x = 12901780 := by omega
  have h1 : (a^(1:ℕ)).x = 12901780 := by rwa [pow_one]
  have h2 := twice h1
  have h3 := next_twice h1 h2 hx'
  have h6 := twice h3
  have h4 := twice h2
  have h7 := next_twice h3 h4 hx'
  have h13 := next_twice h6 h7 hx'
  have h14 := twice h7
  have h27 := next_twice h13 h14 hx'
  have h28 := twice h14
  have h55 := next_twice h27 h28 hx'
  rw [show (a^55).x = _ from h55]
  decide +kernel

private theorem force335 {n : ℕ} (a : Pell.Solution₁ ((335:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 604)
    (hm : 67 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 269 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 269)
  have hx' : a.x = 604 := by omega
  have h1 : (a^(1:ℕ)).x = 604 := by rwa [pow_one]
  have h2 := twice h1
  have h4 := twice h2
  have h8 := twice h4
  have h16 := twice h8
  have h3 := next_twice h1 h2 hx'
  have h5 := next_twice h2 h3 hx'
  have h9 := next_twice h4 h5 hx'
  have h17 := next_twice h8 h9 hx'
  have h33 := next_twice h16 h17 hx'
  have h34 := twice h17
  have h67 := next_twice h33 h34 hx'
  rw [show (a^67).x = _ from h67]
  decide +kernel

private theorem force391 {n : ℕ} (a : Pell.Solution₁ ((391:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 7338680)
    (hm : 23 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 367 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 367)
  have hx' : a.x = 7338680 := by omega
  have h1 : (a^(1:ℕ)).x = 7338680 := by rwa [pow_one]
  have h2 := twice h1
  have h3 := next_twice h1 h2 hx'
  have h5 := next_twice h2 h3 hx'
  have h6 := twice h3
  have h11 := next_twice h5 h6 hx'
  have h12 := twice h6
  have h23 := next_twice h11 h12 hx'
  rw [show (a^23).x = _ from h23]
  decide +kernel

private theorem force399 {n : ℕ} (a : Pell.Solution₁ ((399:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 20)
    (hm : 3 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 1597 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 1597)
  have hx' : a.x = 20 := by omega
  have h1 : (a^(1:ℕ)).x = 20 := by rwa [pow_one]
  have h2 := twice h1
  have h3 := next_twice h1 h2 hx'
  rw [show (a^3).x = _ from h3]
  decide +kernel

private theorem force415 {n : ℕ} (a : Pell.Solution₁ ((415:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 18412804)
    (hm : 5 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 941 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 941)
  have hx' : a.x = 18412804 := by omega
  have h1 : (a^(1:ℕ)).x = 18412804 := by rwa [pow_one]
  have h2 := twice h1
  have h3 := next_twice h1 h2 hx'
  have h5 := next_twice h2 h3 hx'
  rw [show (a^5).x = _ from h5]
  decide +kernel

private theorem force511 {n : ℕ} (a : Pell.Solution₁ ((511:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 4188548960)
    (hm : 73 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 6133 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 6133)
  have hx' : a.x = 4188548960 := by omega
  have h1 : (a^(1:ℕ)).x = 4188548960 := by rwa [pow_one]
  have h2 := twice h1
  have h4 := twice h2
  have h3 := next_twice h1 h2 hx'
  have h5 := next_twice h2 h3 hx'
  have h9 := next_twice h4 h5 hx'
  have h18 := twice h9
  have h36 := twice h18
  have h10 := twice h5
  have h19 := next_twice h9 h10 hx'
  have h37 := next_twice h18 h19 hx'
  have h73 := next_twice h36 h37 hx'
  rw [show (a^73).x = _ from h73]
  decide +kernel

private theorem force527 {n : ℕ} (a : Pell.Solution₁ ((527:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 528)
    (hm : 17 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 3877 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 3877)
  have hx' : a.x = 528 := by omega
  have h1 : (a^(1:ℕ)).x = 528 := by rwa [pow_one]
  have h2 := twice h1
  have h4 := twice h2
  have h8 := twice h4
  have h3 := next_twice h1 h2 hx'
  have h5 := next_twice h2 h3 hx'
  have h9 := next_twice h4 h5 hx'
  have h17 := next_twice h8 h9 hx'
  rw [show (a^17).x = _ from h17]
  decide +kernel

private theorem force551 {n : ℕ} (a : Pell.Solution₁ ((551:ℕ) : ℤ))
    (ha : 0 < a.x) (hx : a.x.toNat = 8380)
    (hm : 29 ∣ n) (ho : Odd n) (hh : Powerful (a^n).x.toNat) : 233 ∣ n := by
  apply lifted a ha ho hh hm (by norm_num : Nat.Prime 233)
  have hx' : a.x = 8380 := by omega
  have h1 : (a^(1:ℕ)).x = 8380 := by rwa [pow_one]
  have h2 := twice h1
  have h3 := next_twice h1 h2 hx'
  have h4 := twice h2
  have h7 := next_twice h3 h4 hx'
  have h14 := twice h7
  have h8 := twice h4
  have h15 := next_twice h7 h8 hx'
  have h29 := next_twice h14 h15 hx'
  rw [show (a^29).x = _ from h29]
  decide +kernel

private theorem exact_xy {d X Y s B : ℕ} (a : Pell.Solution₁ (d : ℤ))
    (ha : Pell.IsFundamental a) (hd : 0 < d)
    (he : X^2 = 1 + d*Y^2) (hX : 1 < X)
    (hs : 2*s^2 < X+1 ∧ X+1 < 2*(s+1)^2)
    (hB : X < (X%d + d*B)^3)
    (test : ∀ i : Fin B, let t := X%d + d*i.val
            1 < t → t ∣ X → t^2-1 ∣ X^2-1 → False) : a.x.toNat = X ∧ a.y.natAbs = Y := by
  have hx := exact_x a ha he hX hs hB test
  refine ⟨hx, ?_⟩
  have hx' : a.x = (X:ℤ) := by have := ha.x_pos; omega
  have he' : (X:ℤ)^2 = 1 + d*(Y:ℤ)^2 := by exact_mod_cast he
  have hp := a.prop
  rw [hx'] at hp
  have hy : a.y^2 = (Y:ℤ)^2 := by
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega)
    linarith only [hp, he']
  have := ha.2.1
  have : a.y = (Y:ℤ) := by nlinarith
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private theorem bases {d n : ℕ} (hl : 300 < d) (hu : d ≤ 600)
    (hs : Squarefree d) (hm : d%8 = 7)
    (a : Pell.Solution₁ (d : ℤ)) (ha : Pell.IsFundamental a)
    (hnp : ¬Powerful a.x.toNat) (hn : d / d.gcd a.y.natAbs ∣ n)
    (h4 : (4:ℤ) ∣ (a^n).x) (ho : Odd n) (hh : Powerful (a^n).x.toNat) :
    a.x.toNat ∈ ([2524, 16883880, 12901780, 604, 360,
       19019995568, 18768, 7338680, 20, 18412804,
       151560720, 440, 148, 247512720456368, 2989440,
       51906073840568, 24648, 4188548960, 14851876, 528,
       1618804, 8380, 165676, 24686379794520] : List ℕ) ∧ 4 ∣ a.x.toNat ∧
      ∃ b : ℕ, 101 ≤ b ∧ b.Prime ∧ b ∣ n ∧ ¬b ∣ a.x.toNat := by
  have hyodd : ¬2 ∣ a.y.natAbs := by
    intro h
    have hy : (2:ℤ) ∣ (a^n).y :=
      dvd_trans (Int.dvd_natAbs.mp (by exact_mod_cast h)) (y_div a n)
    have hx : (2:ℤ) ∣ (a^n).x := by omega
    have h1 : (2:ℤ) ∣ 1 := by
      rw [← (a^n).prop]
      exact dvd_sub (hx.trans (dvd_pow_self _ (by decide)))
        (dvd_mul_of_dvd_right (hy.trans (dvd_pow_self _ (by decide))) _)
    omega
  have ht : d = 303 ∨ d = 311 ∨ d = 319 ∨ d = 327 ∨ d = 335 ∨ d = 343 ∨ d = 351 ∨
      d = 359 ∨ d = 367 ∨ d = 375 ∨ d = 383 ∨ d = 391 ∨ d = 399 ∨ d = 407 ∨
      d = 415 ∨ d = 423 ∨ d = 431 ∨ d = 439 ∨ d = 447 ∨ d = 455 ∨ d = 463 ∨
      d = 471 ∨ d = 479 ∨ d = 487 ∨ d = 495 ∨ d = 503 ∨ d = 511 ∨ d = 519 ∨
      d = 527 ∨ d = 535 ∨ d = 543 ∨ d = 551 ∨ d = 559 ∨ d = 567 ∨ d = 575 ∨
      d = 583 ∨ d = 591 ∨ d = 599 := by omega
  rcases ht with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨hx, hy⟩ := exact_xy (X := 2524) (Y := 145) (s := 35) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 101, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 16883880) (Y := 957397) (s := 2905) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 311, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 12901780) (Y := 722361) (s := 2539) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm5 : 5 ∣ n := by
      have h := subpower_force a ha.x_pos (one_dvd n) ho hh (by decide : Nat.Prime 5)
        (by rw [pow_one, hx]; decide) (by rw [pow_one, hx]; decide)
      simpa only [one_mul] using h
    have hm' : 55 ∣ n := (by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd hm5
      (dvd_trans (by decide) hn)
    exact ⟨by decide +kernel, by decide, 661, by decide, by norm_num,
      force319 a ha.x_pos hx hm' ho hh, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 217) (Y := 12) (s := 10) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact (hyodd (by rw [hy]; decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 604) (Y := 33) (s := 17) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 67 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 269, by decide, by norm_num,
      force335 a ha.x_pos hx hm' ho hh, by decide⟩
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 360) (Y := 19) (s := 13) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 359, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 19019995568) (Y := 992835687) (s := 97519) (B := 8)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 367, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 18768) (Y := 959) (s := 96) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 383, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 7338680) (Y := 371133) (s := 1915) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 23 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 367, by decide, by norm_num,
      force391 a ha.x_pos hx hm' ho hh, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 20) (Y := 1) (s := 3) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 3 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 1597, by decide, by norm_num,
      force399 a ha.x_pos hx hm' ho hh, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 2663) (Y := 132) (s := 36) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact (hyodd (by rw [hy]; decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 18412804) (Y := 903849) (s := 3034) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 5 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 941, by decide, by norm_num,
      force415 a ha.x_pos hx hm' ho hh, by decide⟩
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 151560720) (Y := 7300423) (s := 8705) (B := 2)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 431, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 440) (Y := 21) (s := 14) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 439, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 148) (Y := 7) (s := 8) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 149, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 64) (Y := 3) (s := 5) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exfalso
    apply hnp
    rw [hx]
    intro p hp
    have hp2 : p = 2 := by
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [show 64 = (2:ℕ)^6 by decide] at hd
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow hd)
    rw [hp2]
    decide
  · obtain ⟨hx, hy⟩ := exact_xy (X := 247512720456368) (Y := 11502891625161) (s := 11124583) (B := 136)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 463, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 7838695) (Y := 361188) (s := 1979) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact (hyodd (by rw [hy]; decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 2989440) (Y := 136591) (s := 1222) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 479, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 51906073840568) (Y := 2352088722477) (s := 5094412) (B := 77)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 487, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 24648) (Y := 1099) (s := 111) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 503, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 4188548960) (Y := 185290497) (s := 45763) (B := 4)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 73 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 6133, by decide, by norm_num,
      force511 a ha.x_pos hx hm' ho hh, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 14851876) (Y := 651925) (s := 2725) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 173, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 528) (Y := 23) (s := 16) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 17 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 3877, by decide, by norm_num,
      force527 a ha.x_pos hx hm' ho hh, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 1618804) (Y := 69987) (s := 899) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 107, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 669337) (Y := 28724) (s := 578) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact (hyodd (by rw [hy]; decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 8380) (Y := 357) (s := 64) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    have hm' : 29 ∣ n := dvd_trans (by decide) hn
    exact ⟨by decide +kernel, by decide, 233, by decide, by norm_num,
      force551 a ha.x_pos hx hm' ho hh, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 506568295) (Y := 21425556) (s := 15914) (B := 1)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact (hyodd (by rw [hy]; decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 8429543) (Y := 349116) (s := 2052) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact (hyodd (by rw [hy]; decide)).elim
  · obtain ⟨hx, hy⟩ := exact_xy (X := 165676) (Y := 6815) (s := 287) (B := 0)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 197, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩
  · obtain ⟨hx, hy⟩ := exact_xy (X := 24686379794520) (Y := 1008658133851) (s := 3513287) (B := 49)
      a ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    rw [hx]
    rw [hy] at hn
    exact ⟨by decide +kernel, by decide, 599, by decide, by norm_num,
      dvd_trans (by decide) hn, by decide⟩

private theorem pick_prime {n X b : ℕ} (hn : Odd n)
    (hb : b.Prime) (hbn : b ∣ n) (hbX : ¬b ∣ X) :
    ∃ q : ℕ, b ≤ q ∧ q.Prime ∧ q ∣ n ∧ ¬q ∣ X ∧
      ∀ r : ℕ, r.Prime → r ∣ n → ¬r ∣ X → r ≤ q := by
  let S := n.primeFactors.filter (fun p => ¬ p ∣ X)
  have hn0 : n ≠ 0 := by rw [Nat.odd_iff] at hn; omega
  have h : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ∣ n ∧ ¬p ∣ X := by
    intro p
    simp [S, Nat.mem_primeFactors, hn0, and_assoc]
  have hm := (h b).mpr ⟨hb, hbn, hbX⟩
  have hne : S.Nonempty := ⟨b, hm⟩
  obtain ⟨hp, hd, hx⟩ := (h _).mp (S.max'_mem hne)
  exact ⟨S.max' hne, S.le_max' _ hm, hp, hd, hx, fun r hr hrn hrx =>
    S.le_max' _ ((h r).mpr ⟨hr, hrn, hrx⟩)⟩

private theorem quotient {d : ℤ} (a : Pell.Solution₁ d) (ha : 0 < a.x)
    {q : ℕ} (ho : Odd q) (hp : q.Prime) (hx : ¬q ∣ a.x.toNat) :
    ∃ R : ℕ, 0 < R ∧ (a^q).x.toNat = a.x.toNat * R ∧
      a.x.toNat.Coprime R ∧ ∃ u : ℤ,
      (R : ℤ) = (-1)^(q/2) * (q:ℤ) + a.x^2 * u := by
  obtain ⟨j, rfl⟩ := ho
  obtain ⟨u, _, hu, _⟩ := odd_pell_coordinates a j
  let v := (-1:ℤ)^j * (2*(j:ℤ)+1) + a.x^2 * u
  have he : (a^(2*j+1)).x = a.x * v := by rw [hu]; dsimp [v]; ring
  have hpos := Pell.Solution₁.x_pow_pos ha (2*j+1)
  have hv : 0 < v := pos_of_mul_pos_right (he ▸ hpos) ha.le
  have hnat : (a^(2*j+1)).x.toNat = a.x.toNat * v.toNat := by
    rw [he, Int.toNat_mul ha.le hv.le]
  refine ⟨v.toNat, by omega, hnat, ?_, u, ?_⟩
  · apply Nat.coprime_of_dvd'
    intro p hpr hpx hpv
    have hm : (p:ℤ) ∣ a.x := by
      rw [← Int.toNat_of_nonneg ha.le]
      exact_mod_cast hpx
    have hn : (p:ℤ) ∣ v := by
      rw [← Int.toNat_of_nonneg hv.le]
      exact_mod_cast hpv
    have h := dvd_sub hn (dvd_mul_of_dvd_left (hm.trans (dvd_pow_self a.x (by decide : 2 ≠ 0))) u)
    dsimp only [v] at h
    rw [add_sub_cancel_right] at h
    have hpi := Nat.prime_iff_prime_int.mp hpr
    have hno : ¬(p:ℤ) ∣ (-1:ℤ)^j :=
      fun hh => hpi.not_dvd_one (Int.dvd_neg.mp (hpi.dvd_of_dvd_pow hh))
    have hd : p ∣ 2*j+1 := by exact_mod_cast (hpi.dvd_or_dvd h).resolve_left hno
    exact (hx ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hd ▸ hpx)).elim
  · rw [Int.toNat_of_nonneg hv.le, show (2*j+1)/2 = j by omega]
    push_cast
    rfl

private theorem pell_residual {d : ℤ} (a : Pell.Solution₁ d) (ha : 0 < a.x)
    (heven : 2 ∣ a.x.toNat) {n q R : ℕ} (hn : Odd n)
    (hh : Powerful (a^n).x.toNat) (hp : q.Prime) (hd : q ∣ n)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ n → ¬r ∣ a.x.toNat → r ≤ q)
    (hR : (a^q).x.toNat = a.x.toNat * R) (hc : a.x.toNat.Coprime R) :
    ∀ r : ℕ, r.Prime → r ∣ R → 2*q < r ∧ r^2 ∣ R := by
  intro r hr hrR
  have hnx : ¬r ∣ a.x.toNat := (hr.coprime_iff_not_dvd.mp
    (hc.symm.of_dvd_left hrR))
  have hnd : ¬(r:ℤ) ∣ a.x := by
    rw [← Int.toNat_of_nonneg ha.le]
    exact_mod_cast hnx
  have hrq : r ∣ (a^q).x.toNat := hR.symm ▸ dvd_mul_of_dvd_right hrR _
  have hrq' : (r:ℤ) ∣ (a^q).x := by
    rw [← Int.toNat_of_nonneg (Pell.Solution₁.x_pow_pos ha _).le]
    exact_mod_cast hrq
  have bound := rank_bound a hp hr (by rintro rfl; exact hnx heven) hnd hrq'
  refine ⟨bound, ?_⟩
  have hsq : r^2 ∣ (a^q).x.toNat := by
    by_contra h
    have hdiv := subpower_force a ha hd hn hh hr hrq h
    have := hmax r hr (dvd_trans (dvd_mul_left r q) hdiv) hnx
    omega
  rw [hR] at hsq
  exact ((hc.symm.of_dvd_left hrR).pow_left 2).dvd_of_dvd_mul_left hsq

-- The squarefree part divides the square root of the square part.
-- Divisibility argument adapted from @Pixelstorm44, kernel_dvd in
-- reductions/wp-erdos-mollin-walsh-conjecture.R1.lean.
private theorem split_quotient {q R : ℕ} (hR : 0 < R)
    (h : ∀ r : ℕ, r.Prime → r ∣ R → 2*q < r ∧ r^2 ∣ R) :
    ∃ c z : ℕ, 0 < c ∧ 0 < z ∧ Squarefree c ∧ R = c^3*z^2 ∧
      ∀ r : ℕ, r.Prime → r ∣ c*z → 2*q < r := by
  obtain ⟨c, v, hc, hv, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hR
  have hcv : c ∣ v := by
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hv.ne']
    intro p hp
    obtain ⟨pr, hpc, _⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, hv.ne'⟩
    by_contra hno
    have hr := (h p pr (he ▸ dvd_mul_of_dvd_right hpc (v^2))).2
    rw [← he] at hr
    have hb := ((pr.coprime_iff_not_dvd.mpr hno).pow 2 2).dvd_of_dvd_mul_left hr
    exact Nat.squarefree_iff_prime_squarefree.mp hs p pr (by simpa [sq] using hb)
  obtain ⟨z, rfl⟩ := hcv
  have hz : 0 < z := Nat.pos_of_ne_zero (right_ne_zero_of_mul hv.ne')
  refine ⟨c, z, hc, hz, hs, by rw [← he]; ring, ?_⟩
  intro r hr hd
  apply (h r hr _).1
  rw [← he]
  exact dvd_mul_of_dvd_left (hd.trans (dvd_pow_self _ (by decide))) _

private theorem square_mod {x q z : ℕ} (hx : 4 ∣ x) (ho : Odd q)
    (he : ∃ u : ℤ, (z:ℤ)^2 = (-1)^(q/2) * (q:ℤ) + (x:ℤ)^2 * u) :
    q % 8 = 1 ∨ q % 8 = 7 := by
  obtain ⟨u, hu⟩ := he
  have hs : (z:ℤ)^2 % 8 = 0 ∨ (z:ℤ)^2 % 8 = 1 ∨ (z:ℤ)^2 % 8 = 4 := by
    rw [sq, Int.mul_emod]
    have ht : (0:ℤ) ≤ (z:ℤ)%8 := by omega
    have ht' : (z:ℤ)%8 < 8 := by omega
    generalize (z:ℤ)%8 = t at *
    interval_cases t <;> decide
  obtain ⟨t, ht⟩ := hx
  rw [ht, Nat.cast_mul, Nat.cast_ofNat, show (4*(t:ℤ))^2 * u = 16*(t^2*u) by ring] at hu
  rw [Nat.odd_iff] at ho
  have hsgn : (-1:ℤ)^(q/2) = 1 ∨ (-1:ℤ)^(q/2) = -1 := by
    rcases Nat.even_or_odd (q/2) with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rcases hsgn with h|h
  · rw [h, one_mul] at hu
    omega
  · rw [h, neg_one_mul] at hu
    omega

private theorem cofactor_data {d : ℕ} (a : Pell.Solution₁ (d : ℤ))
    (ha : Pell.IsFundamental a) {q R : ℕ}
    (he : (a^q).x.toNat = a.x.toNat * R) :
    a.x.toNat^q ≤ a.x.toNat * R ∧
    (∃ t : ℕ, (a.x.toNat*R)^2 = 1 + (a.x.toNat^2-1)*t^2) ∧
    (Polynomial.Chebyshev.T ℤ (q:ℤ)).eval (a.x.toNat:ℤ) = (a.x.toNat:ℤ)*R := by
  have hax := ha.1
  have ht := Int.toNat_of_nonneg ha.x_pos.le
  have hq := Int.toNat_of_nonneg (Pell.Solution₁.x_pow_pos ha.x_pos q).le
  have hmul : (a^q).x = (a.x.toNat:ℤ)*R := by
    rw [← hq, he, Nat.cast_mul]
  refine ⟨?_, ?_, by rw [ht, cheb, hmul, ht]⟩
  · have h := power_growth a ha q
    rw [hmul, ← ht] at h
    exact_mod_cast h
  · obtain ⟨t, h⟩ := y_div a q
    refine ⟨t.natAbs, ?_⟩
    apply Int.natCast_inj.mp
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by have : 1 < a.x.toNat := by omega
                       nlinarith : 1 ≤ a.x.toNat^2), Nat.cast_pow,
      Nat.cast_one, Nat.cast_pow, Int.natCast_natAbs, sq_abs, ← hmul, ht]
    have h' := (a^q).prop
    rw [h] at h'
    linear_combination h' - t^2 * a.prop

/-- Prime index, square quotient. -/
def H1 : Prop :=
  ∀ x : ℕ, x ∈ ([2524, 16883880, 12901780, 604, 360,
       19019995568, 18768, 7338680, 20, 18412804,
       151560720, 440, 148, 247512720456368, 2989440,
       51906073840568, 24648, 4188548960, 14851876, 528,
       1618804, 8380, 165676, 24686379794520] : List ℕ) →
    ∀ q : ℕ, q.Prime → 101 ≤ q → ¬q ∣ x → (q%8 = 1 ∨ q%8 = 7) →
      ∀ z : ℕ, 0 < z → (∀ r : ℕ, r.Prime → r ∣ z → 2*q < r) →
        x^q ≤ x*z^2 →
        (∃ t : ℕ, (x*z^2)^2 = 1 + (x^2-1)*t^2) →
        (∃ u : ℤ, (z:ℤ)^2 = (-1)^(q/2) * (q:ℤ) + (x:ℤ)^2*u) →
        (Polynomial.Chebyshev.T ℤ (q:ℤ)).eval (x:ℤ) ≠ (x:ℤ)*z^2

/-- Prime index, nontrivial squarefree part of the quotient. -/
def H2 : Prop :=
  ∀ x : ℕ, x ∈ ([2524, 16883880, 12901780, 604, 360,
       19019995568, 18768, 7338680, 20, 18412804,
       151560720, 440, 148, 247512720456368, 2989440,
       51906073840568, 24648, 4188548960, 14851876, 528,
       1618804, 8380, 165676, 24686379794520] : List ℕ) →
    ∀ q : ℕ, q.Prime → 101 ≤ q → ¬q ∣ x →
      ∀ c z : ℕ, 2*q < c → Squarefree c → 0 < z →
        (∀ r : ℕ, r.Prime → r ∣ c*z → 2*q < r) →
        x^q ≤ x*(c^3*z^2) →
        (∃ t : ℕ, (x*(c^3*z^2))^2 = 1 + (x^2-1)*t^2) →
        (∃ u : ℤ, (c:ℤ)^3*z^2 = (-1)^(q/2) * (q:ℤ) + (x:ℤ)^2*u) →
        (Polynomial.Chebyshev.T ℤ (q:ℤ)).eval (x:ℤ) ≠ (x:ℤ)*(c^3*z^2)

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro hsq hcube d hl hu hs hm a ha hnp j _ hidx h4 hh
  have ho : Odd (2*j+1) := ⟨j, rfl⟩
  have hd := dvd_trans (dvd_mul_left (d / d.gcd a.y.natAbs) _) hidx
  obtain ⟨hx, hfour, b, hb, hbp, hbn, hbx⟩ := bases hl hu hs hm a ha hnp hd h4 ho hh
  obtain ⟨q, hbq, hp, hqn, hqx, hmax⟩ := pick_prime ho hbp hbn hbx
  have hq := hb.trans hbq
  have hodd : Odd q := by
    obtain ⟨k, hk⟩ := hqn
    exact (Nat.odd_mul.mp (hk ▸ ho : Odd (q*k))).1
  obtain ⟨R, hpos, he, hc, u, hv⟩ := quotient a ha.x_pos hodd hp hqx
  have hres := pell_residual a ha.x_pos (dvd_trans (by decide : 2 ∣ 4) hfour)
    ho hh hp hqn hmax he hc
  obtain ⟨c, z, hcpos, hz, hsf, hr, hrp⟩ := split_quotient hpos hres
  obtain ⟨hg, hdi, hev⟩ := cofactor_data a ha he
  rw [hr] at hg hdi hev hv
  push_cast at hev hv
  rw [← Int.toNat_of_nonneg ha.x_pos.le] at hv
  by_cases h1 : c = 1
  · subst c
    simp only [Nat.cast_one, one_pow, one_mul] at hrp hg hdi hev hv
    have hmod := square_mod hfour (z := z) hodd ⟨u, hv⟩
    exact hsq _ hx q hp hq hqx hmod z hz hrp hg hdi ⟨u,hv⟩ hev
  · obtain ⟨r, hpr, hrc⟩ := Nat.exists_prime_and_dvd h1
    have hsize := (hrp r hpr (dvd_mul_of_dvd_left hrc z)).trans_le (Nat.le_of_dvd hcpos hrc)
    exact hcube _ hx q hp hq hqx c z hsize hsf hz hrp hg hdi ⟨u,hv⟩ hev

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2_H2_R1_H2_R1_H1_R1


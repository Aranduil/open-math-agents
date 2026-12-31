import OMAReductions.R_mo_144208_R1_H4_R1_H1_R1
import Mathlib

-- Reduction mo-144208.R1.H4.R1.H1.R1.H2.R1 of step mo-144208.R1.H4.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_144208_R1_H4_R1_H1_R1_H2_R1

open Finset
open OMA.R_mo_144208_R1_H4_R1

-- We use even_blocks from the parent by @vikrant1998, along with the
-- reflection, block, and elementary bound lemmas in its imports.
-- Write S_d(n) for the sum of d-th powers from 1 to n.
-- First locate a counterexample relative to a multiple of three, retaining
-- the leading unit on both sides. Next compare at a power of two dividing
-- n-1. Finally bound the interval in which the two sides can cross.
open PowerSumModThree

namespace SumsAtThree

-- Cubing in the induction step retains one extra factor of three
-- in the Taylor remainder for each factor of three in the exponent.
lemma lift_cubic (q x : ℤ) (r d : ℕ) (hq : 3 ∣ q)
    (hd : 0 < d) (h : 3 ^ r ∣ d) :
    (3 : ℤ) ^ r * q ^ 2 ∣ (x + q) ^ d - x ^ (d - 1) * q * d - x ^ d := by
  induction r generalizing d with
  | zero => simpa using sq_dvd_add_pow_sub_sub q x d
  | succ r ih =>
    rw [pow_succ'] at h
    obtain ⟨u, hu⟩ := h
    let m := 3 ^ r * u
    have he : d = 3 * m := by dsimp [m]; rw [hu, mul_assoc]
    have hm : 0 < m := by omega
    obtain ⟨z,hz⟩ := ih m hm (dvd_mul_right _ _)
    have H : (3 : ℤ)^r ∣ (m : ℤ) := by
      exact_mod_cast (show 3^r ∣ m from dvd_mul_right _ _)
    obtain ⟨v,hv⟩ := H
    let w := x ^ (m-1) * v + q * z
    have hl : (x+q)^m = x^m + 3^r * q * w := by
      unfold w
      rw [hv] at hz
      linear_combination hz
    have hw : 3 ∣ (3 : ℤ) ^ r * q := dvd_mul_of_dvd_right hq _
    obtain ⟨k,hk⟩ := hw
    rw [he, show 3 * m - 1 = m + m + (m-1) by omega, pow_add x (m+m), pow_add x m m,
      mul_comm 3 m, pow_mul (x+q) m 3, pow_mul x m 3, hl]
    push_cast
    rw [hv, pow_succ]
    refine ⟨(x^m)^2 * z + x^m * 3^r * w^2 + 3^r * k * w^3, ?_⟩
    have hw' : w = x^(m-1)*v + q*z := rfl
    linear_combination (3 * (x^m)^2 * (3:ℤ)^r * q) *
      hw' + ((3:ℤ)^r)^2 * q^2 * w^3 * hk

lemma pair_lift (q c r : ℕ) (hq : 3 ∣ q) (hc : Odd c) (hr : 3^r ∣ c) :
    (3 : ℤ)^r * (q : ℤ)^2 ∣ 2 * ∑ k ∈ range (q+1), (k : ℤ)^c -
      c * q * ∑ k ∈ range (q+1), (k : ℤ)^(c-1) := by
  have h (k : ℕ) : (3 : ℤ)^r * (q : ℤ)^2 ∣
      ((q : ℤ) - k)^c + (k : ℤ)^c - c * q * (k : ℤ)^(c-1) := by
    have H := lift_cubic q (-(k:ℤ)) r c (by exact_mod_cast hq) (Odd.pos hc) hr
    rw [hc.neg_pow, (Nat.Odd.sub_odd hc odd_one).neg_pow] at H
    convert H using 1
    ring
  have hs := Finset.dvd_sum (s := range (q+1)) (fun k _ => h k)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, reflect_sum q c, ← two_mul] at hs
  exact hs

lemma high_power (q c r : ℕ) (hq : 3 ∣ q) (hc : 3 ≤ c) (hr : 3^r ∣ c) :
    (3 : ℤ)^r * (q : ℤ)^2 ∣ (q : ℤ)^c := by
  have h : r + 2 ≤ c := by
    have he := Nat.le_of_dvd (by omega : 0 < c) hr
    by_cases h0 : r = 0
    · omega
    have aux : ∀ k : ℕ, k+1+2 ≤ 3^(k+1) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    exact le_trans (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using aux (r-1)) he
  have hq' : (3:ℤ) ∣ q := by exact_mod_cast hq
  exact (mul_dvd_mul (pow_dvd_pow_of_dvd hq' r) (dvd_refl _)).trans
    (by rw [← pow_add]; exact pow_dvd_pow _ h)

lemma fixed_unit (k : ℕ) (A u : ℤ) (h : (3:ℤ)^(k+1) ∣ A - 3^k * u) :
    ∃ z : ℤ, A = 3^k * z ∧ 3 ∣ z - u := by
  rw [pow_succ] at h
  obtain ⟨x,hx⟩ := h
  exact ⟨u+3*x, by linear_combination hx, x, by ring⟩

lemma eq_unit (k l : ℕ) (u v : ℤ) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v)
    (h : (3:ℤ)^k*u = 3^l*v) : k = l ∧ u = v := by
  have aux (i j : ℕ) (x y : ℤ) (hx : ¬ 3 ∣ x)
      (he : (3:ℤ)^i*x = 3^j*y) : j ≤ i := by
    by_contra! hg
    have hd : (3:ℤ)^(i+1) ∣ (3:ℤ)^i*x :=
      he.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 hg) _
    rw [pow_succ] at hd
    exact hx ((mul_dvd_mul_iff_left (by positivity : (3:ℤ)^i ≠ 0)).mp hd)
  obtain rfl := le_antisymm (aux _ _ _ _ hv h.symm) (aux _ _ _ _ hu h)
  exact ⟨rfl, mul_left_cancel₀ (by positivity : (3:ℤ)^k ≠ 0) h⟩

lemma even_edges (q n a t u : ℕ) (e : ℤ) (hq : q = 3^(t+1)*u)
    (ha : Even a) (ha0 : a ≠ 0)
    (he : (n = q ∧ e = 0) ∨ (n+1 = q ∧ e = 0) ∨
      (n = q+1 ∧ e = 1) ∨ (n+2 = q ∧ e = -1)) :
    (3:ℤ)^(t+1) ∣ (∑ k ∈ range (n+1), (k:ℤ)^a) - e + 3^t*u := by
  have h : (3:ℤ)^(t+1) ∣ (∑ k ∈ range q, (k:ℤ)^a) + 3^t*u := by
    rw [hq, mul_comm ((3:ℤ)^t)]
    exact even_blocks t a u ha ha0
  have hd : (3:ℤ)^(t+1) ∣ (q:ℤ) := by rw [hq]; push_cast; exact dvd_mul_right _ _
  have hp := hd.trans (dvd_pow_self _ ha0)
  have hs (x : ℤ) : (3:ℤ)^(t+1) ∣ (x+q)^a - x^a := by
    exact hd.trans (show (q:ℤ) ∣ (x+q)^a-x^a from
      by simpa using sub_dvd_pow_sub_pow (x+q) x a)
  rcases he with ⟨rfl,rfl⟩ | ⟨hn,rfl⟩ | ⟨hn,rfl⟩ | ⟨hn,rfl⟩
  · rw [sum_range_succ]
    apply dvd_of_eq _ _ _ (dvd_add h hp)
    ring
  · rw [hn, sub_zero]; exact h
  · have hx := hs 1
    rw [one_pow] at hx
    rw [hn, sum_range_succ, sum_range_succ, Nat.cast_add, Nat.cast_one, add_comm (q:ℤ) 1]
    apply dvd_of_eq _ _ _ (dvd_add (dvd_add h hp) hx)
    ring
  · have hx := hs (-1)
    rw [ha.neg_pow, one_pow, ← hn, Nat.cast_add, Nat.cast_ofNat,
      show (-1:ℤ) + (n+2) = n+1 by ring] at hx
    rw [← hn, show n+2 = n+1+1 by omega, sum_range_succ, Nat.cast_add, Nat.cast_one] at h
    apply dvd_of_eq _ _ _ (dvd_sub h hx)
    ring

-- For q = 3^(t+1) u we use n = q, q-1, q+1 or q-2.
-- In the two shifted cases e encodes the sign of the added unit.
lemma odd_edges (q n c t u r v : ℕ) (e : ℤ) (hq : q = 3^(t+1)*u)
    (hc : Odd c) (hc3 : 3 ≤ c) (hcv : c = 3^r * v)
    (he : (n = q ∧ e = 0) ∨ (n+1 = q ∧ e = 0) ∨
      (n = q+1 ∧ e = 1) ∨ (n+2 = q ∧ e = -1)) :
    (3:ℤ)^r * (3^(t+1))^2 ∣
      2 * ((∑ k ∈ range (n+1), (k:ℤ)^c) - e^2) -
        c * q * (2*e - 3^t*u) := by
  have hq3 : 3 ∣ q := by rw [hq, pow_succ', mul_assoc]; exact dvd_mul_right _ _
  have hrc : 3^r ∣ c := ⟨v,hcv⟩
  have hqa : (3:ℤ)^(t+1) ∣ q := by rw [hq]; push_cast; exact dvd_mul_right _ _
  have hca : (3:ℤ)^r ∣ c := by exact_mod_cast hrc
  have hm := mul_dvd_mul (dvd_refl ((3:ℤ)^r)) (pow_dvd_pow_of_dvd hqa 2)
  have hp := hm.trans (pair_lift q c r hq3 hc hrc)
  have hx := hm.trans (high_power q c r hq3 hc3 hrc)
  have hb := even_edges q q (c-1) t u 0 hq (Nat.Odd.sub_odd hc odd_one)
    (by omega) (Or.inl ⟨rfl,rfl⟩)
  rw [sub_zero] at hb
  have hy := mul_dvd_mul hca (mul_dvd_mul hqa hb)
  rw [← sq] at hy
  have hz := dvd_add hp hy
  rcases he with ⟨hn,rfl⟩ | ⟨hn,rfl⟩ | ⟨hn,rfl⟩ | ⟨hn,rfl⟩
  · rw [hn]; apply dvd_of_eq _ _ _ hz; ring
  · rw [hn]
    rw [sum_range_succ] at hz
    apply dvd_of_eq _ _ _ (dvd_sub hz (dvd_mul_of_dvd_right hx 2)); ring
  · have hw := hm.trans (lift_cubic q 1 r c (by exact_mod_cast hq3) (by omega) hrc)
    rw [one_pow, one_pow] at hw
    rw [hn, sum_range_succ, Nat.cast_add, Nat.cast_one, add_comm (q:ℤ) 1]
    apply dvd_of_eq _ _ _ (dvd_add hz (dvd_mul_of_dvd_right hw 2)); ring
  · have hw := hm.trans (lift_cubic q (-1) r c (by exact_mod_cast hq3) (by omega) hrc)
    rw [(Nat.Odd.sub_odd hc odd_one).neg_pow, hc.neg_pow, one_pow, one_pow] at hw
    have hh : (∑ k ∈ range (q+1), (k:ℤ)^c) = (∑ k ∈ range (n+1), (k:ℤ)^c) +
        ((-1 : ℤ) + q)^c + (q:ℤ)^c := by
      rw [sum_range_succ, ← hn, show n+2 = n+1+1 by omega, sum_range_succ]
      push_cast
      ring
    rw [hh] at hz
    apply dvd_of_eq _ _ _ (dvd_sub hz (dvd_mul_of_dvd_right (dvd_add hw hx) 2)); ring

lemma compare_units (k l : ℕ) (X u v : ℤ) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v)
    (hk : (3:ℤ)^(k+1) ∣ X - 3^k*u) (hl : (3:ℤ)^(l+1) ∣ X - 3^l*v) :
    k = l ∧ 3 ∣ u - v := by
  obtain ⟨x,hx,hxu⟩ := fixed_unit k X u hk
  obtain ⟨y,hy,hyv⟩ := fixed_unit l X v hl
  obtain ⟨hkl,hxy⟩ := eq_unit k l x y (by omega) (by omega) (hx.symm.trans hy)
  exact ⟨hkl, by omega⟩

lemma cancel_two (k : ℕ) (X : ℤ) (h : (3:ℤ)^k ∣ 2 * X) :
    (3:ℤ)^k ∣ X := by
  obtain ⟨y,hy⟩ := (show Odd (3:ℤ) by decide).pow (n := k)
  apply dvd_of_eq _ _ _ (dvd_sub (dvd_mul_right ((3:ℤ)^k) X) (dvd_mul_of_dvd_left h y))
  rw [hy]; ring

lemma raise_unit (k b s w : ℕ) (X F : ℤ) (hk : 0 < k)
    (hb : 0 < b) (hw : b = 3^s*w)
    (hx : (3:ℤ)^(k+1) ∣ 2*(X-1) + 3^k*F) :
    (3:ℤ)^(s+k+1) ∣ 2*(X^b-1) - 3^(s+k)*(-(w:ℤ)*F) := by
  have hX : (3:ℤ)^k ∣ X-1 := by
    apply cancel_two
    exact (dvd_add_left (dvd_mul_right _ _)).mp
      ((pow_dvd_pow _ (by omega : k ≤ k+1)).trans hx)
  have h3 : (3:ℤ) ∣ X-1 := (pow_dvd_pow 3 (by omega : 1 ≤ k)).trans hX
  have h := lift_cubic (X-1) 1 s b h3 hb ⟨w,hw⟩
  rw [show 1+(X-1) = X by ring, one_pow, one_pow, one_mul] at h
  have hD : (3:ℤ)^(s+k+1) ∣ (3:ℤ)^s * (X-1)^2 := by
    rw [add_assoc, pow_add]
    apply mul_dvd_mul (dvd_refl _)
    exact (pow_dvd_pow 3 (show k+1 ≤ k*2 by omega)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hX 2)
  have hL : (3:ℤ)^(s+k+1) ∣ ↑b * (2*(X-1) + 3^k*F) := by
    rw [add_assoc, pow_add]
    exact mul_dvd_mul (by exact_mod_cast (show 3^s ∣ b from ⟨w,hw⟩)) hx
  apply dvd_of_eq _ _ _ (dvd_add (dvd_mul_of_dvd_right (hD.trans h) 2) hL)
  rw [hw, pow_add]
  push_cast
  ring

lemma unit_mul {x y : ℤ} (hx : ¬ 3 ∣ x) (hy : ¬ 3 ∣ y) : ¬ 3 ∣ x*y :=
  fun h => (Int.prime_three.dvd_or_dvd h).elim hx hy

lemma eq_shift (k t r b s v w : ℕ) (F X C : ℤ)
    (hf : ¬ 3 ∣ F) (hv : ¬ 3 ∣ v) (hw : ¬ 3 ∣ w) (hk : 0 < k)
    (hb : 0 < b) (hbw : b = 3^s*w)
    (hx : (3:ℤ)^(k+1) ∣ 2*(X-1) + 3^k*F)
    (hc : (3:ℤ)^(r+t+1+1) ∣ 2*(C-1) - 3^(r+t+1)*(v*F))
    (he : X^b = C) : s+k = r+t+1 ∧ 3 ∣ w+v := by
  have h := raise_unit k b s w X F hk hb hbw hx
  rw [he] at h
  have hw' : ¬ (3:ℤ) ∣ -(w:ℤ) := by rw [dvd_neg]; exact_mod_cast hw
  have hv' : ¬ (3:ℤ) ∣ (v:ℤ) := by exact_mod_cast hv
  obtain ⟨h1,h2⟩ := compare_units _ _ _ _ _ (unit_mul hw' hf) (unit_mul hv' hf) h hc
  rw [← sub_mul] at h2
  have h3 := (Int.prime_three.dvd_or_dvd h2).resolve_right hf
  exact ⟨h1,by omega⟩

lemma square_unit (x : ℤ) (hx : ¬3 ∣ x) : 3 ∣ x^2 - 1 := by
  rw [show x^2 - 1 = (x-1)*(x+1) by ring]
  rcases (show 3 ∣ x-1 ∨ 3 ∣ x+1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _

lemma even_unit (x : ℤ) (hx : ¬3 ∣ x) (b : ℕ) (hb : Even b) : 3 ∣ x^b - 1 := by
  obtain ⟨l,hl⟩ := hb
  rw [hl, ← two_mul, pow_mul]
  simpa using (square_unit x hx).trans (sub_dvd_pow_sub_pow (x^2) 1 l)

lemma center_even (t r b u v : ℕ) (A : ℤ)
    (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v) (hb : Even b)
    (ha : (3:ℤ)^(t+1) ∣ A + 3^t*u)
    (hc : (3:ℤ)^(r+2*t+1+1) ∣ 2*A^b + 3^(r+2*t+1)*(v*(u:ℤ)^2)) :
    t*b = r+2*t+1 ∧ v % 3 = 1 := by
  have hu' : ¬ (3:ℤ) ∣ u := by exact_mod_cast hu
  have hv' : ¬ (3:ℤ) ∣ v := by exact_mod_cast hv
  obtain ⟨z,hz,hzu⟩ := fixed_unit t A (-(u:ℤ)) (by simpa using ha)
  have hnz : ¬ 3 ∣ z := by omega
  have hL : (3:ℤ)^(t*b+1) ∣ 2*A^b - 3^(t*b)*2 := by
    rw [hz, mul_pow, pow_succ, pow_mul]
    apply dvd_of_eq _ _ _ (mul_dvd_mul (dvd_refl (((3:ℤ)^t)^b))
      (dvd_mul_of_dvd_left (even_unit z hnz b hb) 2))
    ring
  have hvu : ¬ (3:ℤ) ∣ -((v:ℤ)*u^2) := by
    rw [dvd_neg]; exact unit_mul hv' (fun h => hu' (Int.prime_three.dvd_of_dvd_pow h))
  obtain ⟨he,h3⟩ := compare_units (t*b) (r+2*t+1) (2*A^b) 2 _
    (by decide) hvu hL (by simpa using hc)
  have h4 := dvd_mul_of_dvd_right (square_unit u hu') (v:ℤ)
  have h5 : (3:ℤ) ∣ 2+(v:ℤ) := by apply dvd_of_eq _ _ _ (dvd_sub h3 h4); ring
  exact ⟨he,by omega⟩

lemma get_edge (n : ℕ) (hn : 5 ≤ n) :
    ∃ (q t u : ℕ) (e : ℤ), q = 3^(t+1)*u ∧ ¬ 3 ∣ u ∧
    ((n = q ∧ e = 0) ∨ (n+1 = q ∧ e = 0) ∨
      (n = q+1 ∧ e = 1) ∨ (n+2 = q ∧ e = -1)) ∧
    (e = 0 ∨ 0 < t ∨ e = 1 ∧ u%3 = 1) := by
  let q := if n%3 = 0 then n else if n%3 = 2 then n+1 else
    if n%9 = 7 then n+2 else n-1
  have P : n = q ∨ n+1 = q ∨ (n = q+1 ∧ (q%9=0 ∨ q%9=3)) ∨
      (n+2 = q ∧ q%9=0) := by
    dsimp [q]
    split_ifs <;> omega
  have h3 : 3 ∣ q := by dsimp [q]; split_ifs <;> omega
  have hq0 : q ≠ 0 := by omega
  obtain ⟨t,u,hu,hq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 3 (by decide)
  cases t with
  | zero => simp only [pow_zero,one_mul] at hq; omega
  | succ t =>
    have h : t=0 → q=3*u := by intro ht; simp [hq,ht]
    rcases P with h1|h1|⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨q,t,u,0,hq,hu,Or.inl ⟨h1,rfl⟩,Or.inl rfl⟩
    · exact ⟨q,t,u,0,hq,hu,Or.inr (Or.inl ⟨h1,rfl⟩),Or.inl rfl⟩
    · exact ⟨q,t,u,1,hq,hu,Or.inr (Or.inr (Or.inl ⟨h1,rfl⟩)),by by_cases ht : t=0 <;> [specialize h ht; skip] <;> omega⟩
    · exact ⟨q,t,u,-1,hq,hu,Or.inr (Or.inr (Or.inr ⟨h1,rfl⟩)),by by_cases ht : t=0 <;> [specialize h ht; skip] <;> omega⟩

lemma center_linear (b c r t u v : ℕ) (A : ℤ)
    (hb : 4 ≤ b) (hc : c+2 ≤ b+b) (hc0 : 0 < c) (hcv : c = 3^r*v)
    (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v) (ha : (3:ℤ)^(t+1) ∣ 2*A)
    (h : (3:ℤ)^(r+2*t+1+1) ∣ 2*A^b + 3^(r+2*t+1)*(v*(u:ℤ)^2)) :
    False := by
  have hg (d : ℕ) (hd : 4 ≤ d) : d+d < 3^(d-1) := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [show d+1-1 = d-1+1 by omega, pow_succ]
      omega
  have hrc := Nat.le_of_dvd hc0 (show 3^r ∣ c from ⟨v,hcv⟩)
  have hr : r < b-1 := by
    by_contra! h'
    exact (not_le_of_gt (hg b hb)) ((Nat.pow_le_pow_right (by decide : 0<3) h').trans (by omega))
  have hle : r+2*t+1+1 ≤ (t+1)*b := by
    have hr' : r+2 ≤ b := by omega
    nlinarith
  have hd : (3:ℤ)^(r+2*t+1+1) ∣ A^b :=
    (pow_dvd_pow 3 hle).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd (cancel_two _ _ ha) b)
  have h' := (dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp h
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(r+2*t+1) ≠ 0)] at h'
  have hu' : ¬ (3:ℤ) ∣ u := by exact_mod_cast hu
  have hv' : ¬ (3:ℤ) ∣ v := by exact_mod_cast hv
  exact unit_mul hv' (fun h => hu' (Int.prime_three.dvd_of_dvd_pow h)) h'

lemma shifted_linear (q n t u : ℕ) (e A : ℤ) (hq : q = 3^(t+1)*u)
    (h : 2*A = (n:ℤ)*(n+1)) (he : (n = q+1 ∧ e=1) ∨ (n+2 = q ∧ e= -1)) :
    (3:ℤ)^(t+2+1) ∣ 2*(A-1) + 3^(t+2)*((u:ℤ)*(2*e - 3^t*u)) := by
  have hh : 2*(A-1) = q*((q:ℤ)+3*e) := by
    rw [mul_sub, h]
    rcases he with ⟨h1,rfl⟩ | ⟨h1,rfl⟩
    · rw [h1]; push_cast; ring
    · rw [← h1]; push_cast; ring
  rw [hh,hq]
  push_cast
  refine ⟨(u:ℤ)*e, ?_⟩
  ring

lemma shifted_even (t u : ℕ) (e A : ℤ) (ht : 0 < t) (he : e^2 = 1)
    (ha : (3:ℤ)^(t+1) ∣ A - e + 3^t*u) :
    (3:ℤ)^(t+1) ∣ 2*(e*A-1) + 3^t*((u:ℤ)*(2*e - 3^t*u)) := by
  have hh : (3:ℤ)^(t+1) ∣ (3^t)^2 := by
    rw [← pow_mul]; exact pow_dvd_pow 3 (by omega)
  apply dvd_of_eq _ _ _ (dvd_sub (dvd_mul_of_dvd_left ha (2*e))
    (dvd_mul_of_dvd_left hh ((u:ℤ)^2)))
  linear_combination -2 * he

lemma shifted_unit (t u : ℕ) (e : ℤ) (hu : ¬3 ∣ u)
    (he : e = 1 ∨ e = -1) (ht : 0 < t ∨ e = 1 ∧ u%3 = 1) :
    ¬ (3:ℤ) ∣ (u:ℤ)*(2*e - 3^t*u) := by
  apply unit_mul (by exact_mod_cast hu)
  by_cases h0 : t = 0
  · rw [h0, pow_zero, one_mul]; omega
  have h : (3:ℤ) ∣ (3:ℤ)^t * u :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 h0) _
  omega

-- The two shifted endpoints compare the valuations after subtracting one.
-- At the other two endpoints the original equality gives b*t = r+2*t+1.
lemma cases_three (a b c n r s v w q t u : ℕ) (A e : ℤ) (hb : 4 ≤ b)
    (hbe : Even b) (ha : a=1 ∨ Even a) (hg : c+2 ≤ a*b+b) (hc0 : 0 < c)
    (hcv : c = 3^r*v) (hbw : b = 3^s*w) (hv : ¬3 ∣ v) (hw : ¬3 ∣ w)
    (hq : q = 3^(t+1)*u) (hu : ¬3 ∣ u)
    (he : (n = q ∧ e = 0) ∨ (n+1 = q ∧ e = 0) ∨
      (n = q+1 ∧ e = 1) ∨ (n+2 = q ∧ e = -1))
    (ht : e = 0 ∨ 0 < t ∨ e = 1 ∧ u%3 = 1)
    (hlin : a=1 → 2*A = (n:ℤ)*(n+1))
    (hev : Even a → (3:ℤ)^(t+1) ∣ A - e + 3^t*u)
    (hC : (3:ℤ)^(r+2*t+1+1) ∣ 2*(A^b-e^2) -
      3^(r+t+1)*((v:ℤ)*((u:ℤ)*(2*e - 3^t*u)))) :
    (a = 1 ∧ n%3 = 1 ∧ r = s+1 ∧ 3 ∣ w+v) ∨
    (Even a ∧ (n%9=1 ∨ n%9=7) ∧ s = r+1 ∧ 3 ∣ w+v) ∨
    (Even a ∧ ∃ t : ℕ, 0 < t ∧ (3^(t+1) ∣ n ∨ 3^(t+1) ∣ n+1) ∧
      t*b = r+2*t+1 ∧ v%3 = 1) := by
  have hqd : 3^(t+1) ∣ q := ⟨u,hq⟩
  by_cases he0 : e = 0
  · subst e
    have hd : 3^(t+1) ∣ n ∨ 3^(t+1) ∣ n+1 := by
      rcases he with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩|⟨_,h⟩
      · left; rwa [h]
      · right; rwa [h]
      · omega
      · omega
    have h' : (3:ℤ)^(r+2*t+1+1) ∣ 2*A^b + 3^(r+2*t+1)*(v*(u:ℤ)^2) := by
      apply dvd_of_eq _ _ _ hC; ring
    rcases ha with h|h
    · have hA : (3:ℤ)^(t+1) ∣ 2*A := by
        rw [hlin h]
        have hd' : 3^(t+1) ∣ n*(n+1) :=
          hd.elim (fun d => dvd_mul_of_dvd_left d _) (fun d => dvd_mul_of_dvd_right d _)
        exact_mod_cast hd'
      exact (center_linear b c r t u v A hb (by simpa [h] using hg) hc0 hcv hu hv hA h').elim
    · obtain ⟨heq,hv1⟩ := center_even t r b u v A hu hv hbe (by simpa using hev h) h'
      have ht' : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at heq)
      exact Or.inr (Or.inr ⟨h,t,ht',hd,heq,hv1⟩)
  have he' : (n=q+1 ∧ e=1) ∨ (n+2=q ∧ e= -1) := by tauto
  have he1 : e=1 ∨ e= -1 := by omega
  have he2 : e^2 = 1 := by rcases he1 with rfl|rfl <;> norm_num
  have hepow : e^b = 1 := by
    rcases he1 with rfl|rfl
    · exact one_pow _
    · rw [hbe.neg_pow, one_pow]
  let F : ℤ := (u:ℤ)*(2*e - 3^t*u)
  have hf : ¬ 3 ∣ F := shifted_unit t u e hu he1 (ht.resolve_left he0)
  rw [he2] at hC
  have hrhs : (3:ℤ)^(r+t+1+1) ∣ 2*(A^b-1) - 3^(r+t+1)*(v*F) :=
    (pow_dvd_pow 3 (by omega : r+t+1+1 ≤ r+2*t+1+1)).trans hC
  rcases ha with h|h
  · have hx := shifted_linear q n t u e A hq (hlin h) he'
    obtain ⟨h1,h2⟩ := eq_shift (t+2) t r b s v w F A (A^b) hf hv hw
      (by omega) (by omega) hbw hx hrhs rfl
    have h3 : 3 ∣ q := (pow_dvd_pow 3 (by omega : 1 ≤ t+1)).trans hqd
    exact Or.inl ⟨h, by omega, by omega,h2⟩
  · have ht' : 0 < t := by
      by_contra! h0
      have h00 : t = 0 := by omega
      have hA := hev h
      rw [h00,pow_one,pow_zero,one_mul] at hA
      have hAd : (3:ℤ) ∣ A := by omega
      have hBd := hAd.trans (dvd_pow_self _ (show b ≠ 0 by omega))
      have hD : (3:ℤ) ∣ 2*(A^b-1) :=
        (dvd_sub_left (dvd_mul_of_dvd_left (dvd_pow_self (3:ℤ)
          (show r+t+1 ≠ 0 by omega)) ((v:ℤ)*F))).mp
          ((pow_dvd_pow 3 (by omega : 1 ≤ r+t+1+1)).trans hrhs)
      omega
    have hx := shifted_even t u e A ht' he2 (hev h)
    obtain ⟨h1,h2⟩ := eq_shift t t r b s v w F (e*A) (A^b) hf hv hw ht'
      (by omega) hbw hx hrhs (by rw [mul_pow, hepow, one_mul])
    have h9 : 9 ∣ q := (pow_dvd_pow 3 (by omega : 2 ≤ t+1)).trans hqd
    exact Or.inr (Or.inl ⟨h, by omega, by omega,h2⟩)

lemma sieve_three (a b c n : ℕ) (ha0 : 0 < a) (hb : 4 ≤ b)
    (hbe : Even b) (ha : a=1 ∨ Even a) (hc : Odd c)
    (hl : a*b < c) (hg : c+2 ≤ a*b+b) (hn : 5 ≤ n)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    ∃ r s v w : ℕ, c = 3^r*v ∧ b = 3^s*w ∧ ¬3 ∣ v ∧ ¬3 ∣ w ∧ (
    (a = 1 ∧ n%3 = 1 ∧ r = s+1 ∧ 3 ∣ w+v) ∨
    (Even a ∧ (n%9=1 ∨ n%9=7) ∧ s = r+1 ∧ 3 ∣ w+v) ∨
    (Even a ∧ ∃ t : ℕ, 0 < t ∧ (3^(t+1) ∣ n ∨ 3^(t+1) ∣ n+1) ∧
      t*b = r+2*t+1 ∧ v%3 = 1)) := by
  have hc3 : 3 ≤ c := by nlinarith
  obtain ⟨r,v,hv,hcv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : c ≠ 0) 3 (by decide)
  obtain ⟨s,w,hw,hbw⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : b ≠ 0) 3 (by decide)
  obtain ⟨q,t,u,e,hq,hu,he,ht⟩ := get_edge n hn
  let A := ((∑ k ∈ Icc 1 n, k^a : ℕ) : ℤ)
  refine ⟨r,s,v,w,hcv,hbw,hv,hw,cases_three a b c n r s v w q t u A e hb
    hbe ha hg (by omega) hcv hbw hv hw hq hu he ht ?_ ?_ ?_⟩
  · intro h1
    dsimp [A]
    rw [h1, mul_comm 2]
    exact_mod_cast sum_one n
  · intro hae
    dsimp [A]
    rw [icc_eq_P _ _ ha0]
    exact even_edges q n a t u e hq hae ha0.ne' he
  · have hp : A^b = ∑ k ∈ range (n+1), (k:ℤ)^c := by
      dsimp [A]
      rw [← Nat.cast_pow, h, icc_eq_P c n (by omega)]
    rw [hp, show r+2*t+1+1 = r+(t+1)*2 by omega, pow_add, pow_mul]
    apply dvd_of_eq _ _ _ (odd_edges q n c t u r v e hq hc hc3 hcv he)
    rw [hq,hcv]
    push_cast
    ring

end SumsAtThree

namespace SumsAtTwo

lemma expand_at_one (x : ℤ) (d : ℕ) : x^2 ∣ (1+x)^d - x*d - 1 := by
  simpa using sq_dvd_add_pow_sub_sub x (1:ℤ) d

lemma odd_square (x : ℤ) (hx : Odd x) : 2 ∣ x^2 - 1 := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨2*k^2+2*k, by rw [hk]; ring⟩

lemma square_step (H y X : ℤ) (hy : Odd y) (hX : 2*H^2 ∣ X - 1 - H*y) :
    2*H^2 ∣ X^2 - 1 - 2*H*y - H^2 := by
  have hd : 2*H^2 ∣ X^2 - (1+H*y)^2 :=
    (show 2*H^2 ∣ X-(1+H*y) by rw [← sub_sub]; exact hX).trans
      (sub_dvd_pow_sub_pow X (1+H*y) 2)
  have h := mul_dvd_mul (odd_square y hy) (dvd_refl (H^2))
  apply dvd_of_eq _ _ _ (dvd_add hd h); ring

lemma power_step (H y X : ℤ) (B : ℕ) (hH : Even H) (hy : Odd y) (hB : Odd B)
    (hX : 2*H^2 ∣ X - 1 - H*y) :
    2*H^2 ∣ X^(2*B) - 1 - 2*H*y*B - H^2 := by
  have hY := square_step H y X hy hX
  have hd : 2*H ∣ X^2-1 := by
    have h1 : 2*H ∣ 2*H^2 := mul_dvd_mul_left _ (dvd_pow_self _ (by decide))
    have h2 : 2*H ∣ H^2 := by
      rw [sq]
      exact mul_dvd_mul (even_iff_two_dvd.mp hH) (dvd_refl _)
    exact (dvd_sub_left (dvd_mul_right (2*H) y)).mp ((dvd_sub_left h2).mp (h1.trans hY))
  have hD : 2*H^2 ∣ (X^2-1)^2 := by
    apply dvd_trans _ (pow_dvd_pow_of_dvd hd 2)
    rw [mul_pow]; exact mul_dvd_mul (by decide) (dvd_refl _)
  have he := hD.trans (expand_at_one (X^2-1) B)
  rw [show 1+(X^2-1) = X^2 by ring] at he
  have hB' : Odd (B:ℤ) := by exact_mod_cast hB
  have h2 : (2:ℤ) ∣ (B:ℤ)-1 := by obtain ⟨k,h⟩ := hB'; omega
  rw [pow_mul]
  apply dvd_of_eq _ _ _ (dvd_add (dvd_add he (dvd_mul_of_dvd_left hY (B:ℤ)))
    (mul_dvd_mul h2 (dvd_refl (H^2))))
  ring

lemma compare_two (H m L X : ℤ) (B c : ℕ) (hH : Even H) (hn : H ≠ 0)
    (hm : Odd m) (hmo : IsCoprime m H) (hL : Odd L) (hB : Odd B)
    (hX : 2*H^2 ∣ X - 1 - H*(m*L))
    (hc : 2*H^2 ∣ X^(2*B) - 1 - 2*H*m*c - H^2) :
    H ∣ (B:ℤ)*L - c := by
  have hl := power_step H (m*L) X B hH (hm.mul hL) hB hX
  have h : 2*H*H ∣ (2*H)*(m*((B:ℤ)*L - c)) := by
    rw [mul_assoc (2:ℤ) H H, ← sq]
    apply dvd_of_eq _ _ _ (dvd_sub hc hl)
    ring
  exact hmo.symm.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (by exact mul_ne_zero (by decide) hn : 2*H ≠ 0)).mp h)

lemma base_eight (a : ℕ) (ha : Even a) (ha0 : 0 < a) :
    (16:ℤ) ∣ (∑ k ∈ range 8, (k:ℤ)^a) - 4*(if a=2 then -1 else 1) := by
  by_cases ha2 : a = 2
  · subst a
    norm_num [sum_range_succ]
  rw [if_neg ha2]
  have h4 : 4 ≤ a := by obtain ⟨j,hj⟩ := ha; omega
  have evenpow (x : ℤ) (hx : (16:ℤ) ∣ x^4) : (16:ℤ) ∣ x^a :=
    hx.trans (pow_dvd_pow x h4)
  obtain ⟨d,hd⟩ := ha
  rw [← two_mul] at hd
  have congr (x y M : ℤ) (h : M ∣ x^2 - y^2) : M ∣ x^a-y^a := by
    rw [hd, pow_mul, pow_mul]
    exact h.trans (sub_dvd_pow_sub_pow _ _ d)
  have h2 := evenpow 2 (by decide)
  have h4' := evenpow 4 (by decide)
  have h6 := evenpow 6 (by decide)
  have h3 := congr 3 1 8 (by decide)
  have h5 := congr 5 3 16 (by decide)
  have h7 := congr 7 1 16 (by decide)
  norm_num only [sum_range_succ, sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    zero_pow ha0.ne', one_pow]
  rw [one_pow] at h3 h7
  omega

lemma even_lift (a i : ℕ) (ha : Even a) (ha0 : 0 < a) :
    (2:ℤ)^(i+4) ∣ (∑ k ∈ range (2^(i+3)), (k:ℤ)^a) -
      2^(i+2)*(if a=2 then -1 else 1) := by
  induction i with
  | zero => exact base_eight a ha ha0
  | succ i ih =>
    have h := (pow_dvd_pow (2:ℤ) (show i+1+4 ≤ 2*(i+2)+1 by omega)).trans
      (block (i+2) a 2)
    rw [← pow_succ] at h
    push_cast at h
    have h2 := mul_dvd_mul_left (2:ℤ) ih
    rw [← pow_succ'] at h2
    apply dvd_of_eq _ _ _ (dvd_add h h2)
    rw [show i+1+2 = i+2+1 by omega, pow_succ (2:ℤ) (i+2)]
    ring

lemma even_coeff (i a : ℕ) (P : ℤ) (ha : Even a)
    (hp : (2:ℤ)^(i+4) ∣ P - 2^(i+2)*(if a=2 then -1 else 1)) :
    ∃ L : ℤ, Odd L ∧ 4 ∣ L - (if a=2 then -1 else 1) ∧
      P + 2 * 2^(i+2)*a = 2^(i+2)*L := by
  obtain ⟨z,hz⟩ := hp
  let e : ℤ := if a=2 then -1 else 1
  have he : Odd e := by dsimp [e]; split <;> decide
  have ha' : Even (a:ℤ) := by exact_mod_cast ha
  refine ⟨e + 4*z + 2*a, ?_, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := he
    exact ⟨u+2*z+a, by rw [hu]; ring⟩
  · obtain ⟨v,hv⟩ := ha'
    refine ⟨z+v,?_⟩
    change e + 4*z + 2*a - e = _
    rw [hv]; ring
  · dsimp [e]
    rw [show i+4=i+2+2 by omega,pow_add] at hz
    linear_combination hz

lemma linear_coeff (H m X : ℤ)
    (hX : 2*X = (2*H*m+1)*(2*H*m+2)) :
    2*H^2 ∣ X - 1 - H*(m*3) := by
  refine ⟨m^2,?_⟩
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination hX

lemma add_endpoint (H m X R : ℤ) (d : ℕ)
    (hx : X = R + (2*H*m)^d + (2*H*m+1)^d) (hd : 2 ≤ d) :
    2*H^2 ∣ X - 1 - 2*H*m*d - R := by
  have hd2 : 2*H^2 ∣ (2*H*m)^2 := ⟨2*m^2,by ring⟩
  have h := hd2.trans (expand_at_one (2*H*m) d)
  rw [hx, add_comm (2*H*m) 1]
  apply dvd_of_eq _ _ _ (dvd_add (hd2.trans (pow_dvd_pow _ hd)) h); ring

lemma at_two (i m d : ℕ) (hd : 2 ≤ d) :
    let H := (2:ℤ)^(i+2)
    let X := ((∑ k ∈ Icc 1 (2^(i+3)*m+1), k^d : ℕ) : ℤ)
    2*H^2 ∣ X - 1 - 2*H*m*d -
      m*(∑ k ∈ range (2^(i+3)), (k:ℤ)^d) := by
  intro H X
  have hb : 2*H^2 ∣ (∑ k ∈ range (2^(i+3)*m), (k:ℤ)^d) -
      m*(∑ k ∈ range (2^(i+3)), (k:ℤ)^d) := by
    dsimp [H]
    rw [← pow_mul, mul_comm (i+2) 2, ← pow_succ']
    exact block (i+2) d m
  have hx : X = (∑ k ∈ range (2^(i+3)*m), (k:ℤ)^d) +
      (2*H*m)^d + (2*H*m+1)^d := by
    dsimp [X,H]
    rw [icc_eq_P d _ (by omega), sum_range_succ, sum_range_succ]
    push_cast
    rw [pow_succ' (2:ℤ) (i+2)]
  apply dvd_of_eq _ _ _ (dvd_add (add_endpoint H m X _ d hx hd) hb); ring

lemma odd_rhs (i m c : ℕ) (hm : Odd m) (hc : Odd c) (hc3 : 3 ≤ c) :
    let H := (2:ℤ)^(i+2)
    let Y := ((∑ k ∈ Icc 1 (2^(i+3)*m+1), k^c : ℕ) : ℤ)
    2*H^2 ∣ Y - 1 - 2*H*m*c - H^2 := by
  intro H Y
  have ho : 2*H^2 ∣ (∑ k ∈ range (2^(i+3)), (k:ℤ)^c) - c*H^2 := by
    dsimp [H]
    rw [← pow_mul, mul_comm (i+2) 2, ← pow_succ']
    exact Od (i+2) c hc hc3
  have hmc : Odd ((m:ℤ)*c) := by exact_mod_cast hm.mul hc
  have hd : (2:ℤ) ∣ (m:ℤ)*c-1 := by obtain ⟨j,hj⟩ := hmc; omega
  apply dvd_of_eq _ _ _ (dvd_add (dvd_add (at_two i m c (by omega))
    (dvd_mul_of_dvd_right ho (m:ℤ))) (mul_dvd_mul hd (dvd_refl (H^2))))
  dsimp [Y,H]
  ring

-- Put H = 2^(i+2) and n = 2Hm+1 with m odd. Working modulo 2H²
-- keeps the quadratic term H² on both sides. Once it cancels, the
-- remaining linear coefficient is determined modulo H.
lemma sieve_two (a B c n : ℕ) (ha0 : 0 < a) (hB : Odd B)
    (hc : Odd c) (hc3 : 3 ≤ c) (hn : 5 ≤ n) (hn8 : n%8=1)
    (h : (∑ k ∈ Icc 1 n, k^a)^(2*B) = ∑ k ∈ Icc 1 n, k^c) :
    ∃ i m : ℕ, Odd m ∧ n=2^(i+3)*m+1 ∧
      (a=1 → (2:ℤ)^(i+2) ∣ (c:ℤ)-3*B) ∧
      (Even a → (if a=2 then 4 ∣ c+B else c%4=B%4) ∧
        ∃ L : ℤ, (∑ k ∈ range (2^(i+3)), (k:ℤ)^a) + 2*2^(i+2)*a = 2^(i+2)*L ∧
          (2:ℤ)^(i+2) ∣ (B:ℤ)*L-c) := by
  obtain ⟨i,m,hm,rfl⟩ := decomp8 n hn hn8
  let H := (2:ℤ)^(i+2)
  let X := ((∑ k ∈ Icc 1 (2^(i+3)*m+1), k^a : ℕ) : ℤ)
  have h4 : 4 ∣ H := pow_dvd_pow 2 (by omega : 2 ≤ i+2)
  have he : Even H := even_iff_two_dvd.mpr (dvd_trans (by decide : (2:ℤ) ∣ 4) h4)
  have hm' : Odd (m:ℤ) := by exact_mod_cast hm
  have hmo : IsCoprime (m:ℤ) H := (Int.isCoprime_two_right.mpr hm').pow_right
  have hy : 2*H^2 ∣ X^(2*B) - 1 - 2*H*m*c - H^2 := by
    dsimp [X]
    rw [← Nat.cast_pow, h]
    exact odd_rhs i m c hm hc hc3
  have hh (L : ℤ) (hL : Odd L) (hx : 2*H^2 ∣ X-1-H*(m*L)) : H ∣ (B:ℤ)*L-c :=
    compare_two H m L X B c he (by dsimp [H]; positivity) hm' hmo hL hB hx hy
  refine ⟨i,m,hm,rfl,?_,?_⟩
  · intro ha1
    have hX : 2*X = (2*H*m+1)*(2*H*m+2) := by
      dsimp [X,H]
      rw [ha1,mul_comm (2:ℤ)]
      have h1 := congrArg (fun x : ℕ => (x:ℤ)) (sum_one (2^(i+3)*m+1))
      push_cast at h1 ⊢
      rw [h1]; ring
    have hd := hh 3 (by decide) (linear_coeff H m X hX)
    apply dvd_of_eq _ _ _ (dvd_neg.mpr hd); ring
  · intro hae
    have ha2 : 2 ≤ a := by obtain ⟨j,hj⟩ := hae; omega
    obtain ⟨L,hL,h4L,heL⟩ := even_coeff i a _ hae (even_lift a i hae ha0)
    have hd : H ∣ (B:ℤ)*L-c := by
      apply hh L hL
      apply dvd_of_eq _ _ _ (at_two i m a ha2)
      dsimp [X,H]
      linear_combination -(m:ℤ)*heL
    refine ⟨?_,L,heL,hd⟩
    have hu := h4.trans hd
    have hv := dvd_mul_of_dvd_right h4L (B:ℤ)
    have hw : (4:ℤ) ∣ (B:ℤ)*(if a=2 then -1 else 1)-c := by
      apply dvd_of_eq _ _ _ (dvd_sub hu hv); ring
    split_ifs at hw ⊢ <;> simp only [mul_one,mul_neg] at hw <;> omega

end SumsAtTwo

namespace SumWindow

-- Trapezoid and midpoint estimates over integers. Their one-step forms
-- telescope without introducing rational or real powers.
lemma end_gap (x a : ℕ) :
    2*(x+1)^(a+1) ≤ 2*x^(a+1) + (a+1)*((x+1)^a + x^a) := by
  induction a with
  | zero => simp; omega
  | succ a ih =>
    have h : x^a ≤ (x+1)^a := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ (x+1) a, pow_succ x a] at ih
    rw [pow_succ (x+1) (a+1), pow_succ x (a+1), pow_succ (x+1) a, pow_succ x a]
    linarith only [Nat.mul_le_mul_left (2*x+1) ih, Nat.mul_le_mul_left (a+1) h]

lemma mid_convex (x a : ℕ) :
    2*(x+1)^a ≤ (x+2)^a + x^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : x^a ≤ (x+2)^a := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ, pow_succ, pow_succ]
    linarith only [Nat.mul_le_mul_left (x+1) ih, h]

lemma mid_gap (x a : ℕ) :
    x^(a+1) + 2*(a+1)*(x+1)^a ≤ (x+2)^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := mid_convex x (a+1)
    rw [pow_succ (x+1) a] at h
    rw [pow_succ (x+1) a, pow_succ x (a+1), pow_succ (x+2) (a+1)]
    linarith only [Nat.mul_le_mul_left (x+1) ih, h]

lemma endpoints (a n : ℕ) (ha : 0 < a) :
    (2*n+a+1)*n^a ≤ 2*(a+1)*(∑ k ∈ Icc 1 n, k^a) := by
  induction n with
  | zero => simp [zero_pow ha.ne']
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := end_gap n a
    rw [pow_succ, pow_succ] at h
    linarith only [h, ih]

lemma midpoints (a n : ℕ) :
    (2^(a+1)*(a+1))*(∑ k ∈ Icc 1 n, k^a) < (2*n+1)^(a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add]
    apply lt_of_lt_of_le (Nat.add_lt_add_right ih _)
    have h := mid_gap (2*n+1) a
    rw [show 2*n+1+1 = 2*(n+1) by omega, show 2*n+1+2 = 2*(n+1)+1 by omega,
        mul_pow, ← mul_assoc] at h
    rw [pow_succ (2:ℕ)]
    rw [show 2^a*2*(a+1)*(n+1)^a = 2*(a+1)*2^a*(n+1)^a by ring]
    exact h

lemma interval (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    ((2*n+a+1)*n^a)^b * (2^(c+1)*(c+1)) < (2*(a+1))^b * (2*n+1)^(c+1) ∧
    ((2*n+c+1)*n^c) * (2^(a+1)*(a+1))^b < 2*(c+1) * (2*n+1)^((a+1)*b) := by
  constructor
  · have he := Nat.pow_le_pow_left (endpoints a n ha) b
    rw [mul_pow (2*(a+1)), h] at he
    have ht := Nat.mul_lt_mul_of_pos_left (midpoints c n) (by positivity : 0 < (2*(a+1))^b)
    apply lt_of_le_of_lt _ ht
    exact le_trans (Nat.mul_le_mul_right _ he) (by apply le_of_eq; ring)
  · have he := endpoints c n hc
    rw [← h] at he
    have ht := Nat.pow_lt_pow_left (midpoints a n) (by omega : b ≠ 0)
    rw [mul_pow, ← pow_mul] at ht
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left ht (by positivity : 0 < 2*(c+1)))
    exact le_trans (Nat.mul_le_mul_right _ he) (by apply le_of_eq; ring)

lemma sums_lt (c n : ℕ) (hc : 0 < c) (hn : 2 ≤ n) :
    (∑ k ∈ Icc 1 n, k^c) < n^(c+1) := by
  have ht : (∑ k ∈ Icc 1 n, k^c) < ∑ _k ∈ Icc 1 n, n^c := by
    apply Finset.sum_lt_sum
    · intro i hi; exact Nat.pow_le_pow_left (mem_Icc.mp hi).2 _
    · exact ⟨1,mem_Icc.mpr (by omega),Nat.pow_lt_pow_left (by omega) hc.ne'⟩
  simpa [sum_const,Nat.card_Icc,smul_eq_mul,pow_succ'] using ht

lemma size_test (a b c n : ℕ) (hc : 0 < c)
    (hg : c+2 ≤ a*b+b) (hn : 2 ≤ n)
    (lo : n^(a+1) ≤ (a+1)*(∑ k ∈ Icc 1 n, k^a))
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    n^(a*b+b-(c+1)) < (a+1)^b := by
  have h1 := Nat.pow_le_pow_left lo b
  rw [mul_pow, h, ← pow_mul, add_mul, one_mul] at h1
  have h2 := h1.trans_lt (Nat.mul_lt_mul_of_pos_left (sums_lt c n hc hn) (by positivity))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ n^(c+1))
  rw [← pow_add, Nat.sub_add_cancel (by omega : c+1 ≤ a*b+b)]
  exact h2

lemma upper_window (a b c n : ℕ) (ha : 0 < a)
    (hl : a*b < c) (hn : 2 ≤ n)
    (hU : (c+1)*(∑ k ∈ Icc 1 n, k^c) ≤ n^(c+1)+(c+1)*n^c)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    (c+1)*(2*n+a+1)^b ≤ (2*(a+1))^b*(n+c+1)*n^(c-a*b) := by
  have he := Nat.pow_le_pow_left (endpoints a n ha) b
  rw [mul_pow, mul_pow, h, ← pow_mul] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < n^(a*b))
  rw [mul_assoc (c+1), mul_assoc _ (n^(c-a*b)), ← pow_add, Nat.sub_add_cancel hl.le]
  apply le_trans (Nat.mul_le_mul_left _ he)
  rw [pow_succ] at hU
  calc
    _ = (2*(a+1))^b * ((c+1)*(∑ k ∈ Icc 1 n, k^c)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hU).trans (by apply le_of_eq; ring)

-- In the small central range the only surviving exponents are 4,6,27.
-- The upper bound forces n below 33, and the lower bound excludes 9 and 17.
lemma small_center (n : ℕ) (hn : 5 ≤ n) (hn8 : n%8=1)
    (h3 : 9 ∣ n ∨ 9 ∣ n+1)
    (h : (28:ℕ)*(2*n+4+1)^6 ≤ (2*(4+1))^6*(n+27+1)*n^3)
    (h' : ((2*n+27+1)*n^27) * (2^(4+1)*(4+1))^6 < 2*(27+1)*(2*n+1)^((4+1)*6)) :
    False := by
  have hlt : n < 33 := by
    by_contra! hn'
    have hh : (2*n)^6 ≤ (2*n+4+1)^6 := Nat.pow_le_pow_left (by omega) 6
    have hh' : 28*(2*n)^6 ≤ (2*(4+1))^6*(n+27+1)*n^3 :=
      (Nat.mul_le_mul_left 28 hh).trans h
    rw [mul_pow, show n^6 = n^3*n^3 by ring, ← mul_assoc, ← mul_assoc] at hh'
    have hx := le_of_mul_le_mul_right hh' (by positivity : 0 < n^3)
    have hy : 33^2*n ≤ n^2*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' _)
    linarith
  rcases (show n=9 ∨ n=17 by omega) with rfl|rfl <;> norm_num at h'

lemma lower_window (a b c n : ℕ) (hl : a*b < c) (hn : 2 ≤ n)
    (hU : (a+1)*(∑ k ∈ Icc 1 n, k^a) ≤ n^(a+1)+(a+1)*n^a)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    (a+1)^b*n^(c-a*b) < (n+a+1)^b := by
  have hlc : n^c < ∑ k ∈ Icc 1 n, k^c := by
    have hh := Finset.sum_lt_sum (s := Icc 1 n) (f := fun k => if k=n then k^c else 0)
      (g := fun k => k^c) (by intro i _; split <;> simp)
      ⟨1,mem_Icc.mpr (by omega),by simp [show 1 ≠ n by omega]⟩
    simpa [mem_Icc,show 1 ≤ n by omega] using hh
  have hh : (a+1)*(∑ k ∈ Icc 1 n, k^a) ≤ (n+a+1)*n^a := by
    rw [pow_succ] at hU
    exact hU.trans (by apply le_of_eq; ring)
  have he := Nat.pow_le_pow_left hh b
  rw [mul_pow,mul_pow,h,← pow_mul] at he
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ n^(a*b))
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hl.le]
  exact (Nat.mul_lt_mul_of_pos_left hlc (by positivity)).trans_le he

lemma low_center (a b c r t v n : ℕ) (ha : 0 < a) (hae : Even a) (hb : 4 ≤ b)
    (hbe : Even b) (hb4 : ¬ 4 ∣ b) (hl : a*b < c) (hg : c+2 ≤ a*b+b)
    (hcv : c=3^r*v) (ht : 0 < t) (hr : t*b=r+2*t+1) (hv : v%3=1)
    (hn : 5 ≤ n) (hn8 : n%8=1) (hd : 3^(t+1) ∣ n ∨ 3^(t+1) ∣ n+1)
    (h : (c+1)*(2*n+a+1)^b ≤ (2*(a+1))^b*(n+c+1)*n^(c-a*b))
    (h' : ((2*n+c+1)*n^c) * (2^(a+1)*(a+1))^b < 2*(c+1)*(2*n+1)^((a+1)*b)) :
    58 ≤ a := by
  by_contra! ha'
  have hr' : b ≤ r+3 := by nlinarith
  have hcp : 3^r ≤ c := Nat.le_of_dvd (by omega) ⟨v,hcv⟩
  have hb' : b < 10 := by
    have aux (i : ℕ) (hi : 10 ≤ i) : 58*i < 3^(i-3) := by
      induction i, hi using Nat.le_induction with
      | base => decide
      | succ i hi ih =>
        rw [show i+1-3=i-3+1 by omega, pow_succ]; omega
    by_contra! hb10
    have hbig := (aux b hb10).trans_le ((Nat.pow_le_pow_right
      (by decide : 0 < 3) (show b-3 ≤ r by omega)).trans hcp)
    nlinarith
  rw [Nat.even_iff] at hbe hae
  obtain rfl : b = 6 := by omega
  have hr7 : r < 7 := by
    by_contra! hr7
    have hbig := (Nat.pow_le_pow_right (by decide : 0<3) hr7).trans hcp
    norm_num at hbig; omega
  have ht1 : t = 1 := by omega
  have hr3 : r = 3 := by omega
  rw [hr3] at hcv
  norm_num at hcv
  have ha4 : a = 4 := by omega
  have hc27 : c = 27 := by omega
  rw [ha4,hc27] at h h'
  rw [ht1] at hd
  exact small_center n hn hn8 hd h h'

lemma low_shift (a B c r v w n : ℕ) (ha : Even a) (hB : Odd B) (hc : Odd c)
    (hcv : c = 3^r*v) (hbw : 2*B = 3^(r+1)*w) (hw : ¬3 ∣ w) (h3 : 3 ∣ w+v)
    (hl : a*(2*B) < c) (hg : c+2 ≤ a*(2*B)+2*B) (hn : 9 ≤ n)
    (h4 : if a=2 then 4 ∣ c+B else c%4=B%4)
    (hs : n^(a*(2*B)+2*B-(c+1)) < (a+1)^(2*B)) :
    10 ≤ w := by
  have ho : Odd ((3:ℕ)^(r+1)) := (by decide : Odd (3:ℕ)).pow
  have he : Even w := by
    have h : Even (3^(r+1)*w) := by rw [← hbw]; exact even_two_mul _
    exact (Nat.even_mul.mp h).resolve_left (Nat.not_even_iff_odd.mpr ho)
  have h4w : ¬ 4 ∣ w := by
    intro h
    have h' := dvd_mul_of_dvd_right h (3^(r+1))
    rw [← hbw] at h'
    obtain ⟨k,hk⟩ := hB
    omega
  by_contra! h
  have hw2 : w = 2 := by rw [Nat.even_iff] at he; omega
  rw [hw2,pow_succ] at hbw
  have hB3 : B = 3^r*3 := by omega
  have ha1 : 6*a < v := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3^r)
    rw [← hcv]
    rw [hB3] at hl
    linarith
  have ha2 : v < 6*a+6 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3^r)
    rw [← hcv]
    rw [hB3] at hg
    linarith
  have hv : Odd v := (Nat.odd_mul.mp (hcv ▸ hc : Odd (3^r*v))).2
  have hv1 : v = 6*a+1 := by obtain ⟨k,hk⟩ := hv; omega
  have hca : c = a*(2*B) + 3^r := by rw [hcv,hv1,hB3]; ring
  have ha0 : a = 2 := by
    by_contra hne
    rw [if_neg hne] at h4
    have h4a : 4 ∣ a*(2*B) := by
      obtain ⟨k,hk⟩ := ha
      exact ⟨k*B, by rw [hk]; ring⟩
    obtain ⟨k,hk⟩ := hB
    omega
  rw [ha0] at hs hca
  have hD : B ≤ 2*(2*B)+2*B-(c+1) := by omega
  have hle := (Nat.pow_le_pow_left (show 3^2 ≤ n by omega) B).trans
    (Nat.pow_le_pow_right (by omega : 0<n) hD)
  rw [← pow_mul] at hle
  exact (not_lt_of_ge hle) hs

lemma low_linear (B c s v w i n : ℕ) (hB : Odd B) (hb : 4 ≤ 2*B)
    (hcv : c = 3^(s+1)*v) (hbw : 2*B = 3^s*w) (hw : ¬3 ∣ w) (h3 : 3 ∣ w+v)
    (hg : c+2 ≤ 2*B+2*B) (hn : 9 ≤ n)
    (h4 : (2:ℤ)^(i+2) ∣ (c:ℤ)-3*B)
    (hs : n^(2*B+2*B-(c+1)) < 2^(2*B)) :
    41 ≤ B ∧ 3*B < c ∧ 36 ∣ c-3*B ∧ 3^(s+2) ∣ c-3*B ∧ 2^(i+2) ∣ c-3*B := by
  obtain ⟨j,hj⟩ := hB
  have hcl : 3*B < c := by
    by_contra! h
    have hD : 2*B ≤ 3*(2*B+2*B-(c+1)) := by omega
    have hle : 2^(2*B) ≤ n^(2*B+2*B-(c+1)) := (Nat.pow_le_pow_right (by decide : 0<2) hD).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega : 2^3 ≤ n) _)
    exact (not_lt_of_ge hle) hs
  have hD : 2^(i+2) ∣ c-3*B := by
    exact_mod_cast (show (2:ℤ)^(i+2) ∣ (↑(c-3*B):ℤ) by
      rw [Nat.cast_sub hcl.le]; push_cast; exact h4)
  have h4' : 4 ∣ c-3*B := (pow_dvd_pow 2 (by omega : 2 ≤ i+2)).trans hD
  have h3' : 3^(s+2) ∣ c-3*B := by
    have hd : (3:ℤ) ∣ 2*(v:ℤ)-w := by omega
    have he : (3:ℤ)^(s+1)*3 ∣ 2*(((c-3*B:ℕ):ℤ)) := by
      rw [Nat.cast_sub hcl.le]
      push_cast
      apply dvd_of_eq _ _ _ (mul_dvd_mul (dvd_refl ((3:ℤ)^(s+1))) hd)
      have hb' : 2*(B:ℤ) = 3^s*(w:ℤ) := by exact_mod_cast hbw
      rw [hcv]
      push_cast
      rw [pow_succ]
      linear_combination 3*hb'
    rw [← pow_succ] at he
    exact_mod_cast SumsAtThree.cancel_two (s+2) _ he
  have h9 : 9 ∣ c-3*B := (pow_dvd_pow 3 (by omega : 2 ≤ s+2)).trans h3'
  have h36 : 36 ∣ c-3*B := by omega
  have hbig : 41 ≤ B := by
    cases s with
    | zero =>
      simp only [pow_zero,one_mul] at hbw
      by_contra! hlt
      have h39 : B = 39 := by omega
      rw [h39] at hbw
      omega
    | succ s =>
      have h27 : 27 ∣ c-3*B := (pow_dvd_pow 3 (by omega : 3 ≤ s+1+2)).trans h3'
      omega
  exact ⟨hbig,hcl,h36,h3',hD⟩

end SumWindow

-- In each remaining case b = 2B. The final five hypotheses give bounds
-- on n using only the exponents, including both sides of the midpoint test.
-- Linear base, with a positive gap divisible by 36 above 3B.
def H1 : Prop :=
  ∀ B c n s v w i m : ℕ, 41 ≤ B → Odd B → Odd c →
  2*B = 3^s*w → c = 3^(s+1)*v → ¬3 ∣ w → ¬3 ∣ v → 3 ∣ w+v →
  3*B < c → c+3 ≤ 4*B → 36 ∣ c-3*B → 3^(s+2) ∣ c-3*B →
  25 ≤ n → n%24=1 → Odd m → n=2^(i+3)*m+1 → 2^(i+2) ∣ c-3*B →
  n^(2*B+2*B-(c+1)) < 2^(2*B) →
  2^(2*B)*n^(c-2*B) < (n+2)^(2*B) →
  (c+1)*(2*n+2)^(2*B) ≤ 4^(2*B)*(n+c+1)*n^(c-2*B) →
  ((2*n+2)*n)^(2*B)*(2^(c+1)*(c+1)) < 4^(2*B)*(2*n+1)^(c+1) →
  ((2*n+c+1)*n^c)*8^(2*B) < 2*(c+1)*(2*n+1)^(2*(2*B)) →
  (n*(n+1))^(2*B) ≠ 2^(2*B)*(∑ k ∈ Icc 1 n, k^c)

-- Even base exponent near the two shifted endpoints, with the exact
-- powers of three in b and c differing by one.
def H2 : Prop :=
  ∀ a B c n r v w i m : ℕ, 2 ≤ a → Even a → 15 ≤ B → Odd B → Odd c →
  a*(2*B) < c → c+3 ≤ a*(2*B)+2*B →
  2*B = 3^(r+1)*w → 10 ≤ w → c = 3^r*v → ¬3 ∣ w → ¬3 ∣ v → 3 ∣ w+v →
  25 ≤ n → (n%9=1 ∨ n%9=7) → Odd m → n=2^(i+3)*m+1 →
  (if a=2 then 4 ∣ c+B else c%4=B%4) →
  (∃ L : ℤ, (∑ k ∈ range (2^(i+3)), (k:ℤ)^a) + 2*2^(i+2)*a = 2^(i+2)*L ∧
      (2:ℤ)^(i+2) ∣ (B:ℤ)*L-c) →
  n^(a*(2*B)+2*B-(c+1)) < (a+1)^(2*B) →
  (a+1)^(2*B)*n^(c-a*(2*B)) < (n+a+1)^(2*B) →
  (c+1)*(2*n+a+1)^(2*B) ≤ (2*(a+1))^(2*B)*(n+c+1)*n^(c-a*(2*B)) →
  ((2*n+a+1)*n^a)^(2*B)*(2^(c+1)*(c+1)) < (2*(a+1))^(2*B)*(2*n+1)^(c+1) →
  ((2*n+c+1)*n^c)*(2^(a+1)*(a+1))^(2*B) < 2*(c+1)*(2*n+1)^((a+1)*(2*B)) →
  (∑ k ∈ Icc 1 n, k^a)^(2*B) ≠ ∑ k ∈ Icc 1 n, k^c

-- Even base exponent at a multiple of three or its predecessor.
-- The leading unit of c is forced and c grows at least as 3^(b-3).
def H3 : Prop :=
  ∀ a B c n r v t i m : ℕ, 58 ≤ a → Even a → 3 ≤ B → Odd B → Odd c →
  a*(2*B) < c → c+3 ≤ a*(2*B)+2*B →
  0 < t → t*(2*B) = r+2*t+1 → c = 3^r*v → v%3=1 → 3^(2*B-3) ≤ c →
  9 ≤ n → (3^(t+1) ∣ n ∨ 3^(t+1) ∣ n+1) → Odd m → n=2^(i+3)*m+1 →
  c%4=B%4 →
  (∃ L : ℤ, (∑ k ∈ range (2^(i+3)), (k:ℤ)^a) + 2*2^(i+2)*a = 2^(i+2)*L ∧
      (2:ℤ)^(i+2) ∣ (B:ℤ)*L-c) →
  n^(a*(2*B)+2*B-(c+1)) < (a+1)^(2*B) →
  (a+1)^(2*B)*n^(c-a*(2*B)) < (n+a+1)^(2*B) →
  (c+1)*(2*n+a+1)^(2*B) ≤ (2*(a+1))^(2*B)*(n+c+1)*n^(c-a*(2*B)) →
  ((2*n+a+1)*n^a)^(2*B)*(2^(c+1)*(c+1)) < (2*(a+1))^(2*B)*(2*n+1)^(c+1) →
  ((2*n+c+1)*n^c)*(2^(a+1)*(a+1))^(2*B) < 2*(c+1)*(2*n+1)^((a+1)*(2*B)) →
  (∑ k ∈ Icc 1 n, k^a)^(2*B) ≠ ∑ k ∈ Icc 1 n, k^c

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 a b c n ha hb hbe hb4 haa hc hl hg hn8 hn h
  have hn9 : 9 ≤ n := by omega
  have hc3 : 3 ≤ c := by nlinarith
  obtain ⟨B,hB0⟩ := hbe
  rw [← two_mul] at hB0
  subst b
  have hB : Odd B := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    omega
  have hB3 : 3 ≤ B := by obtain ⟨j,hj⟩ := hB; omega
  have hg' : c+3 ≤ a*(2*B)+2*B := by
    obtain ⟨k,hk⟩ := hc
    rw [show a*(2*B) = 2*(a*B) by ring] at hg ⊢
    omega
  obtain ⟨r,s,v,w,hcv,hbw,hv,hw,tri⟩ :=
    SumsAtThree.sieve_three a (2*B) c n ha hb (even_two_mul _) haa hc hl hg hn h
  obtain ⟨i,m,hm,hnm,hlin,hev⟩ := SumsAtTwo.sieve_two a B c n ha hB hc hc3 hn hn8 h
  have hsize := SumWindow.size_test a (2*B) c n (by omega) hg (by omega) (S_lower a n) h
  have hlo := SumWindow.lower_window a (2*B) c n hl (by omega) (S_upper a n) h
  have hup := SumWindow.upper_window a (2*B) c n ha hl (by omega) (S_upper c n) h
  obtain ⟨hw1,hw2⟩ := SumWindow.interval a (2*B) c n ha (by omega) (by omega) h
  rcases tri with ⟨hA,hn3,hr,h3v⟩ | ⟨hae,hn3,hs,h3v⟩ | ⟨hae,t,ht,hd,hr,hv1⟩
  · subst a
    rw [hr] at hcv
    rw [one_mul] at hg hsize hlo hup
    obtain ⟨h41,hcl,h36,h3d,h2d⟩ := SumWindow.low_linear B c s v w i n hB hb hcv
      hbw hw h3v hg hn9 (hlin rfl) hsize
    have hn24 : n%24=1 := by omega
    apply h1 B c n s v w i m h41 hB hc hbw hcv hw hv h3v hcl (by omega) h36 h3d
      (by omega) hn24 hm hnm h2d hsize hlo hup (by simpa using hw1) (by simpa using hw2)
    rw [← sum_one n,mul_pow,h,mul_comm]
  · rw [hs] at hbw
    obtain ⟨h4,hL⟩ := hev hae
    have hw10 := SumWindow.low_shift a B c r v w n hae hB hc hcv hbw hw h3v hl hg hn9 h4 hsize
    have h15 : 15 ≤ B := by
      have hh : 3 ≤ 3^(r+1) := Nat.le_self_pow (by omega) _
      have h30 := Nat.mul_le_mul hh hw10
      omega
    exact h2 a B c n r v w i m (by obtain ⟨k,hk⟩ := hae; omega) hae h15 hB hc hl hg'
      hbw hw10 hcv hw hv h3v (by omega) hn3 hm hnm h4 hL hsize hlo hup hw1 hw2 h
  · obtain ⟨h4,hL⟩ := hev hae
    have h58 := SumWindow.low_center a (2*B) c r t v n ha hae hb (even_two_mul _) hb4
      hl hg hcv ht hr hv1 hn hn8 hd hup hw2
    rw [if_neg (by omega : a ≠ 2)] at h4
    have hbig : 3^(2*B-3) ≤ c := by
      have hB' : 2*B ≤ r+3 := by nlinarith
      exact (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*B-3 ≤ r)).trans
        (Nat.le_of_dvd (by omega) ⟨v,hcv⟩)
    exact h3 a B c n r v t i m h58 hae hB3 hB hc hl hg' ht hr hcv hv1 hbig hn9 hd hm hnm
      h4 hL hsize hlo hup hw1 hw2 h

end OMA.R_mo_144208_R1_H4_R1_H1_R1_H2_R1

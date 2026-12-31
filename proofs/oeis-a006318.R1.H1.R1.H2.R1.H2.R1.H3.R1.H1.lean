import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @minimumnz
-- Source: https://oeis.org/A006318
-- Reworked from https://lefttosolve.com/r/171627 after a hosted timeout.
-- The same parity argument also appears in https://lefttosolve.com/r/171671.
-- Source: https://lefttosolve.com/api/submissions/616293190b2b998f669f9c26
-- Source: https://specfun.inria.fr/bostan/BoMo20.pdf#page=9
-- Finite obstruction for p congruent to 3 modulo 4, with nonzero
-- constant coefficient. If Q divides X^(p-1)-1, write Q E=1-X^(p-1).
-- Then E agrees with the reciprocal through degree p-2, but its degree
-- is just p-1-n. In particular its coefficients at p-2 and p-3 vanish.
--
-- The Bostan-Mori parity step tests these coefficients. Only the
-- forward implication is needed, so we prove decimation for a given
-- witness E, without any formal series or division in the field.
-- At each step multiply Q and the numerator by Q(-X). The resulting
-- denominator is even. Select the parity of the index in the numerator,
-- keep the even powers of the denominator, and halve the index.
--
-- For kernel computation, use base 2^73 to pack coefficients, each
-- between zero and 2p, into a natural number. Products have at most
-- 512 terms per coefficient. The bound below excludes carries. Bit
-- masks separate even and odd positions, and a scaled integer quotient
-- reduces all residues at once. No external test is assumed.

open OMA.S_oeis_a006318
namespace SchroderBM
open Finset Polynomial

private def B : ℕ := 2^73
private def T : ℕ := 2^45
private lemma Bgt : 1 < B := by decide
private lemma Bpos : 0 < B := Nat.zero_lt_of_lt Bgt

private def dg (x i : ℕ) : ℕ := x / B^i % B
private def enc (m : ℕ) (v : ℕ → ℕ) : ℕ := ∑ i ∈ range m, v i * B^i

private lemma dg_small (x i : ℕ) : dg x i < B := Nat.mod_lt _ Bpos

private lemma dg_vanish {x i m : ℕ} (h : x < B^m) (hi : m ≤ i) :
    dg x i = 0 := by
  rw [dg, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right Bpos hi)), Nat.zero_mod]

private lemma enc_zero (v : ℕ → ℕ) : enc 0 v = 0 := by simp [enc]

private lemma enc_succ (m : ℕ) (v : ℕ → ℕ) :
    enc (m+1) v = enc m v + v m * B^m := by simp [enc, sum_range_succ]

private lemma enc_lt {m : ℕ} {v : ℕ → ℕ} (hv : ∀ i < m, v i < B) :
    enc m v < B^m := by
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    have h := ih fun i hi => hv i (by omega)
    have e := Nat.mul_le_mul_right (B^m) (show v m + 1 ≤ B from hv m (by omega))
    rw [add_mul, one_mul] at e
    rw [enc_succ, pow_succ', add_comm]
    omega

private lemma enc_dg_mod (m x : ℕ) : enc m (dg x) = x % B^m := by
  induction m with
  | zero => simp [enc, Nat.mod_one]
  | succ m ih =>
    rw [enc_succ, ih, dg, pow_succ, ← Nat.mod_mul_right_div_self]
    have hs := Nat.mod_add_div (x % (B^m*B)) (B^m)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), mul_comm (B^m)] at hs
    exact hs

private lemma enc_dg {m x : ℕ} (h : x < B^m) : enc m (dg x) = x :=
  (enc_dg_mod m x).trans (Nat.mod_eq_of_lt h)

private lemma dg_enc {m : ℕ} {v : ℕ → ℕ} (hv : ∀ i < m, v i < B) {i : ℕ}
    (hi : i < m) : dg (enc m v) i = v i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h := enc_lt (m:=m) (v:=v) (fun i hi => hv i (by omega))
    rw [enc_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · have : i = m := by omega
      subst i
      rw [dg, mul_comm (v m), Nat.add_mul_div_left _ _ (pow_pos Bpos _),
        Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt (hv _ (by omega))]
    · have h4 : i < m := by omega
      have hm := Nat.pow_dvd_pow B (show i+1 ≤ m by omega)
      rw [pow_succ] at hm
      rw [dg, ← Nat.mod_mul_right_div_self, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_left _ _)), add_zero,
        Nat.mod_mod, Nat.mod_mul_right_div_self]
      exact ih (fun j hj => hv j (by omega)) h4

private lemma dg_add (x y : ℕ) (hs : ∀ j, dg x j + dg y j < B) (i : ℕ) :
    dg (x+y) i = dg x i + dg y i := by
  let m := x+y+i+1
  have hm : x+y+i < B^m := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self Bgt)
  have h : enc m (fun j => dg x j + dg y j) = x + y := by
    simp only [enc, add_mul, sum_add_distrib]
    exact congrArg₂ (·+·) (enc_dg (show x < B^m by omega)) (enc_dg (show y < B^m by omega))
  rw [← h]
  exact dg_enc (fun j _ => hs j) (by dsimp [m]; omega)

private lemma dg_scale (a x : ℕ) (hs : ∀ j, a * dg x j < B) (i : ℕ) :
    dg (a*x) i = a * dg x i := by
  let m := x+i+1
  have hm : x+i < B^m := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self Bgt)
  have h : enc m (fun j => a * dg x j) = a * x := by
    simp only [enc, mul_assoc, ← Finset.mul_sum]
    exact congrArg (a*·) (enc_dg (show x < B^m by omega))
  rw [← h]
  exact dg_enc (fun j _ => hs j) (by dsimp [m]; omega)

private lemma dg_sub (x y : ℕ) (hs : ∀ j, dg y j ≤ dg x j) :
    y ≤ x ∧ ∀ i, dg (x-y) i = dg x i - dg y i := by
  have he (i : ℕ) : y + enc (x+y+i+1) (fun j => dg x j - dg y j) = x := by
    let m := x+y+i+1
    have hm : x+y+i < B^m := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self Bgt)
    calc
      _ = enc m (dg y) + enc m (fun j => dg x j - dg y j) := by
        rw [enc_dg (show y < B^m by omega)]
      _ = enc m (dg x) := by
        rw [enc, enc, enc, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, Nat.add_sub_of_le (hs j)]
      _ = _ := enc_dg (by omega)
  refine ⟨by have := he 0; omega, fun i => ?_⟩
  have h' : x-y = enc (x+y+i+1) (fun j => dg x j - dg y j) := by
    have := he i
    omega
  rw [h']
  exact dg_enc (fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (dg_small _ _)) (by omega)

private lemma dg_bits (x i j : ℕ) :
    (dg x i).testBit j = (decide (j<73) && x.testBit (j + 73*i)) := by
  rw [dg, B, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_add]

private lemma dg_and (x y i : ℕ) : dg (x &&& y) i = dg x i &&& dg y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dg_bits, Nat.testBit_and, Nat.testBit_and, dg_bits, dg_bits]
  by_cases hj : j < 73 <;> simp [hj]

private lemma dg_or (x y i : ℕ) : dg (x ||| y) i = dg x i ||| dg y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dg_bits, Nat.testBit_or, Nat.testBit_or, dg_bits, dg_bits]
  by_cases hj : j < 73 <;> simp [hj]

private lemma dg_shift (x h i : ℕ) : dg (x >>> (73*h)) i = dg x (h+i) := by
  rw [dg, dg, B, Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_div_eq_div_mul, pow_add]

private lemma dg_full (x i : ℕ) : dg x i &&& (B-1) = dg x i := by
  exact (Nat.and_two_pow_sub_one_eq_mod (dg x i) 73).trans (Nat.mod_eq_of_lt (dg_small _ _))

private lemma dg_block {s y : ℕ} (hy : y < B^s) (z : ℕ) (i : ℕ) :
    dg (y+B^s*z) (s+i) = dg z i := by
  rw [dg, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos Bpos s),
    Nat.div_eq_of_lt hy, zero_add, dg]

private lemma dg_low {s i : ℕ} (hi : i < s) (y z : ℕ) :
    dg (y+B^s*z) i = dg y i := by
  have hm := Nat.pow_dvd_pow B (show i+1 ≤ s from hi)
  rw [pow_succ] at hm
  rw [dg, ← Nat.mod_mul_right_div_self, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ _)), add_zero,
    Nat.mod_mod, Nat.mod_mul_right_div_self, dg]

private def tile (n s y : ℕ) : ℕ := ((B^(s*n)-1) / (B^s-1)) * y

private lemma tile_sum (n : ℕ) {s : ℕ} (hs : 0 < s) (y : ℕ) :
    tile n s y = (∑ j ∈ range n, (B^s)^j)*y := by
  have h : 1 < B^s := one_lt_pow₀ Bgt (by omega)
  rw [tile, pow_mul, ← geom_sum_mul_of_one_le h.le n, Nat.mul_div_cancel _ (by omega)]

private lemma tile_succ (n : ℕ) {s : ℕ} (hs : 0 < s) (y : ℕ) :
    tile (n+1) s y = y + B^s * tile n s y := by
  rw [tile_sum _ hs, tile_sum _ hs, sum_range_succ']
  simp only [pow_succ', ← Finset.mul_sum, pow_zero]
  ring

private lemma tile_bound {n s y : ℕ} (hs : 0 < s) (hy : y < B^s) :
    tile n s y < B^(s*n) := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile_succ _ hs, Nat.mul_succ, add_comm (s*n), pow_add]
    have hh := Nat.mul_le_mul_left (B^s) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hh
    omega

private lemma dg_tile {n s y i j : ℕ} (hs : 0 < s) (hy : y < B^s)
    (hi : i < n) (hj : j < s) : dg (tile n s y) (s*i+j) = dg y j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tile_succ _ hs]
    cases i with
    | zero => rw [mul_zero, zero_add, dg_low hj]
    | succ i =>
      rw [show s*(i+1)+j = s + (s*i+j) by ring, dg_block hy]
      exact ih (by omega)

private lemma dg_single (i : ℕ) : dg (B-1) i = if i = 0 then B-1 else 0 := by
  have h := Bpos
  by_cases hi : i = 0
  · rw [hi, if_pos rfl, dg, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
  rw [if_neg hi]
  exact dg_vanish (m:=1) (by rw [pow_one]; omega) (by omega)

private lemma dg_mask (s j : ℕ) :
    dg (B^s-1) j = if j<s then B-1 else 0 := by
  by_cases hl : j < s
  · rw [if_pos hl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [dg_bits, B, ← pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 73
    · have h : i + 73*j < 73*s := by omega
      simp [hi,h]
    simp [hi]
  rw [if_neg hl]
  exact dg_vanish (Nat.sub_lt (pow_pos Bpos _) (by decide)) (by omega)

private def bits (m j : ℕ) := tile (2^(m-j)) (2*2^j) (B^(2^j)-1)

private def stage (d : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x &&& bits d 0
  | j+1 =>
    let a := stage d x j
    (a ||| (a >>> (73*2^j))) &&& bits d (j+1)

private lemma dg_bitsMask {d j r i : ℕ} (hr : r < 2^(d-j)) (hi : i < 2*2^j) :
    dg (bits d j) (2*2^j*r+i) = if i < 2^j then B-1 else 0 := by
  rw [bits, dg_tile (by positivity) _ hr hi, dg_mask]
  exact lt_of_lt_of_le (Nat.sub_lt (pow_pos Bpos _) (by decide))
    (Nat.pow_le_pow_right Bpos (by omega))

private lemma stage_block (d x j : ℕ) (hj : j ≤ d) :
    ∀ r < 2^(d-j), ∀ i < 2*2^j, dg (stage d x j) (2*2^j*r+i) =
      if i < 2^j then dg x (2*2^j*r+2*i) else 0 := by
  induction j with
  | zero =>
    intro r hr i hi
    rw [stage, dg_and, dg_bitsMask hr hi]
    split
    · have : i = 0 := by norm_num at *; omega
      subst i
      rw [mul_zero, dg_full]
    exact Nat.and_zero _
  | succ j ih =>
    intro r hr i hi
    have ha : 2^(d-j) = 2^(d-(j+1))*2 := by
      rw [← pow_succ, show d-(j+1)+1=d-j by omega]
    have h0 : 2*r < 2^(d-j) := by rw [ha]; omega
    have h1 : 2*r+1 < 2^(d-j) := by rw [ha]; omega
    have hq : 2^(j+1) = 2*2^j := pow_succ' _ _
    rw [stage, dg_and, dg_bitsMask hr hi, dg_or, dg_shift]
    split
    · rename_i h
      rw [hq] at h ⊢
      rw [show 2*(2*2^j)*r+i = 2*2^j*(2*r)+i by ring, ih (by omega) (2*r) h0 i h]
      by_cases hl : i < 2^j
      · rw [show 2^j+(2*2^j*(2*r)+i)=2*2^j*(2*r)+(2^j+i) by ring,
          ih (by omega) (2*r) h0 (2^j+i) (by omega),
          if_pos hl, if_neg (by omega), Nat.or_zero, dg_full]
        ring_nf
      · rw [show 2^j+(2*2^j*(2*r)+i)=2*2^j*(2*r+1)+(i-2^j) by
              rw [Nat.mul_succ]; omega,
          ih (by omega) (2*r+1) h1 (i-2^j) (by omega),
          if_neg hl, if_pos (by omega), Nat.zero_or, dg_full]
        congr 1
        rw [Nat.mul_succ, show 2*(2*2^j)*r=2*2^j*(2*r) by ring]
        omega
    exact Nat.and_zero _

private lemma stage_lt (d x : ℕ) : stage d x d < B^(2^d) := by
  have he : bits d d = B^(2^d)-1 := by
    rw [bits, Nat.sub_self, pow_zero, tile_sum _ (by positivity)]
    simp
  have hh : stage d x d ≤ bits d d := by
    cases d <;> rw [stage] <;> exact Nat.and_le_right
  rw [he] at hh
  exact lt_of_le_of_lt hh (Nat.sub_lt (pow_pos Bpos _) (by decide))

private lemma stage_dg {d i : ℕ} (hi : i < 2^d) (x η : ℕ) :
    dg (stage d (x >>> (73*η)) d) i = dg x (η+2*i) := by
  have h := stage_block d (x >>> (73*η)) d le_rfl 0 (by simp) i (by omega)
  simpa only [mul_zero, zero_add, if_pos hi, dg_shift] using h

private def Good (d p x : ℕ) := (∀ i, dg x i ≤ 2*p) ∧ (∀ i, 2^d ≤ i → dg x i = 0)
private def oddpos (d : ℕ) := tile (2^d/2) 2 B
private def neg (d p x : ℕ) : ℕ :=
  let o := oddpos d
  x + 2*p*o - 2*(x &&& (o*(B-1)))

private lemma dg_odd_aux (d i y : ℕ) (hy : y < B) (hi : i < 2^d) (hd : 0 < d) :
    dg (tile (2^d/2) 2 (B*y)) i = if i%2 = 1 then y else 0 := by
  have ht : B*y < B^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hy Bpos
  have hpar : 2*(2^d/2)=2^d := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [pow_succ', Nat.mul_div_cancel_left _ (by decide)]
  conv_lhs => rhs; rw [← Nat.div_add_mod i 2]
  rw [dg_tile (by decide) ht (by omega) (by omega)]
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h
  · simp [h, dg]
  rw [h, if_pos rfl, dg, pow_one, Nat.mul_div_cancel_left _ Bpos, Nat.mod_eq_of_lt hy]

private lemma dg_odd_hi (d i y : ℕ) (hy : y < B) (hi : 2^d ≤ i) :
    dg (tile (2^d/2) 2 (B*y)) i = 0 :=
  dg_vanish (tile_bound (by decide : 0<2)
    (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hy Bpos)) (by omega)

private lemma neg_aux (d p x : ℕ) (hd : 0 < d) (hp : p < 2^17) (hx : Good d p x) :
    ∀ i, dg (neg d p x) i =
      if i < 2^d ∧ i%2=1 then 2*p - dg x i else dg x i := by
  have h1 : B = 2^73 := rfl
  let o := oddpos d
  let v := x &&& (o*(B-1))
  have ho (i : ℕ) : dg o i = if i < 2^d ∧ i%2=1 then 1 else 0 := by
    dsimp [o, oddpos]
    conv_lhs => arg 1; arg 3; rw [← mul_one B]
    by_cases hi : i < 2^d
    · rw [dg_odd_aux _ _ _ Bgt hi hd]; simp [hi]
    · rw [dg_odd_hi _ _ _ Bgt (by omega), if_neg (by omega)]
  have hv (i : ℕ) : dg v i = if i < 2^d ∧ i%2=1 then dg x i else 0 := by
    have hv' : o*(B-1) = tile (2^d/2) 2 (B*(B-1)) := by
      simp only [o, oddpos, tile, mul_assoc]
    dsimp only [v]
    rw [dg_and, hv']
    by_cases hi : i < 2^d
    · rw [dg_odd_aux _ _ _ (by omega) hi hd]
      by_cases ht : i%2=1
      · rw [if_pos ht, if_pos ⟨hi,ht⟩, dg_full]
      rw [if_neg ht, if_neg (by omega), Nat.and_zero]
    rw [dg_odd_hi _ _ _ (by omega) (by omega), if_neg (by omega), Nat.and_zero]
  have hw (i : ℕ) : dg (2*p*o) i = if i < 2^d ∧ i%2=1 then 2*p else 0 := by
    rw [dg_scale _ _ (by intro j; rw [ho]; split <;> simp <;> omega), ho]
    split <;> simp
  have hu (i : ℕ) : dg (2*v) i = if i < 2^d ∧ i%2=1 then 2*dg x i else 0 := by
    rw [dg_scale _ _ (by intro j; rw [hv]; have := hx.1 j; split <;> omega), hv]
    split <;> simp
  have hz := dg_add x (2*p*o) (by intro j; rw [hw]; have := hx.1 j; split <;> omega)
  have hsub := dg_sub (x+2*p*o) (2*v)
    (by intro j; rw [hu,hz,hw]; have := hx.1 j; split <;> omega)
  intro i
  change dg (x+2*p*o-2*v) i = _
  rw [hsub.2,hz,hw,hu]
  have := hx.1 i
  split <;> omega

private def red (d p x : ℕ) : ℕ :=
  x - p*(((x*(T/p)) >>> 45) &&& (tile (2^d) 1 (2^28-1)))

private lemma rescale {p v : ℕ} (hp : 0 < p) (hb : p < 2^17) (h : v < 2^28*p) :
    v * (T/p) < B ∧ p*(v*(T/p)/T) ≤ v ∧ v < p*(v*(T/p)/T) + 2*p := by
  let r := T/p
  let t := v*r/T
  have hv : v < T := by dsimp [T]; omega
  have he : r*p ≤ T := Nat.div_mul_le_self _ _
  have hf : T < r*p + p := by have := Nat.mod_lt T hp; have := Nat.mod_add_div T p
                              rw [mul_comm p] at this; dsimp [r]; omega
  have h1 : t*T ≤ v*r := Nat.div_mul_le_self _ _
  have h2 : v*r < t*T + T := by
    have hc := Nat.mod_lt (v*r) (by decide : 0<T)
    have hc' := Nat.mod_add_div (v*r) T
    rw [mul_comm T] at hc'
    dsimp [t]; omega
  refine ⟨?_,?_,?_⟩
  · change v*r < B
    have ht := Nat.mul_le_mul_right r h.le
    have hn := Nat.mul_le_mul_left (2^28) he
    rw [mul_assoc, mul_comm p] at ht
    have hl : v*r ≠ B := by
      have hr : 0 < r := Nat.div_pos (by dsimp [T]; omega) hp
      have hlt := Nat.mul_lt_mul_of_pos_right h hr
      rw [mul_assoc, mul_comm p] at hlt
      dsimp [T,B] at *
      omega
    dsimp [T,B] at *
    omega
  · change p*t ≤ v
    have g := Nat.mul_le_mul_left p h1
    have k := Nat.mul_le_mul_left v he
    have : T * (p*t) ≤ T * v := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by decide)
  · change v < p*t + 2*p
    have g := Nat.mul_lt_mul_of_pos_left h2 hp
    have k := Nat.mul_le_mul_left v hf.le
    have b := Nat.mul_lt_mul_of_pos_left hv hp
    have : T * v < T * (p*t+2*p) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this

private lemma dg_hi {i d x : ℕ} (hi : i < 2^d) :
    dg ((x >>> 45) &&& tile (2^d) 1 (2^28-1)) i = dg x i / T := by
  have he : dg (tile (2^d) 1 (2^28-1)) i = 2^28-1 := by
    have hh := dg_tile (by decide : 0<1) (by decide : 2^28-1 < B^1) hi (by decide : 0<1)
    simpa only [one_mul, add_zero, dg, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (by decide : 2^28-1<B)] using hh
  rw [dg_and, he, Nat.and_two_pow_sub_one_eq_mod, dg, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, mul_comm (2^45), ← Nat.div_div_eq_div_mul, dg,
    show B = 2^45 * 2^28 from rfl, T, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]

private lemma red_spec {p d x : ℕ} (hp : 0 < p) (hb : p < 2^17)
    (hx : ∀ i, dg x i < 2^28*p) (hs : ∀ i, 2^d ≤ i → dg x i = 0) :
    Good d p (red d p x) ∧ ∀ i, (dg (red d p x) i : ZMod p) = dg x i := by
  let y := ((x*(T/p)) >>> 45) &&& (tile (2^d) 1 (2^28-1))
  have hscale (i : ℕ) : dg (x*(T/p)) i = dg x i * (T/p) := by
    rw [mul_comm, dg_scale _ _ (by intro j; rw [mul_comm]; exact (rescale hp hb (hx j)).1),
      mul_comm]
  have hy (i : ℕ) : dg y i = dg x i * (T/p) / T := by
    by_cases hi : i < 2^d
    · dsimp only [y]; rw [dg_hi hi, hscale]
    rw [hs _ (by omega), zero_mul, Nat.zero_div]
    exact dg_vanish (lt_of_le_of_lt Nat.and_le_right
      (tile_bound (by decide : 0 < 1) (by decide : 2^28-1 < B^1))) (by omega)
  have hz (i : ℕ) : dg (p*y) i = p*dg y i := by
    exact dg_scale p y (by intro j; rw [hy]; exact (rescale hp hb (hx j)).2.1.trans_lt (dg_small _ _)) i
  have hr := (dg_sub x (p*y)
    (by intro j; rw [hz,hy]; exact (rescale hp hb (hx j)).2.1)).2
  have hd (i : ℕ) : dg (red d p x) i = dg x i - p*dg y i := by
    change dg (x-p*y) i = _
    rw [hr,hz]
  refine ⟨⟨fun i => ?_,fun i hi => ?_⟩,fun i => ?_⟩
  · rw [hd,hy]; have := (rescale hp hb (hx i)).2.2; omega
  · rw [hd, hs _ hi, Nat.zero_sub]
  rw [hd, Nat.cast_sub (by rw [hy]; exact (rescale hp hb (hx i)).2.1)]
  simp

private noncomputable def coded (R : Type) [CommSemiring R] (m x : ℕ) : R[X] :=
  ∑ i ∈ range m, C (dg x i : R) * X^i

private lemma coded_coeff (R : Type) [CommSemiring R] {m x : ℕ}
    (h : ∀ i, m ≤ i → dg x i = 0) (i : ℕ) :
    (coded R m x).coeff i = (dg x i : R) := by
  rw [coded, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hn
    simp [coeff_X_pow, Ne.symm hn]
  · intro hj
    rw [h _ (le_of_not_gt (fun hi => hj (mem_range.mpr hi)))]
    simp

private lemma coded_eval {m x : ℕ} (h : ∀ i, m ≤ i → dg x i = 0) :
    (coded ℕ m x).eval B = x := by
  rw [coded, Polynomial.eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_id]
  have hh : x < B^(m+x) := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self Bgt)
  refine Eq.trans ?_ (enc_dg hh)
  apply sum_subset (range_mono (Nat.le_add_right _ _))
  intro j _ hj
  rw [h _ (le_of_not_gt (fun hi => hj (mem_range.mpr hi))), zero_mul]

private lemma dg_eval (q : ℕ[X]) (hq : ∀ i, q.coeff i < B) (i : ℕ) :
    dg (q.eval B) i = q.coeff i := by
  have h : q.eval B = enc (q.natDegree+1) q.coeff := Polynomial.eval_eq_sum_range B
  by_cases hi : i < q.natDegree+1
  · rw [h]; exact dg_enc (fun j _ => hq j) hi
  rw [h, dg_vanish (enc_lt (fun j _ => hq j)) (le_of_not_gt hi),
    coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma conv_small {d p x y : ℕ} (hd : d ≤ 9) (hp : 0 < p) (hb : p < 2^17)
    (hx : Good d p x) (hy : Good d p y) (i : ℕ) :
    ((coded ℕ (2^d) x)*(coded ℕ (2^d) y)).coeff i < 2^28*p := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (coded ℕ (2^d) x).coeff a * (coded ℕ (2^d) y).coeff b) i]
  let s := (range i.succ).filter fun k => k<2^d
  have hc : s.card ≤ 512 := by
    have hs : s ⊆ range (2^d) := fun k hk => mem_range.mpr (mem_filter.mp hk).2
    exact (card_le_card hs).trans (by rw [card_range]; exact Nat.pow_le_pow_right (by decide) hd)
  have ha := coded_coeff ℕ hx.2
  have hh := coded_coeff ℕ hy.2
  simp only [ha,hh,Nat.cast_id]
  let u := fun k => dg x k * dg y (i-k)
  calc
    (∑ k ∈ range i.succ, u k) = ∑ k ∈ s, u k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hk'
      have h : 2^d ≤ k := le_of_not_gt (fun hl => hk' (mem_filter.mpr ⟨hk,hl⟩))
      dsimp [u]; rw [hx.2 k h, zero_mul]
    _ ≤ ∑ _k ∈ s, 2*p*(2*p) :=
      sum_le_sum fun k _ => Nat.mul_le_mul (hx.1 k) (hy.1 (i-k))
    _ = s.card * (2*p*(2*p)) := by simp
    _ ≤ 512 * (2*p*(2*p)) := Nat.mul_le_mul_right _ hc
    _ = (2048*p)*p := by ring
    _ < 2^28*p := Nat.mul_lt_mul_of_pos_right (by omega) hp

private lemma conv {d p x y : ℕ} (hd : d ≤ 9) (hp : 0 < p) (hb : p < 2^17)
    (hx : Good d p x) (hy : Good d p y) (i : ℕ) :
    dg (x*y) i < 2^28*p ∧ (dg (x*y) i : ZMod p) =
      ((coded (ZMod p) (2^d) x)*(coded (ZMod p) (2^d) y)).coeff i := by
  have h := conv_small hd hp hb hx hy
  have hh := dg_eval (coded ℕ (2^d) x * coded ℕ (2^d) y)
    (fun j => (h j).trans (by dsimp [B]; omega)) i
  rw [eval_mul, coded_eval hx.2, coded_eval hy.2] at hh
  rw [hh]
  refine ⟨h i, ?_⟩
  rw [coeff_mul, coeff_mul, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coded_coeff ℕ hx.2, coded_coeff ℕ hy.2, coded_coeff _ hx.2, coded_coeff _ hy.2]
  simp

private def extract (d p η x : ℕ) := red d p (stage d (x >>> (73*η)) d)

private lemma extract_spec {d p x y : ℕ} (hd : d ≤ 9) (hp : 0 < p) (hb : p < 2^17)
    (hx : Good d p x) (hy : Good d p y) (e η : ℕ) :
    Good e p (extract e p η (x*y)) ∧
    ∀ i, i < 2^e ∨ d=e → (coded (ZMod p) (2^e) (extract e p η (x*y))).coeff i =
      (coded (ZMod p) (2^d) x * coded (ZMod p) (2^d) y).coeff (η+2*i) := by
  let z := stage e ((x*y) >>> (73*η)) e
  have hs (i : ℕ) (hi : 2^e ≤ i) : dg z i = 0 := dg_vanish (stage_lt _ _) hi
  have ht (i : ℕ) : dg z i < 2^28*p := by
    by_cases hi : i < 2^e
    · dsimp [z]; rw [stage_dg hi]; exact (conv hd hp hb hx hy _).1
    rw [hs i (by omega)]
    positivity
  have hr := red_spec hp hb ht hs
  refine ⟨hr.1, fun i hi => ?_⟩
  unfold extract
  rw [coded_coeff _ hr.1.2, hr.2]
  by_cases hil : i < 2^e
  · dsimp [z]; rw [stage_dg hil]; exact (conv hd hp hb hx hy _).2
  rw [hs i (by omega),Nat.cast_zero,coeff_mul]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  have he := hi.resolve_left hil
  rw [coded_coeff _ hx.2, coded_coeff _ hy.2]
  rcases (show 2^d ≤ j.1 ∨ 2^d ≤ j.2 by rw [he]; omega) with h|h
  · rw [hx.2 _ h,Nat.cast_zero,zero_mul]
  rw [hy.2 _ h,Nat.cast_zero,mul_zero]

private lemma neg_spec {d p q : ℕ} (hd : 0 < d) (hb : p < 2^17)
    (hq : Good d p q) : Good d p (neg d p q) ∧
    ∀ i, (coded (ZMod p) (2^d) (neg d p q)).coeff i =
      if i%2=1 then -(coded (ZMod p) (2^d) q).coeff i else (coded (ZMod p) (2^d) q).coeff i := by
  have h := neg_aux d p q hd hb hq
  have hn : Good d p (neg d p q) := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [h]; have := hq.1 i; split <;> omega
    rw [h, if_neg (by omega), hq.2 _ hi]
  refine ⟨hn, fun i => ?_⟩
  rw [coded_coeff _ hn.2, coded_coeff _ hq.2, h]
  by_cases hi : i < 2^d
  · by_cases ht : i%2=1
    · rw [if_pos ⟨hi, ht⟩, if_pos ht, Nat.cast_sub (hq.1 i)]
      simp
    rw [if_neg (by omega), if_neg ht]
  rw [if_neg (by omega), hq.2 i (by omega)]
  simp

private lemma odd_zero {p : ℕ} (hp : 2 < p) [Fact p.Prime]
    (A C : (ZMod p)[X]) (hC : ∀ i, C.coeff i = if i%2=1 then -A.coeff i else A.coeff i)
    (i : ℕ) (hi : i%2=1) : (A*C).coeff i = 0 := by
  have he : (A*C).coeff i = -(C*A).coeff i := by
    rw [coeff_mul, coeff_mul, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    rw [hC,hC]
    split <;> split <;> first | omega | ring
  rw [mul_comm C A] at he
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := fun hz =>
      (not_le.mpr hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).1 hz))
    simpa using h
  exact (mul_eq_zero.mp (show 2*(A*C).coeff i = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left h2

private lemma section_mul {p : ℕ} {A E a e : (ZMod p)[X]} {η k : ℕ}
    (hη : η < 2)
    (hi : ∀ i, i%2=1 → A.coeff i = 0)
    (ha : ∀ i ≤ k, a.coeff i = A.coeff (2*i))
    (he : ∀ i ≤ k, e.coeff i = E.coeff (η+2*i)) :
    (a*e).coeff k = (A*E).coeff (η+2*k) := by
  rw [coeff_mul, coeff_mul]
  let g : ℕ × ℕ → ZMod p := fun w => A.coeff w.1 * E.coeff w.2
  have filt : (∑ j ∈ (Finset.HasAntidiagonal.antidiagonal (η+2*k)).filter (fun j => j.1 % 2 = 0), g j) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal (η+2*k), g j := by
    apply sum_filter_of_ne
    intro j _ hg
    by_contra hn
    apply hg
    dsimp [g]
    rw [hi j.1 (by omega),zero_mul]
  refine Eq.trans ?_ filt
  apply Finset.sum_bij (fun j _ => (2*j.1,η+2*j.2))
  · intro j hj
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  · intro u _ v _ h
    exact Prod.ext (by have := congrArg Prod.fst h; simp only at this; omega)
      (by have := congrArg Prod.snd h; simp only at this; omega)
  · intro j hj
    simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hj
    refine ⟨(j.1/2,j.2/2), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
    · dsimp; omega
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  intro j hj
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  dsimp [g]
  rw [ha j.1 (by omega),he j.2 (by omega)]

private lemma decimate {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (A Q E S a q : (ZMod p)[X]) (k : ℕ)
    (hS : ∀ i, S.coeff i = if i%2=1 then -Q.coeff i else Q.coeff i)
    (ha : ∀ i ≤ k/2, a.coeff i = (A*S).coeff (k%2 + 2*i))
    (hq : ∀ i ≤ k/2, q.coeff i = (Q*S).coeff (2*i))
    (h : ∀ i ≤ k, A.coeff i = (Q*E).coeff i) (hz : E.coeff k = 0) :
    ∃ e : (ZMod p)[X], (∀ i ≤ k/2, a.coeff i = (q*e).coeff i) ∧ e.coeff (k/2) = 0 := by
  let e := ∑ i ∈ range (k/2+1), C (E.coeff (k%2+2*i)) * X^i
  have he (i : ℕ) (hi : i ≤ k/2) : e.coeff i = E.coeff (k%2+2*i) := by
    dsimp [e]
    rw [finsetSum_coeff,sum_eq_single i]
    · simp
    · intro j _ hn
      simp [coeff_X_pow,Ne.symm hn]
    intro hh
    exact (hh (mem_range.mpr (by omega))).elim
  refine ⟨e, fun i hi => ?_, ?_⟩
  · rw [ha i hi,section_mul (η:=k%2) (by omega) (odd_zero hp Q S hS)
      (fun j hj => hq j (hj.trans hi)) (fun j hj => he j (hj.trans hi)),
      mul_assoc,mul_comm S E,← mul_assoc,coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro j hj
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    rw [h j.1 (by omega)]
  rw [he _ le_rfl, Nat.mod_add_div, hz]

private def reci (d p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, x, _ => x % B % p
  | f+1, k, x, q =>
    let q' := neg (min d (f+1)) p q
    let e := min d f
    reci d p f (k/2) (extract e p (k%2) (x*q')) (extract e p 0 (q*q'))

private lemma reci_zero {d p : ℕ} [Fact p.Prime] (hd : 0 < d) (hd' : d ≤ 9)
    (hp : 2 < p) (hb : p < 2^17) (f k x q : ℕ)
    (hk : k < 2^f) (hx : Good (min d f) p x) (hq : Good (min d f) p q)
    (E : (ZMod p)[X]) (hz : E.coeff k = 0)
    (h : ∀ i ≤ k, (coded (ZMod p) (2^(min d f)) x).coeff i =
      (coded (ZMod p) (2^(min d f)) q * E).coeff i) :
    reci d p f k x q = 0 := by
  induction f generalizing k x q E with
  | zero =>
    rw [pow_zero] at hk
    have h0 := h 0 (by omega)
    rw [coded_coeff _ hx.2, coeff_mul] at h0
    simp [show E.coeff 0 = 0 by rwa [show 0=k by omega]] at h0
    apply Nat.mod_eq_zero_of_dvd
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [dg] using h0)
  | succ f ih =>
    let b := min d (f+1)
    let e := min d f
    have hd1 : 0 < b := by dsimp [b]; omega
    have hd2 : b ≤ 9 := by dsimp [b]; omega
    have hn := neg_spec hd1 hb hq
    have hq1 := extract_spec hd2 (by omega) hb hq hn.1 e 0
    have hx1 := extract_spec hd2 (by omega) hb hx hn.1 e (k%2)
    rw [pow_succ] at hk
    have hh (i : ℕ) (hi : i ≤ k/2) : i < 2^e ∨ b=e := by
      by_cases hf : f < d
      · rw [show e=f by dsimp [e]; omega]
        omega
      dsimp [e,b]
      omega
    obtain ⟨r,hr,hr0⟩ := decimate hp _ _ E _ _ _ k hn.2
      (fun i hi => hx1.2 i (hh i hi))
      (fun i hi => by simpa only [zero_add] using hq1.2 i (hh i hi)) h hz
    rw [reci]
    exact ih _ _ _ (by omega) hx1.1 hq1.1 r hr0 hr

private def K : ℕ := 2^25

private def actual (L : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i => K * actual L k i + dg (L (31-k)) i

private def packScan (L : ℕ → ℕ) (n d p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => red d p (K * packScan L n d p k + (L (31-k) >>> (73*(313-n))))

private def layerCheck (L : ℕ → ℕ) : Bool :=
  (List.range 32).all fun j => L j < B^314 && (List.range 314).all fun i => dg (L j) i < K

private lemma packSpec (L : ℕ → ℕ) (hl : layerCheck L = true)
    {n d p : ℕ} (hn : n ≤ 313) (hd : n < 2^d) (hp : 0 < p) (hb : p < 2^17)
    (k : ℕ) (hk : k ≤ 32) :
    Good d p (packScan L n d p k) ∧
    (∀ i, (dg (packScan L n d p k) i : ZMod p) = actual L k (313-n+i)) ∧
    (∀ i, n < i → dg (packScan L n d p k) i = 0) := by
  induction k with
  | zero => simp [Good, packScan, actual, dg]
  | succ k ih =>
    obtain ⟨hx, he, hzero⟩ := ih (by omega)
    let x := packScan L n d p k
    let y := L (31-k) >>> (73*(313-n))
    have hh := List.all_eq_true.mp hl (31-k) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
    have hy0 (i : ℕ) (hi : n < i) : dg y i = 0 := by
      dsimp [y]; rw [dg_shift]; exact dg_vanish hh.1 (by omega)
    have hy (i : ℕ) : dg y i < K := by
      by_cases hi : n < i
      · rw [hy0 _ hi]; decide
      dsimp [y]; rw [dg_shift]
      exact of_decide_eq_true (hh.2 _ (List.mem_range.mpr (by omega)))
    have hx1 (i : ℕ) : dg (K*x) i = K*dg x i := by
      apply dg_scale
      intro j
      have hj : dg x j ≤ 2*p := hx.1 j
      dsimp [B,K]; omega
    have hbound (i : ℕ) : dg (K*x) i + dg y i < 2^28*p := by
      rw [hx1]
      have hj : dg x i ≤ 2*p := hx.1 i
      have ht := hy i
      dsimp [K] at *
      omega
    have hsum := dg_add (K*x) y (by
      intro j
      have := hbound j
      dsimp [B]; omega)
    have hzero' (i : ℕ) (hi : n < i) : dg (K*x+y) i = 0 := by
      rw [hsum,hx1,hy0 i hi,show dg x i = 0 from hzero i hi,mul_zero,add_zero]
    have hred := red_spec (d:=d) (x:=K*x+y) hp hb (by intro i; rw [hsum]; exact hbound i)
      (fun i hi => hzero' i (by omega))
    rw [packScan]
    refine ⟨hred.1,fun i => ?_, fun i hi => ?_⟩
    · change (dg (red d p (K*x+y)) i : ZMod p) = _
      rw [hred.2, hsum, hx1, actual,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
      dsimp only [x,y]
      rw [he, dg_shift]
    apply Nat.eq_zero_of_le_zero
    have hu : red d p (K*x+y) ≤ K*x+y := Nat.sub_le _ _
    have hlt : K*x+y < B^(n+1) := by
      have ht : ∀ a : ℕ, (∀ i, n < i → dg a i = 0) → a < B^(n+1) := by
        intro a ha
        have h : a < B^(n+1+a) := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self Bgt)
        have ee : enc (n+1) (dg a) = a := by
          refine Eq.trans ?_ (enc_dg h)
          apply sum_subset (range_mono (Nat.le_add_right _ _))
          intro j _ hj
          have hj' : n < j := le_of_not_gt (fun h => hj (mem_range.mpr h))
          rw [ha j hj',zero_mul]
        exact ee ▸ enc_lt (fun i _ => dg_small _ _)
      exact ht _ hzero'
    exact (dg_vanish (hu.trans_lt hlt) hi).le
-- These straight-line evaluators use the same natural-number operations
-- as stage, neg, red and reci. Nat.* avoids repeated type-class reduction
-- during kernel evaluation. The equality below is definitional.
private def scaled (d p x : ℕ) : ℕ :=
  Nat.sub x (Nat.mul p (Nat.land (Nat.shiftRight (Nat.mul x (Nat.div T p)) 45) (tile (2^d) 1 (2^28-1))))

private def opp (d p x : ℕ) : ℕ :=
  let o := oddpos d
  Nat.sub (Nat.add x (Nat.mul (Nat.mul 2 p) o)) (Nat.mul 2 (Nat.land x (Nat.mul o (B-1))))

private def fast0 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 0 0)
  y0

private def fast1 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 1 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 1 1)
  y1

private def fast2 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 2 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 2 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 2 2)
  y2

private def fast3 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 3 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 3 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 3 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 3 3)
  y3

private def fast4 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 4 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 4 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 4 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 4 3)
  let y4 := Nat.land (Nat.lor y3 (Nat.shiftRight y3 584)) (bits 4 4)
  y4

private def fast5 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 5 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 5 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 5 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 5 3)
  let y4 := Nat.land (Nat.lor y3 (Nat.shiftRight y3 584)) (bits 5 4)
  let y5 := Nat.land (Nat.lor y4 (Nat.shiftRight y4 1168)) (bits 5 5)
  y5

private def fast6 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 6 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 6 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 6 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 6 3)
  let y4 := Nat.land (Nat.lor y3 (Nat.shiftRight y3 584)) (bits 6 4)
  let y5 := Nat.land (Nat.lor y4 (Nat.shiftRight y4 1168)) (bits 6 5)
  let y6 := Nat.land (Nat.lor y5 (Nat.shiftRight y5 2336)) (bits 6 6)
  y6

private def fast7 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 7 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 7 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 7 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 7 3)
  let y4 := Nat.land (Nat.lor y3 (Nat.shiftRight y3 584)) (bits 7 4)
  let y5 := Nat.land (Nat.lor y4 (Nat.shiftRight y4 1168)) (bits 7 5)
  let y6 := Nat.land (Nat.lor y5 (Nat.shiftRight y5 2336)) (bits 7 6)
  let y7 := Nat.land (Nat.lor y6 (Nat.shiftRight y6 4672)) (bits 7 7)
  y7

private def fast8 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 8 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 8 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 8 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 8 3)
  let y4 := Nat.land (Nat.lor y3 (Nat.shiftRight y3 584)) (bits 8 4)
  let y5 := Nat.land (Nat.lor y4 (Nat.shiftRight y4 1168)) (bits 8 5)
  let y6 := Nat.land (Nat.lor y5 (Nat.shiftRight y5 2336)) (bits 8 6)
  let y7 := Nat.land (Nat.lor y6 (Nat.shiftRight y6 4672)) (bits 8 7)
  let y8 := Nat.land (Nat.lor y7 (Nat.shiftRight y7 9344)) (bits 8 8)
  y8

private def fast9 (x : ℕ) : ℕ :=
  let y0 := Nat.land x (bits 9 0)
  let y1 := Nat.land (Nat.lor y0 (Nat.shiftRight y0 73)) (bits 9 1)
  let y2 := Nat.land (Nat.lor y1 (Nat.shiftRight y1 146)) (bits 9 2)
  let y3 := Nat.land (Nat.lor y2 (Nat.shiftRight y2 292)) (bits 9 3)
  let y4 := Nat.land (Nat.lor y3 (Nat.shiftRight y3 584)) (bits 9 4)
  let y5 := Nat.land (Nat.lor y4 (Nat.shiftRight y4 1168)) (bits 9 5)
  let y6 := Nat.land (Nat.lor y5 (Nat.shiftRight y5 2336)) (bits 9 6)
  let y7 := Nat.land (Nat.lor y6 (Nat.shiftRight y6 4672)) (bits 9 7)
  let y8 := Nat.land (Nat.lor y7 (Nat.shiftRight y7 9344)) (bits 9 8)
  let y9 := Nat.land (Nat.lor y8 (Nat.shiftRight y8 18688)) (bits 9 9)
  y9

private def r14 (p k q : ℕ) : ℕ :=
  let x0 := 1
  let q0 := q
  let k0 := k
  let u0 := opp 7 p q0
  let x1 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x0 u0) (Nat.mul 73 (Nat.mod k0 2))))
  let q1 := scaled 7 p (fast7 (Nat.mul q0 u0))
  let k1 := Nat.div k0 2
  let u1 := opp 7 p q1
  let x2 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x1 u1) (Nat.mul 73 (Nat.mod k1 2))))
  let q2 := scaled 7 p (fast7 (Nat.mul q1 u1))
  let k2 := Nat.div k1 2
  let u2 := opp 7 p q2
  let x3 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x2 u2) (Nat.mul 73 (Nat.mod k2 2))))
  let q3 := scaled 7 p (fast7 (Nat.mul q2 u2))
  let k3 := Nat.div k2 2
  let u3 := opp 7 p q3
  let x4 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x3 u3) (Nat.mul 73 (Nat.mod k3 2))))
  let q4 := scaled 7 p (fast7 (Nat.mul q3 u3))
  let k4 := Nat.div k3 2
  let u4 := opp 7 p q4
  let x5 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x4 u4) (Nat.mul 73 (Nat.mod k4 2))))
  let q5 := scaled 7 p (fast7 (Nat.mul q4 u4))
  let k5 := Nat.div k4 2
  let u5 := opp 7 p q5
  let x6 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x5 u5) (Nat.mul 73 (Nat.mod k5 2))))
  let q6 := scaled 7 p (fast7 (Nat.mul q5 u5))
  let k6 := Nat.div k5 2
  let u6 := opp 7 p q6
  let x7 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x6 u6) (Nat.mul 73 (Nat.mod k6 2))))
  let q7 := scaled 7 p (fast7 (Nat.mul q6 u6))
  let k7 := Nat.div k6 2
  let u7 := opp 7 p q7
  let x8 := scaled 6 p (fast6 (Nat.shiftRight (Nat.mul x7 u7) (Nat.mul 73 (Nat.mod k7 2))))
  let q8 := scaled 6 p (fast6 (Nat.mul q7 u7))
  let k8 := Nat.div k7 2
  let u8 := opp 6 p q8
  let x9 := scaled 5 p (fast5 (Nat.shiftRight (Nat.mul x8 u8) (Nat.mul 73 (Nat.mod k8 2))))
  let q9 := scaled 5 p (fast5 (Nat.mul q8 u8))
  let k9 := Nat.div k8 2
  let u9 := opp 5 p q9
  let x10 := scaled 4 p (fast4 (Nat.shiftRight (Nat.mul x9 u9) (Nat.mul 73 (Nat.mod k9 2))))
  let q10 := scaled 4 p (fast4 (Nat.mul q9 u9))
  let k10 := Nat.div k9 2
  let u10 := opp 4 p q10
  let x11 := scaled 3 p (fast3 (Nat.shiftRight (Nat.mul x10 u10) (Nat.mul 73 (Nat.mod k10 2))))
  let q11 := scaled 3 p (fast3 (Nat.mul q10 u10))
  let k11 := Nat.div k10 2
  let u11 := opp 3 p q11
  let x12 := scaled 2 p (fast2 (Nat.shiftRight (Nat.mul x11 u11) (Nat.mul 73 (Nat.mod k11 2))))
  let q12 := scaled 2 p (fast2 (Nat.mul q11 u11))
  let k12 := Nat.div k11 2
  let u12 := opp 2 p q12
  let x13 := scaled 1 p (fast1 (Nat.shiftRight (Nat.mul x12 u12) (Nat.mul 73 (Nat.mod k12 2))))
  let q13 := scaled 1 p (fast1 (Nat.mul q12 u12))
  let k13 := Nat.div k12 2
  let u13 := opp 1 p q13
  let x14 := scaled 0 p (fast0 (Nat.shiftRight (Nat.mul x13 u13) (Nat.mul 73 (Nat.mod k13 2))))
  Nat.mod (Nat.mod x14 B) p
private def r15 (p k q : ℕ) : ℕ :=
  let x0 := 1
  let q0 := q
  let k0 := k
  let u0 := opp 8 p q0
  let x1 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x0 u0) (Nat.mul 73 (Nat.mod k0 2))))
  let q1 := scaled 8 p (fast8 (Nat.mul q0 u0))
  let k1 := Nat.div k0 2
  let u1 := opp 8 p q1
  let x2 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x1 u1) (Nat.mul 73 (Nat.mod k1 2))))
  let q2 := scaled 8 p (fast8 (Nat.mul q1 u1))
  let k2 := Nat.div k1 2
  let u2 := opp 8 p q2
  let x3 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x2 u2) (Nat.mul 73 (Nat.mod k2 2))))
  let q3 := scaled 8 p (fast8 (Nat.mul q2 u2))
  let k3 := Nat.div k2 2
  let u3 := opp 8 p q3
  let x4 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x3 u3) (Nat.mul 73 (Nat.mod k3 2))))
  let q4 := scaled 8 p (fast8 (Nat.mul q3 u3))
  let k4 := Nat.div k3 2
  let u4 := opp 8 p q4
  let x5 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x4 u4) (Nat.mul 73 (Nat.mod k4 2))))
  let q5 := scaled 8 p (fast8 (Nat.mul q4 u4))
  let k5 := Nat.div k4 2
  let u5 := opp 8 p q5
  let x6 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x5 u5) (Nat.mul 73 (Nat.mod k5 2))))
  let q6 := scaled 8 p (fast8 (Nat.mul q5 u5))
  let k6 := Nat.div k5 2
  let u6 := opp 8 p q6
  let x7 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x6 u6) (Nat.mul 73 (Nat.mod k6 2))))
  let q7 := scaled 8 p (fast8 (Nat.mul q6 u6))
  let k7 := Nat.div k6 2
  let u7 := opp 8 p q7
  let x8 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x7 u7) (Nat.mul 73 (Nat.mod k7 2))))
  let q8 := scaled 7 p (fast7 (Nat.mul q7 u7))
  let k8 := Nat.div k7 2
  let u8 := opp 7 p q8
  let x9 := scaled 6 p (fast6 (Nat.shiftRight (Nat.mul x8 u8) (Nat.mul 73 (Nat.mod k8 2))))
  let q9 := scaled 6 p (fast6 (Nat.mul q8 u8))
  let k9 := Nat.div k8 2
  let u9 := opp 6 p q9
  let x10 := scaled 5 p (fast5 (Nat.shiftRight (Nat.mul x9 u9) (Nat.mul 73 (Nat.mod k9 2))))
  let q10 := scaled 5 p (fast5 (Nat.mul q9 u9))
  let k10 := Nat.div k9 2
  let u10 := opp 5 p q10
  let x11 := scaled 4 p (fast4 (Nat.shiftRight (Nat.mul x10 u10) (Nat.mul 73 (Nat.mod k10 2))))
  let q11 := scaled 4 p (fast4 (Nat.mul q10 u10))
  let k11 := Nat.div k10 2
  let u11 := opp 4 p q11
  let x12 := scaled 3 p (fast3 (Nat.shiftRight (Nat.mul x11 u11) (Nat.mul 73 (Nat.mod k11 2))))
  let q12 := scaled 3 p (fast3 (Nat.mul q11 u11))
  let k12 := Nat.div k11 2
  let u12 := opp 3 p q12
  let x13 := scaled 2 p (fast2 (Nat.shiftRight (Nat.mul x12 u12) (Nat.mul 73 (Nat.mod k12 2))))
  let q13 := scaled 2 p (fast2 (Nat.mul q12 u12))
  let k13 := Nat.div k12 2
  let u13 := opp 2 p q13
  let x14 := scaled 1 p (fast1 (Nat.shiftRight (Nat.mul x13 u13) (Nat.mul 73 (Nat.mod k13 2))))
  let q14 := scaled 1 p (fast1 (Nat.mul q13 u13))
  let k14 := Nat.div k13 2
  let u14 := opp 1 p q14
  let x15 := scaled 0 p (fast0 (Nat.shiftRight (Nat.mul x14 u14) (Nat.mul 73 (Nat.mod k14 2))))
  Nat.mod (Nat.mod x15 B) p
private def r16 (p k q : ℕ) : ℕ :=
  let x0 := 1
  let q0 := q
  let k0 := k
  let u0 := opp 8 p q0
  let x1 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x0 u0) (Nat.mul 73 (Nat.mod k0 2))))
  let q1 := scaled 8 p (fast8 (Nat.mul q0 u0))
  let k1 := Nat.div k0 2
  let u1 := opp 8 p q1
  let x2 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x1 u1) (Nat.mul 73 (Nat.mod k1 2))))
  let q2 := scaled 8 p (fast8 (Nat.mul q1 u1))
  let k2 := Nat.div k1 2
  let u2 := opp 8 p q2
  let x3 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x2 u2) (Nat.mul 73 (Nat.mod k2 2))))
  let q3 := scaled 8 p (fast8 (Nat.mul q2 u2))
  let k3 := Nat.div k2 2
  let u3 := opp 8 p q3
  let x4 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x3 u3) (Nat.mul 73 (Nat.mod k3 2))))
  let q4 := scaled 8 p (fast8 (Nat.mul q3 u3))
  let k4 := Nat.div k3 2
  let u4 := opp 8 p q4
  let x5 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x4 u4) (Nat.mul 73 (Nat.mod k4 2))))
  let q5 := scaled 8 p (fast8 (Nat.mul q4 u4))
  let k5 := Nat.div k4 2
  let u5 := opp 8 p q5
  let x6 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x5 u5) (Nat.mul 73 (Nat.mod k5 2))))
  let q6 := scaled 8 p (fast8 (Nat.mul q5 u5))
  let k6 := Nat.div k5 2
  let u6 := opp 8 p q6
  let x7 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x6 u6) (Nat.mul 73 (Nat.mod k6 2))))
  let q7 := scaled 8 p (fast8 (Nat.mul q6 u6))
  let k7 := Nat.div k6 2
  let u7 := opp 8 p q7
  let x8 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x7 u7) (Nat.mul 73 (Nat.mod k7 2))))
  let q8 := scaled 8 p (fast8 (Nat.mul q7 u7))
  let k8 := Nat.div k7 2
  let u8 := opp 8 p q8
  let x9 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x8 u8) (Nat.mul 73 (Nat.mod k8 2))))
  let q9 := scaled 7 p (fast7 (Nat.mul q8 u8))
  let k9 := Nat.div k8 2
  let u9 := opp 7 p q9
  let x10 := scaled 6 p (fast6 (Nat.shiftRight (Nat.mul x9 u9) (Nat.mul 73 (Nat.mod k9 2))))
  let q10 := scaled 6 p (fast6 (Nat.mul q9 u9))
  let k10 := Nat.div k9 2
  let u10 := opp 6 p q10
  let x11 := scaled 5 p (fast5 (Nat.shiftRight (Nat.mul x10 u10) (Nat.mul 73 (Nat.mod k10 2))))
  let q11 := scaled 5 p (fast5 (Nat.mul q10 u10))
  let k11 := Nat.div k10 2
  let u11 := opp 5 p q11
  let x12 := scaled 4 p (fast4 (Nat.shiftRight (Nat.mul x11 u11) (Nat.mul 73 (Nat.mod k11 2))))
  let q12 := scaled 4 p (fast4 (Nat.mul q11 u11))
  let k12 := Nat.div k11 2
  let u12 := opp 4 p q12
  let x13 := scaled 3 p (fast3 (Nat.shiftRight (Nat.mul x12 u12) (Nat.mul 73 (Nat.mod k12 2))))
  let q13 := scaled 3 p (fast3 (Nat.mul q12 u12))
  let k13 := Nat.div k12 2
  let u13 := opp 3 p q13
  let x14 := scaled 2 p (fast2 (Nat.shiftRight (Nat.mul x13 u13) (Nat.mul 73 (Nat.mod k13 2))))
  let q14 := scaled 2 p (fast2 (Nat.mul q13 u13))
  let k14 := Nat.div k13 2
  let u14 := opp 2 p q14
  let x15 := scaled 1 p (fast1 (Nat.shiftRight (Nat.mul x14 u14) (Nat.mul 73 (Nat.mod k14 2))))
  let q15 := scaled 1 p (fast1 (Nat.mul q14 u14))
  let k15 := Nat.div k14 2
  let u15 := opp 1 p q15
  let x16 := scaled 0 p (fast0 (Nat.shiftRight (Nat.mul x15 u15) (Nat.mul 73 (Nat.mod k15 2))))
  Nat.mod (Nat.mod x16 B) p
private def r17 (p k q : ℕ) : ℕ :=
  let x0 := 1
  let q0 := q
  let k0 := k
  let u0 := opp 9 p q0
  let x1 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x0 u0) (Nat.mul 73 (Nat.mod k0 2))))
  let q1 := scaled 9 p (fast9 (Nat.mul q0 u0))
  let k1 := Nat.div k0 2
  let u1 := opp 9 p q1
  let x2 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x1 u1) (Nat.mul 73 (Nat.mod k1 2))))
  let q2 := scaled 9 p (fast9 (Nat.mul q1 u1))
  let k2 := Nat.div k1 2
  let u2 := opp 9 p q2
  let x3 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x2 u2) (Nat.mul 73 (Nat.mod k2 2))))
  let q3 := scaled 9 p (fast9 (Nat.mul q2 u2))
  let k3 := Nat.div k2 2
  let u3 := opp 9 p q3
  let x4 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x3 u3) (Nat.mul 73 (Nat.mod k3 2))))
  let q4 := scaled 9 p (fast9 (Nat.mul q3 u3))
  let k4 := Nat.div k3 2
  let u4 := opp 9 p q4
  let x5 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x4 u4) (Nat.mul 73 (Nat.mod k4 2))))
  let q5 := scaled 9 p (fast9 (Nat.mul q4 u4))
  let k5 := Nat.div k4 2
  let u5 := opp 9 p q5
  let x6 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x5 u5) (Nat.mul 73 (Nat.mod k5 2))))
  let q6 := scaled 9 p (fast9 (Nat.mul q5 u5))
  let k6 := Nat.div k5 2
  let u6 := opp 9 p q6
  let x7 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x6 u6) (Nat.mul 73 (Nat.mod k6 2))))
  let q7 := scaled 9 p (fast9 (Nat.mul q6 u6))
  let k7 := Nat.div k6 2
  let u7 := opp 9 p q7
  let x8 := scaled 9 p (fast9 (Nat.shiftRight (Nat.mul x7 u7) (Nat.mul 73 (Nat.mod k7 2))))
  let q8 := scaled 9 p (fast9 (Nat.mul q7 u7))
  let k8 := Nat.div k7 2
  let u8 := opp 9 p q8
  let x9 := scaled 8 p (fast8 (Nat.shiftRight (Nat.mul x8 u8) (Nat.mul 73 (Nat.mod k8 2))))
  let q9 := scaled 8 p (fast8 (Nat.mul q8 u8))
  let k9 := Nat.div k8 2
  let u9 := opp 8 p q9
  let x10 := scaled 7 p (fast7 (Nat.shiftRight (Nat.mul x9 u9) (Nat.mul 73 (Nat.mod k9 2))))
  let q10 := scaled 7 p (fast7 (Nat.mul q9 u9))
  let k10 := Nat.div k9 2
  let u10 := opp 7 p q10
  let x11 := scaled 6 p (fast6 (Nat.shiftRight (Nat.mul x10 u10) (Nat.mul 73 (Nat.mod k10 2))))
  let q11 := scaled 6 p (fast6 (Nat.mul q10 u10))
  let k11 := Nat.div k10 2
  let u11 := opp 6 p q11
  let x12 := scaled 5 p (fast5 (Nat.shiftRight (Nat.mul x11 u11) (Nat.mul 73 (Nat.mod k11 2))))
  let q12 := scaled 5 p (fast5 (Nat.mul q11 u11))
  let k12 := Nat.div k11 2
  let u12 := opp 5 p q12
  let x13 := scaled 4 p (fast4 (Nat.shiftRight (Nat.mul x12 u12) (Nat.mul 73 (Nat.mod k12 2))))
  let q13 := scaled 4 p (fast4 (Nat.mul q12 u12))
  let k13 := Nat.div k12 2
  let u13 := opp 4 p q13
  let x14 := scaled 3 p (fast3 (Nat.shiftRight (Nat.mul x13 u13) (Nat.mul 73 (Nat.mod k13 2))))
  let q14 := scaled 3 p (fast3 (Nat.mul q13 u13))
  let k14 := Nat.div k13 2
  let u14 := opp 3 p q14
  let x15 := scaled 2 p (fast2 (Nat.shiftRight (Nat.mul x14 u14) (Nat.mul 73 (Nat.mod k14 2))))
  let q15 := scaled 2 p (fast2 (Nat.mul q14 u14))
  let k15 := Nat.div k14 2
  let u15 := opp 2 p q15
  let x16 := scaled 1 p (fast1 (Nat.shiftRight (Nat.mul x15 u15) (Nat.mul 73 (Nat.mod k15 2))))
  let q16 := scaled 1 p (fast1 (Nat.mul q15 u15))
  let k16 := Nat.div k15 2
  let u16 := opp 1 p q16
  let x17 := scaled 0 p (fast0 (Nat.shiftRight (Nat.mul x16 u16) (Nat.mul 73 (Nat.mod k16 2))))
  Nat.mod (Nat.mod x17 B) p

private def radix (n : ℕ) : ℕ :=
  if n < 128 then 7 else if n < 181 then 8 else if n < 256 then 8 else 9

private def depth (n : ℕ) : ℕ :=
  if n < 128 then 14 else if n < 181 then 15 else if n < 256 then 16 else 17

private def rapid (n p k q : ℕ) : ℕ :=
  if n < 128 then r14 p k q else if n < 181 then r15 p k q
  else if n < 256 then r16 p k q else r17 p k q

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
private lemma rapid_eq (n p k q : ℕ) :
    rapid n p k q = reci (radix n) p (depth n) k 1 q := by
  unfold rapid radix depth
  split_ifs <;> rfl

private lemma depth_bound {n p : ℕ} (hn : n ≤ 313) (hp : p < n*(n+1)) :
    p < 2^(depth n) := by
  unfold depth
  split_ifs
  · have cap := Nat.mul_le_mul (show n ≤ 127 by omega) (show n+1 ≤ 128 by omega)
    norm_num
    omega
  · have cap := Nat.mul_le_mul (show n ≤ 180 by omega) (show n+1 ≤ 181 by omega)
    norm_num
    omega
  · have cap := Nat.mul_le_mul (show n ≤ 255 by omega) (show n+1 ≤ 256 by omega)
    norm_num
    omega
  · have cap := Nat.mul_le_mul (show n ≤ 313 by omega) (show n+1 ≤ 314 by omega)
    norm_num
    omega

private lemma init_one {p d : ℕ} (hp : 0 < p) :
    Good d p 1 ∧ coded (ZMod p) (2^d) 1 = 1 := by
  have hl (i : ℕ) (hi : 0 < i) : dg 1 i = 0 :=
    dg_vanish (m:=1) (by rw [pow_one]; exact Bgt) hi
  have he : dg 1 0 = 1 := by rw [dg,pow_zero,Nat.div_one,Nat.mod_eq_of_lt Bgt]
  have h : Good d p 1 := by
    refine ⟨fun i => ?_, fun i hi => hl i (lt_of_lt_of_le (pow_pos (by decide : 0 < 2) d) hi)⟩
    cases i with
    | zero => rw [he]; omega
    | succ i => rw [hl _ (by omega)]; omega
  refine ⟨h,?_⟩
  ext i
  rw [coded_coeff _ h.2]
  cases i with
  | zero => simp [he]
  | succ i => rw [hl _ (by omega)]; simp [coeff_one]

private lemma nonsplit {n p q k : ℕ} [Fact p.Prime] (htop : p < 2^(depth n))
    (hp : 2 < p) (hb : p < 2^17)
    (hq : Good (radix n) p q)
    (hdeg : (coded (ZMod p) (2^(radix n)) q).natDegree = n)
    (hk : k < p-1) (hn : p-1 < k+n) (hr : rapid n p k q ≠ 0) :
    ¬ coded (ZMod p) (2^(radix n)) q ∣ (X^(p-1)-1 : (ZMod p)[X]) := by
  rintro ⟨E,hE⟩
  have hd : (X^(p-1)-1 : (ZMod p)[X]).natDegree = p-1 := natDegree_X_pow_sub_C
  rw [hE] at hd
  have hle := hd
  have hnz : coded (ZMod p) (2^(radix n)) q ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0 < _ by rw [hdeg]; omega)
  have hEz : E ≠ 0 := by intro h; rw [h,mul_zero,natDegree_zero] at hd; omega
  rw [natDegree_mul hnz hEz,hdeg] at hle
  have hd0 : 0 < radix n := by unfold radix; split_ifs <;> decide
  have hd9 : radix n ≤ 9 := by unfold radix; split_ifs <;> decide
  have h1 := init_one (d:=radix n) (p:=p) (by omega)
  rw [rapid_eq] at hr
  apply hr
  have hmin : 9 ≤ depth n := by unfold depth; split_ifs <;> decide
  have hm : min (radix n) (depth n) = radix n := by omega
  have hxs : Good (min (radix n) (depth n)) p 1 := hm.symm ▸ h1.1
  have hqs : Good (min (radix n) (depth n)) p q := hm.symm ▸ hq
  apply reci_zero hd0 hd9 hp hb (depth n) k 1 q (by omega) hxs hqs (-E)
  · rw [coeff_neg, coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
  intro i hi
  rw [hm, h1.2, mul_neg, ← hE, coeff_neg, coeff_sub, coeff_X_pow, if_neg (by omega)]
  ring
-- The summand recurrence and evaluator are from @para1lel (credit @caa1982).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/proofs/oeis-a006318.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean#L10-L110 (via LTS Wiki)
private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hdn : d < n := List.mem_range.mp hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma term_mul_fac (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial) =
      (n + k).factorial := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.succ_dvd_centralBinom k)
  have h2k : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    have hcb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← hcat] at hcb
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    calc catalan k * k.factorial * (k + 1).factorial
        = (k + 1) * catalan k * k.factorial * k.factorial := by rw [hfac]; ring
      _ = (2 * k).factorial := hcb
  have hnk := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  rw [show n + k - 2 * k = n - k by omega] at hnk
  calc (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial)
      = (n + k).choose (2 * k) * (catalan k * k.factorial * (k + 1).factorial) * (n - k).factorial := by ring
    _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2k]
    _ = (n + k).factorial := hnk

private lemma term_succ (n k : ℕ) (hk : k < n) :
    (n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2)) := by
  have h1 := term_mul_fac n k (by omega)
  have h2 := term_mul_fac n (k + 1) (by omega)
  have hpos : 0 < (n - k).factorial * k.factorial * (k + 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hsub : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hfk1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfk2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have hfnk : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
  have hmul : ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial)
        = (n - k) * ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) *
            ((n - (k + 1)).factorial * (k + 1).factorial * (k + 2).factorial)) := by
          rw [hsub, hfk2, hfk1]; ring
      _ = (n - k) * (n + (k + 1)).factorial := by rw [h2]
      _ = (n + k + 1) * (n - k) * (n + k).factorial := by rw [hfnk]; ring
      _ = ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial) := by rw [← h1]; ring
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

private def schroderLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, t, acc =>
    let t' := t * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2))
    schroderLoop n steps (k + 1) t' (acc + t')

private def schroderFast (n : ℕ) : ℕ :=
  schroderLoop n n 0 1 1

private lemma schroderLoop_eq (n : ℕ) :
    ∀ steps k acc, k + steps ≤ n →
      schroderLoop n steps k ((n + k).choose (2 * k) * catalan k) acc =
        acc + ∑ j ∈ Finset.Ico (k + 1) (k + steps + 1), (n + j).choose (2 * j) * catalan j := by
  intro steps
  induction steps with
  | zero =>
    intro k acc _
    simp [schroderLoop]
  | succ steps ih =>
    intro k acc hle
    unfold schroderLoop
    rw [← term_succ n k (by omega)]
    rw [ih (k + 1) _ (by omega)]
    rw [show Finset.Ico (k + 1) (k + (steps + 1) + 1) =
          insert (k + 1) (Finset.Ico (k + 1 + 1) (k + 1 + steps + 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    omega

private lemma schroderFast_eq (n : ℕ) : schroderFast n = schroder n := by
  unfold schroderFast schroder
  have h0 : (n + 0).choose (2 * 0) * catalan 0 = 1 := by simp [catalan_zero]
  have hloop := schroderLoop_eq n n 0 1 (by omega)
  rw [h0] at hloop
  rw [hloop, zero_add, zero_add]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), h0]

-- Degree calculation from @mushfique-dgist.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/oeis-a006318.R1.H1.R1.H2.R1.H1.R1.lean#L42-L62 (via LTS Wiki)
private lemma sch_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma sch_degree (p n : ℕ) [Fact p.Prime] : (schroderPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold schroderPoly
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [sch_coeff p n n le_rfl]
    simp [schroder]

private def layers : ℕ → ℕ
 | 0 => 0x200000000000000000200000000000000000300000000000000000580000000000000000b400000000000000018a00000000000000038700000000000000085b80000000000000144e400000000000003251200000000000007eacb0000000000001431618000000000003410f9400000000000077f31a00000000000036da0f0000000000002cc3778000000000002b623c4000000000000dfac22000000000000e561930000000000007366fd800000000000229c4740000000000016618aa000000000000e3259700000000000000845380000000000033534a4000000000001235932000000000000f4c65b00000000000035f3d980000000000019cb75400000000000009363a00000000000072c81f0000000000005e1def8000000000003f10f84000000000000057042000000000000463b2300000000000068aaf58000000000001108034000000000000aa8fca000000000000fbe3a70000000000005fe34b8000000000002104c64000000000000b8b55200000000000042a1eb0000000000001bdf51800000000000347b71400000000000127e95a00000000000065da2f0000000000006aa7678000000000001a58344000000000000dd6c62000000000000309cb30000000000007e63ed800000000000228f3f4000000000000fd86ea000000000000a24db700000000000014bd438000000000003474c24000000000000d35972000000000000f98d7b000000000000148bc9800000000000236ced4000000000001902c7a00000000000056203f00000000000070f7df8000000000003883f04000000000000abc0820000000000008e96430000000000001b29e5800000000000227dfb4000000000001771e0a0000000000005273c70000000000004daa3b8000000000000cef3e40000000000007b65920000000000004d990b00000000000026914180000000000031ebe94000000000001861f9a0000000000003daa4f00000000000077a75780000000000000e02c4000000000000cc8ca2000000000000c637d30000000000000d94dd800000000000202037400000000000057752a000000000000cc65d70000000000001142338000000000000dc03a4000000000001f0f9b20000000000003ed49b0000000000003087b9800000000000274465400000000000115e2ba000000000000ea885f0000000000000d4dcf80000000000016b8e84000000000000f3f0c20000000000005991630000000000002c3cd58000000000003ec1f3400000000000046ac4a0000000000003433e70000000000005e1d2b8000000000002e33b64000000000000ec35d200000000000039502b00000000000009073180000000000016c26140000000000015395da0000000000001eca6f000000000000688347800000000000295a2440000000000016e0ce200000000000086b2f300000000000075b9cd80000000000005af2f400000000000194e36a00000000000031edf70000000000004ad3238000000000000995b24000000000000dd39f2000000000000b51bbb0000000000001ea7a98000000000002fb1dd40000000000019b58fa000000000000b0807f00000000000007dfbf800000000000040fe040000000000015f0102000000000000e7ac8300000000000030a3c58000000000003033eb40000000000017a3a8a00000000000011a40700000000000025fc1b8000000000002f322e40000000000012c2612000000000000d6474b0000000000001801218000000000000d5ed94000000000000d14c1a000000000000a9ba8f00000000000051fb378000000000001e261c400000000000102ed22000000000000128e130000000000000b92bd8000000000003d9c27400000000000156d1aa000000000000e3661700000000000016301380000000000032552a4000000000001791a320000000000000ce2db00000000000073ab998000000000000715554000000000000a18f3a00000000000068889f000000000000356daf8000000000002ae8d84000000000001edf1420000000000003967a30000000000003d1eb58000000000000133e34000000000001f2c8ca0000000000009b44270000000000003a070b8000000000003a4aa64000000000001dc3652000000000000b4fe6b000000000000283f118000000000000021514000000000000c0425a000000000000befaaf00000000000048cf2780000000000029a41440000000000014c2d62000000000000ca493300000000000023dfad80000000000032471f4000000000000be3fea000000000000314e37000000000000481903800000000000125ea24000000000001259a72000000000000b6a9fb00000000000044538980000000000037cecd400000000000029857a0000000000001320bf0000000000006ab79f80000000000035a3d0400000000000021c1820000000000000f42c3000000000000666da58000000000003c21db400000000000111570a000000000000c194470000000000002efdfb80000000000039dd1e40000000000011d669200000000000025f58b0000000000000e81018000000000001969c9400000000000061789a0000000000007f0acf00000000000061bf1780000000000016340c40000000000018acda2000000000000ce645300000000000013609d8000000000000e101740000000000016c2e2a000000000000ac2657000000000000354df380000000000034121a4000000000000c3bab2000000000000e2f11b000000000000255f798000000000000c3e454000000000000b43bba000000000000f0c8df0000000000007c7d8f8000000000000ea0c84000000000000fb71c2000000000000e9bde30000000000004150958000000000002b5dd34000000000000b6e54a000000000000b5146700000000000019a0eb800000000000184996400000000000090b6d200000000000039acab0000000000001f86f1800000000000039841400000000000175eeda0000000000004a6aef000000000000318b078000000000002e360440000000000007fcde2000000000000ff5f730000000000002ed58d8000000000003b570f4000000000001819c6a000000000000246e77000000000000328ee380000000000021cf924000000000000b47af200000000000082383b0000000000002b8f698000000000000ec3bd400000000000142b1fa0000000000008200ff0000000000003f7f7f800000000000203fc04000000000000fc02020000000000000959030000000000006287858000000000001947cb400000000000144738a000000000000e644870000000000000eafdb8000000000003ff00e4000000000001572712000000000000c0a3cb0000000000003010e1800000000000290cb940000000000003ea51a000000000000c19b0f0000000000004cf2f78000000000003c09fc40000000000006c2e22000000000000fdba930000000000004afe7d800000000000247c0740000000000019f8aaa000000000000aaa697000000000000149bd380000000000025f70a4000000000000d8db3200000000000044ff5b0000000000006ba35980000000000009bf35400000000000155e83a00000000000087491f000000000000087d6f80000000000014e0b840000000000002472420000000000006e94230000000000005ed275800000000000103fc340000000000019b01ca00000000000005a4a700000000000022eacb8000000000001b3086400000000000011b7520000000000004b5aeb00000000000014ded180000000000034273140000000000017c9b5a000000000000c51b2f00000000000048b6e78000000000000a0ff4400000000000110ee6200000000000029f5b30000000000003c9b6d80000000000033deff4000000000000e6f8ea0000000000008f4eb70000000000003034c38000000000000ae882400000000000091db72
 | 1 => 0x400000000000000000b00000000000000001d40000000000000004de000000000000000d040000000000000022f1000000000000005e3340000000000000feede0000000000002b44e000000000000075e0b48000000000004210ebc00000000000324b14c0000000000016f2f80000000000000cf50f700000000000023cfdb0000000000001ab8c0a00000000000141960a00000000000098a15c0000000000000f91654000000000003e4181c0000000000017732e40000000000001729df80000000000061f20e800000000000180ffa60000000000004ade26000000000000f545d18000000000002c83088000000000000641f4e00000000000157bd04000000000000fb960900000000000023225dc0000000000015da4100000000000007358df00000000000033a28500000000000013077e80000000000020c5dba0000000000018565360000000000006aeb0180000000000003274c80000000000005b64e6000000000000c5c39c000000000000d312b00000000000006bc048000000000000348b8da0000000000015880ae00000000000039184b800000000000352ee800000000000034dfcfa0000000000013cf629000000000000691ac48000000000001a65c400000000000007fe7480000000000006f4a42000000000000c4821400000000000047ceb50000000000002c18940000000000001720c000000000000003b9d6d00000000000036763b0000000000003d9298e00000000000108f0ee000000000000662b0080000000000031e2ec00000000000009fd3980000000000008c8abc000000000000c4f4000000000000001390178000000000001609fa000000000000127087d000000000000aa59de800000000000335fe4c00000000000399d06000000000000147fe75000000000000c53315800000000000736704400000000000290c7d4000000000000a0147f00000000000006e79a80000000000058cab30000000000002ba262e0000000000013d5d14000000000000b746378000000000003c5ed240000000000032c664c0000000000011cfd380000000000005e47b70000000000004da5df8000000000002e4c28e00000000000042066b0000000000007f3d3a0000000000002bdfc7c00000000000093dbd6000000000001aa2a700000000000001799758000000000001e3bab4000000000002b33294000000000001a8439d0000000000007dbbcd800000000000297ed70000000000003b62afc000000000000914727000000000000577fdd800000000000288d2bc0000000000001f5cf800000000000070b5b50000000000008d373b8000000000005a14228000000000002d37b64000000000000ef84d5000000000000efdf0e800000000000011f83400000000000107af2200000000000152647d000000000000f363f30000000000006bffcdc000000000003a610ee000000000000fc93760000000000002ff78a00000000000033773f00000000000033e98bc000000000001d6a4740000000000005f3fb48000000000001f0f2740000000000035eaeec0000000000012d56e9000000000000b4749a0000000000006c045780000000000033c4c840000000000015fe08c000000000000a3569e8000000000007c1b850000000000002995a860000000000006ba01800000000000072d7808000000000001813fc0000000000001da13080000000000010d2286000000000000a4704b0000000000002b8b6a0000000000002d20bc80000000000019efb3c00000000000029c9cc8000000000007dcb344000000000001cda6820000000000002d5f2b000000000000e54b54800000000000671a8700000000000021215420000000000013d6a0300000000000065f003000000000000394f0a800000000000128182e00000000000170523300000000000029444d00000000000004d49b40000000000005be7cc0000000000002b7aa7000000000000f5f2ae800000000000147332c000000000001dfe2000000000000005d54af0000000000004dc2268000000000005342dcc000000000001333606000000000001e0020b0000000000001aad01000000000000395bc9c000000000002252bf40000000000006f67c1000000000000ea346580000000000015d638000000000000049c264000000000001cfe0b50000000000008d31598000000000003214710000000000000dbce32000000000001fc4109000000000000e19c3c80000000000072770ac000000000000300dfe0000000000011387020000000000004bd7530000000000005b57a14000000000001cc814e000000000001cc6d9a0000000000009c4bcc00000000000067abd1c00000000000233773e000000000000eb2e2d000000000000d9446a0000000000003c232ec0000000000027b7744000000000001c2085d00000000000042ff3c000000000000559446c00000000000145b82e000000000000edc7d90000000000007c7ddc0000000000006a577780000000000004dab6c000000000000a610c40000000000009ed9420000000000001768734000000000002c246c60000000000009c7e7500000000000090d40900000000000062884c80000000000021bb06e000000000001e5eb3d000000000000df1cef80000000000052b7ec00000000000007257c40000000000003b947100000000000051af728000000000005e020d0000000000002d62a6a000000000001059d49000000000000767c32800000000000435ba640000000000036cb86400000000000087387400000000000041c5648000000000003a0176c0000000000016333c6000000000000d68830000000000000ddf67b0000000000001a5d330000000000002d0b762000000000000b6c7bc0000000000004c3c590000000000001f160680000000000017b4dc0000000000000ab76480000000000004eac5400000000000043db9cc00000000000174d2c600000000000103e7ab0000000000000eea640000000000001e903cc000000000003da8dc60000000000002fb43c00000000000082707a8000000000001dbd2e0000000000003ef11700000000000018199f500000000000019842c80000000000007676340000000000023a3e72000000000000a4f9640000000000002f781c8000000000000d8d040000000000001ac1e46000000000000de9e3100000000000087718200000000000072845a0000000000000d222bc0000000000019cdc1d000000000000860b670000000000002f041240000000000018d8190000000000001f8cd910000000000001a631600000000000003fd29800000000000188db3a000000000001e7e1320000000000002d94690000000000000042028000000000000205d88000000000000fd8444000000000000f4a7938000000000003fe274800000000000355343e0000000000007803dd000000000000f451910000000000001cc7ce000000000000153d7720000000000019ecd980000000000001d9f240000000000003005084000000000001ba68d200000000000130de670000000000005ef5a400000000000000dae8000000000000184e06e0000000000013b7e1b000000000000d90b5c8000000000006f8d958000000000003d1e4b8000000000000c35e81000000000000ba8a0e00000000000078b4f10000000000002273afc000000000001e9d81f0000000000006fc491000000000000774fb680000000000002ef05e0000000000008543690000000000004208ce800000000000591411000000000000316cd96000000000001e394af
 | 2 => 0x800000000000000001a00000000000000004b0000000000000000d000000000000000023ec0000000000000063480000000000000112e000000000000002fa4f8000000000000845754000000000001702608000000000000018de10000000000002ca84f000000000000355e0a000000000000033e80c0000000000004a381a000000000000b66c48000000000000472ee4c000000000001d395f200000000000089682a00000000000092376080000000000064c6c08000000000000eef3160000000000001022ac000000000000c5ea718000000000006b6939c00000000000060037200000000000150556d000000000000dad9d18000000000004975408000000000001068774000000000000e833ad000000000000bffdc48000000000006e2d424000000000000a415d8000000000001843be7000000000000a3462a00000000000007c567400000000000267c82c00000000000005d888000000000000bb75238000000000007fcc960000000000003d0c666000000000001eaace3000000000000432f0380000000000079428040000000000037fab500000000000003aa9b4000000000000b8f8370000000000004bf5ce8000000000002232d1c000000000001fb37d500000000000026f05d0000000000005557fa80000000000009cab5200000000000049a5b300000000000044e3b900000000000029127dc0000000000015632e000000000000189bbd900000000000091ed4c000000000000339de58000000000003970f28000000000001806d5f000000000000bbb18f8000000000003e1b60400000000000063e4d200000000000003570b00000000000048e9dc0000000000007926218000000000002054dfa000000000001fbe441000000000000103a3100000000000004ea91c000000000002ce611a0000000000009f93eb000000000000a572d40000000000001d15354000000000001d580dc0000000000019179a100000000000053b962000000000000361385c000000000001ddd2ac0000000000010048a00000000000009c48b900000000000077290a800000000000191911e0000000000012d113b00000000000042d4e40000000000005245ed8000000000000f74ad0000000000000f9ffae0000000000003f609800000000000053c16c8000000000002d87c3e00000000000056e61900000000000015cbda8000000000003b63d50000000000000626bf00000000000008ba773000000000000f63cec0000000000000f7373c0000000000031b6f360000000000017fa860000000000000d98c6d8000000000005354be40000000000004f0cc60000000000005de39b00000000000022663b800000000000465bf7c0000000000007cf63c000000000000f0bf3b0000000000002322f50000000000005127148000000000000f7103c0000000000000ee266000000000000ad6fb2800000000000124af980000000000031fc64e0000000000004a125900000000000093a8d80000000000001190c40000000000000ab42340000000000011d60b400000000000059b38200000000000001e22380000000000032a048c000000000000a60ccf000000000000875b2f800000000000101ae10000000000003bd79d6000000000000f7e1c90000000000008219b680000000000057001cc000000000001fc025400000000000048df990000000000000502280000000000005835294000000000000356b660000000000002808960000000000004a79ac8000000000006c885b800000000000318573e000000000000cd1d24000000000000231ebc000000000000360e82c000000000003d380c6000000000000e685e500000000000009461c000000000000358edd80000000000017d2d8c0000000000019b231b0000000000000b8e3a8000000000003a6e0f40000000000010ee30c000000000000c458b200000000000010f53d8000000000007561a6c000000000000a8f400000000000001d480020000000000000116e880000000000024e5628000000000001c39b280000000000012a8f3b00000000000051f5b680000000000079729380000000000018558020000000000004d11b1000000000000cdf621800000000000061746000000000000246a32200000000000102dd17000000000000f91b3f8000000000004d0ef000000000000037ae3620000000000012cdaa0000000000000a464f60000000000001b8f18c000000000000ed4172000000000000d49d93000000000000165766000000000000379229c00000000000039462c000000000000218b430000000000009c48d7000000000000375c7a0000000000003eb00980000000000011a601f00000000000028aae90000000000004947d4400000000000112bd8a0000000000001b00380000000000007f04890000000000003adc92400000000000197c8e6000000000000aa1b48000000000000ff7aed00000000000007b456800000000000290a1680000000000016a812200000000000015accb80000000000030e43580000000000014e222800000000000150164f0000000000006109908000000000005a11f30000000000003096124000000000000049e03000000000000e03a0100000000000007e17b800000000000218757600000000000012d01500000000000060e25600000000000077d2968000000000000d473d8000000000001b14d3e0000000000003f332f000000000000617186c000000000000958f160000000000013f11ce0000000000003d09db000000000000512b9cc0000000000012c062e000000000001635361000000000000240832000000000000119ef14000000000000d9288c000000000001ac6cb6000000000000c9fdff8000000000002459148000000000000e3ab8400000000000143a5f80000000000006ede338000000000000230f1c000000000000d422be00000000000193c3e800000000000098924500000000000039735f80000000000026065fa0000000000010a8934000000000000f97d240000000000000084d54000000000003d5c68200000000000053b7c40000000000007fdd8f80000000000026d80380000000000013cbc10000000000000724c60000000000000b5733e8000000000002025e2c0000000000037451100000000000008dd74e000000000000081ce70000000000000cc8a58000000000000db9d06000000000000a8367700000000000017b2bf0000000000007d1c778000000000003ef4ce6000000000000fa47e0000000000000d4c28f80000000000028b7c8400000000000038887200000000000164a3250000000000001085ca0000000000007514410000000000001ca5f9e000000000001d638020000000000004165480000000000005b1b2a0000000000001c5a1700000000000015ea167000000000000dc17860000000000006d9eb480000000000005186a000000000000193c036000000000000216d5600000000000003b10a00000000000022a3c34000000000000209f4c0000000000000348d28000000000003ec846c000000000001f1e7fc000000000001dfc4b500000000000072e6df80000000000009cfb7c00000000000258143a0000000000009b8cfc00000000000007f86580000000000038aab340000000000032ddff4000000000001218919
 | 3 => 0x200000000000000000580000000000000000f80000000000000002ba0000000000000007a2000000000000001563800000000000003bff80000000000000a87440000000000001d962d0000000000005337138000000000006a3e1180000000000013e2e1e00000000000045cfd90000000000000874408000000000001835258000000000003f30e8e000000000000565ad7000000000000b332430000000000003833318000000000002eb26fe0000000000009270550000000000009da4fe00000000000032c29240000000000013fd114000000000000a84e390000000000005ac4740000000000000185a68000000000003faa3ac0000000000006ea47b0000000000001489f58000000000005fcefcc00000000000289269c00000000000018a6880000000000006c51d30000000000002c9b15c00000000000020c9ea000000000001bccbd30000000000001d29d0000000000000006f54000000000000229d89a000000000000918a76000000000000f3c461800000000000283c0e000000000000180b72a000000000000a9d17c0000000000008d889f000000000000616092800000000000145a46e000000000000abb33c000000000000ae685f00000000000073ea9a000000000000046581e000000000000e03b93000000000000115c958000000000000452a2800000000000191853e000000000000a0d658000000000000aef0218000000000001a9397800000000000118a0e600000000000147ebba0000000000004bb2c10000000000007820cac00000000000088df5e000000000000d76d86000000000000538d718000000000002a56210000000000001d730d0000000000000f9987f0000000000008366358000000000000f4c4200000000000009ab6d4000000000001372be10000000000009de61e0000000000000b0a8b800000000000294080e0000000000016383c1000000000000b9da74000000000000042a86c000000000003ff3c4a000000000000c516f700000000000052df9e0000000000004f56a74000000000000b4a286000000000001869c9a000000000000c6c2178000000000002a68d3400000000000301a4cc0000000000012180a2000000000000408a128000000000001cc7c44000000000000bb389c00000000000040b11d0000000000002943c9800000000000668cbdc000000000000e2e87c0000000000004b36c100000000000094168a00000000000007bfa740000000000035af1ea000000000000c667cf00000000000052d103800000000000107efb0000000000001d29a24000000000000280a9b000000000000c43c1200000000000064d442c000000000002161dce000000000001c713f9000000000000ab1f680000000000006749af40000000000018a6f0a000000000000db69e4000000000000f6aeea80000000000024369380000000000036d92a0000000000000e81d8e000000000000e4911a00000000000038ff5900000000000016f116000000000000094cca3000000000000fcfd9200000000000068ba4cc000000000002d521b2000000000001a5a8ae000000000000a2465c000000000000239f51c000000000001cb1306000000000001863ff4000000000000f1a04c00000000000033ef23800000000000352fd7600000000000115eb450000000000000bd563800000000000581665c00000000000275db92000000000000814f430000000000006c8f990000000000001ae496c000000000002f0548e000000000001f2b6af00000000000039f4a4800000000000291ac7800000000000188002400000000000017971c00000000000098974f0000000000000f17a94000000000001b300c6000000000001706ad7000000000000701c238000000000004b55474000000000003c4a8f400000000000060bff10000000000009274378000000000007f758b000000000000195796c0000000000003799f9000000000000a0e15a8000000000004f2fe44000000000000d67ace0000000000000746160000000000002fa0b1000000000000190f6c000000000000120cd9c00000000000118276b0000000000009186eb800000000000035bdc4000000000002be4d5e0000000000018369630000000000000d6a3d8000000000002c49018000000000001b6d7320000000000012944880000000000003973d68000000000002f686ec0000000000020baf72000000000001976d0100000000000042983d80000000000041f4960000000000002ea672c0000000000019d090a0000000000004d3c6f00000000000043d47b8000000000001f72668000000000001b0f2120000000000007c578c8000000000006fde1d4000000000000ff6f6600000000000184e4b0000000000000749a9b800000000000478c4f4000000000002c811b60000000000018a415e000000000000a5e0468000000000003dedf5400000000000119a29800000000000176868e000000000000f58a2a8000000000002f6f95c000000000000f6c6ce0000000000011094b400000000000095330b8000000000005ba4d0c0000000000026b15a400000000000025f255000000000000bd84cc8000000000004ed5ae4000000000003006c1e0000000000003a7d9e000000000000200ffc00000000000046230040000000000037f6b34000000000001bca74e000000000000e701db00000000000065979140000000000032075c4000000000000613956000000000000c956500000000000002c970bc000000000003a32304000000000000f0382b000000000000f871b1000000000000341d33400000000000293ffa80000000000006b61dc000000000000cba5f280000000000059119ec00000000000305afee000000000001e410e00000000000003a5b8b000000000000609e5b8000000000000cb8186000000000001207a760000000000002d25080000000000000518524000000000001381118000000000001176105000000000000e53afa80000000000025e21800000000000021d77d00000000000000bdb56000000000000d37a918000000000006fe1e74000000000002b52bf8000000000000c641a70000000000009ea3018000000000004f2f4d800000000000351b7fa00000000000188197900000000000085165e0000000000000399bf000000000000061e3460000000000013283eb00000000000080c4890000000000006c75e5c0000000000000670aa00000000000140ca560000000000008c4fd90000000000005838bdc0000000000039c766000000000000135b4ea0000000000003f01bb8000000000004b8752c000000000001133d0e000000000000ed47330000000000008cfca60000000000003833180000000000000d94ab40000000000013bdfaf00000000000064de26000000000000789af20000000000000beb7ea000000000000519eb600000000000060627d0000000000005ea816400000000000378b6900000000000008b7016000000000000e94d7a0000000000000d674080000000000008d5066000000000001c8dded
 | 4 => 0x400000000000000001400000000000000003a0000000000000000a40000000000000001cf00000000000000051c000000000000000e71d000000000000028db6000000000000073a1ec0000000000014771920000000000019fbdeb00000000000045ec7680000000000022ed744000000000002d0b1600000000000014bbf790000000000009414ea0000000000006f2619c000000000002ea32cc0000000000005d396000000000000046f75c8000000000006db2050000000000002e9994a0000000000008a084300000000000073f7718000000000004bb5dd8000000000001b818560000000000010012d000000000000083028e00000000000048d2ff4000000000002eafc160000000000011442160000000000001cc33b8000000000003c5a100000000000003994332000000000000e997a10000000000004351bc8000000000000c5ced80000000000037c050c00000000000106f9ed00000000000035e52e8000000000003ad4bc0000000000000606f6c000000000000b62afe000000000000f8f9ee80000000000000c0d080000000000024ff31a000000000000f178f1000000000000b255ad80000000000036aa0800000000000038443c2000000000000b42546000000000000b0836200000000000001a2f680000000000035c81960000000000018464f3000000000000749e3e0000000000005e42ce8000000000001be0f5a00000000000040136e00000000000053a5900000000000005cafe2c000000000002f2565a0000000000000b1c360000000000003e804380000000000072a497c0000000000021f2132000000000000ae575a00000000000025e5b000000000000035c04c8000000000001552e5e00000000000005c8210000000000004ebe970000000000001ba1fbc000000000003d0358e0000000000000b11770000000000005775360000000000004065624000000000001c3f688000000000000ec08a8000000000000dcd7488000000000005e37cc000000000000053782600000000000019d061000000000000d561978000000000000856f88000000000002799ad800000000000190e0ac0000000000000439d90000000000007ef4aec0000000000033b08900000000000015c46a1000000000000c7968d8000000000005a121dc000000000002d22b10000000000001e83e780000000000009e091800000000000027a37b40000000000011b4b4a000000000001c35576000000000000ab45ae00000000000053509c40000000000004996aa000000000001c1acbe0000000000002a762a8000000000006670b54000000000002afacb200000000000016e863000000000000ccb400000000000000171118000000000000252c4f00000000000007bd5d0000000000000ca46d2000000000000620426c000000000003273a1e0000000000009d427e0000000000008fbe978000000000001c9ce80000000000003c1b9f8000000000000ba21ee00000000000020fb8a80000000000041a10e8000000000001f13128000000000000d6d4f1000000000000b4edca0000000000005e5591c000000000000fa8c5e0000000000001efe560000000000001a22ae800000000000543fbc0000000000000d4a7b6000000000001ef7cae000000000000e53d330000000000006c7593800000000000326ae72000000000001b23fbf00000000000028efb7000000000000756ed14000000000000f124c200000000000161f0f8000000000000c03fc08000000000005a91650000000000000659030000000000001039c40000000000000929dc70000000000002216f2c00000000000290109c000000000001863d7f00000000000058ac400000000000002fe79500000000000001103d6000000000000f4ace7000000000000b4af108000000000000b62878000000000003c3bdcc000000000001a39f7b000000000000c99fe28000000000005101448000000000002e5a7d20000000000015207740000000000007e8a808000000000007e09ac4000000000003305ed6000000000000fbd401000000000000037bde8000000000002318b10000000000002983364000000000001ac54fb000000000000033e1f0000000000002d5fdfc000000000001f9ae7e000000000000582170000000000000949b6f0000000000004a550ac000000000002cb98ca00000000000143eb6700000000000050454b0000000000002770a200000000000034416a4000000000000e16b58000000000000de20758000000000001e5164800000000000150cad8000000000000aee96a0000000000007163bf800000000000200aa3c0000000000011c5b400000000000015693990000000000007e5eea00000000000019170900000000000006cae740000000000017e6b68000000000000bc3e81800000000000605016c00000000000103d4b2000000000000dbeeb30000000000008b7f478000000000006661538000000000002eebe6800000000000162f38300000000000055f2dd00000000000025fdc080000000000013b14f40000000000007945d00000000000003cf60280000000000038576c80000000000018f31cc0000000000000945c3000000000000293c9800000000000051106c4000000000000c3e57000000000000003c288000000000000b0a695800000000000276b040000000000001a5a3f4000000000000d6a8a0000000000000fd5ebd80000000000037c987c000000000000bd4d4c000000000000486d590000000000001b247a0000000000007084b0c000000000000609910000000000001b2145d000000000000c6254c8000000000007a40af4000000000000357a1c000000000001e9793c000000000000a8042f0000000000004a5e46c000000000000cf3ab600000000000153047b000000000000fea239000000000000054ebec0000000000001280a400000000000053eef2000000000000f05d788000000000004bac808000000000000d88c78000000000000b1dd47000000000000306c99800000000000264fd30000000000002454b20000000000000babb12000000000000bcadfc0000000000004a3a4a00000000000037432380000000000008311ff00000000000010b3d9000000000000563dbec000000000003fab3da000000000000fe02660000000000008cb9ae8000000000007a5df40000000000002a19080000000000000a1cb2f00000000000026d6fd0000000000007f17c64000000000002ca992400000000000070796600000000000016000e8000000000007ff06f800000000000097b1280000000000016abbb00000000000003bb03c000000000000275aad8000000000001e0364e00000000000119d97f0000000000006bae85000000000000731780c0000000000026e0122000000000000cc4a24
 | 5 => 0x100000000000000000500000000000000000e80000000000000002940000000000000007550000000000000014d4800000000000003b3040000000000000a83fe0000000000001de74e000000000000551228000000000000721b13c0000000000031451f2000000000000b0a0260000000000008ab6a88000000000002cc0ad400000000000386df5e0000000000018aaa6a000000000000b2686d8000000000006d8498c0000000000019a9f40000000000000fdd3bc000000000000e3dcc380000000000058b8e6c0000000000038a00da000000000001b20a2200000000000026bc678000000000000e6360c000000000002ce44b0000000000001186daf00000000000039ba4480000000000061ea620000000000003c0d58e0000000000016c8d68000000000000a326bd00000000000047a017c0000000000033c0716000000000000a8ee28000000000000168ff88000000000001c82c10000000000002356d88000000000001fb93f00000000000001be7168000000000000b789b400000000000362c3d000000000000056a0700000000000007b64bd0000000000004ad223000000000000192d536000000000001843ee1000000000000d6e4960000000000002be35f0000000000002731ffe0000000000013d39610000000000003a9e5c0000000000001932fa80000000000010db320000000000001067dbd000000000000057fe68000000000007bd7660000000000003137faa000000000001a4ded40000000000008293d8800000000000358cc740000000000027cef54000000000000fa3c490000000000001effc7800000000000653d740000000000002b45ff2000000000000d0b707000000000000258a1c0000000000003a467a0000000000003b1ecfc00000000000165c6b90000000000008a5ad68000000000006dda4f00000000000004afa3e000000000000196f840000000000002b7048800000000000207052000000000000104f8f6000000000000f249e100000000000022e84700000000000060187fc0000000000032f5bc400000000000197497e000000000000f89a38800000000000657dabc00000000000152bdd00000000000007957960000000000000c59220000000000005c49d7800000000000340dcca0000000000005b673f0000000000002952b880000000000040dda7c000000000002bc707a0000000000005f788a000000000000de229f00000000000027614d80000000000026b1a8a00000000000137ad7c000000000000b1f8c80000000000005f7004c000000000003a88808000000000001d35b0c0000000000001cdc4b00000000000044b8c0400000000000124815e0000000000000bbe2c000000000000f764d58000000000005eda54800000000000392ccbc000000000000a0402f00000000000071e0df00000000000066aa8c40000000000013074ae000000000001e9d7e800000000000041ee5c800000000000038eb2400000000000120f1de000000000001ec462000000000000072a0da8000000000001d7020c000000000003ea600c00000000000151a85e0000000000007f62fd0000000000003f6f3b80000000000020f18960000000000017b187a000000000000afcb2e8000000000000154d20000000000003dbdf940000000000009fc552000000000000eb33058000000000006a7337c000000000001f64c52000000000001e877d8000000000000f8a90e00000000000045f1b5c000000000002e31d3800000000000135928d000000000000f364388000000000006cf305c000000000000cfc776000000000001d4b199000000000000f99132800000000000144f798000000000002072eb000000000000138adbd000000000000da159d0000000000005a8a4640000000000015199680000000000006ab6210000000000004ecfd3000000000000169754c000000000000f19efc0000000000009b2ef00000000000008dd74b000000000000712bc7000000000000084d57c00000000000125e4da00000000000064fb1780000000000010d4848000000000001c7d4e6000000000000b01858000000000000642915000000000000523591400000000000328d5f4000000000001fc348b0000000000002d3424800000000000615a6cc000000000001b3aa18000000000001eef5b8000000000000c199840000000000003e71f34000000000003ab116e000000000001f61528000000000000e6c6660000000000000a926780000000000021e41c8000000000001d7d405000000000000ac5c550000000000003bfb61c00000000000146a06c00000000000091343d000000000000e2eca280000000000072455f80000000000034d20360000000000013e8f0d000000000000bc0488000000000000366251c000000000000b3c110000000000001b17b2e00000000000051200180000000000068e87fc00000000000162423600000000000011297e0000000000007edc14000000000000085c26800000000000002b5f2000000000000e0fdf500000000000046fea60000000000007ca5ba4000000000002178938000000000000d373be000000000000ea71220000000000007ea5560000000000002d6d2760000000000018b044a000000000000e994280000000000004893cac00000000000212e55000000000000091a21c0000000000000f92788000000000005e83918000000000003e14d520000000000009aa6c6000000000000cc795e0000000000003bcd918000000000001cb39e0000000000001c37fdf0000000000005ffc3f8000000000001b43cc80000000000039272de000000000000f4d58600000000000063c1100000000000000ca640800000000000326cfc2000000000000047ab5000000000000b172de8000000000006b77fc0000000000003be33e8000000000001539ee400000000000089d4080000000000003ca4cf0000000000001c305100000000000008e05cd0000000000001b3f910000000000001ae57d400000000000075980a00000000000086c796000000000000045eb0800000000000061174c000000000001c056660000000000000d98b30000000000000cacda8000000000001982a780000000000039473e2000000000000c1599800000000000065f0090000000000001a8c7ac000000000000dbb770000000000000b3504d000000000000e797608000000000001f849c8000000000003943a16000000000001220335000000000000bcbafe00000000000027f890400000000000185a2ba000000000000d7c4f3
 | 6 => 0x400000000000000001400000000000000003d0000000000000000ae8000000000000001f200000000000000058be00000000000000fd1700000000000002d1fc800000000000080c3380000000000016f8872000000000000195d07000000000000b4eba30000000000007153ad0000000000000f9a9d800000000000017059c0000000000009cc5a480000000000004c20f80000000000007154d2000000000000546a130000000000007aa8aa0000000000000be9abc000000000000dcebe00000000000018cd7eb0000000000009a789f00000000000014c6d4c0000000000008dcc34000000000000963bbc0000000000007fabe50000000000004edeea8000000000002d0126200000000000147e769000000000000eebb0a00000000000009964e000000000000267046e0000000000000888e70000000000001f45d5800000000000790fb9000000000000201afe8000000000000eb3819000000000000e3b58f8000000000002aa0bf80000000000032a44a6000000000001fa57d5000000000000b9ee578000000000004e8831000000000000227d6900000000000019f1663000000000000ec41f58000000000005adc108000000000003d6031c0000000000019b152d000000000000a116fe0000000000001249698000000000002c74a220000000000003033a30000000000004adacb8000000000006ececb000000000000012900200000000000032bc8c0000000000002dec670000000000006b35db80000000000005829fc0000000000000d610700000000000014288d0000000000001b800a40000000000012927f800000000000197717100000000000054630000000000000028312ec000000000002ac6af6000000000001d302b300000000000039a1110000000000005e7353c0000000000032ccb54000000000000a13f0b000000000000e5faa00000000000002318db80000000000008690da00000000000158f0b200000000000014bc8b00000000000063ca2640000000000032a4b82000000000000b4df060000000000009bc7ab8000000000006bd0ccc000000000001b51848000000000000e66a1d000000000000ff27aa00000000000045dd808000000000002ddd9a6000000000000f06d7c000000000000de3c8380000000000025a7b900000000000031a4bee000000000001e5511c000000000000ede0d500000000000004b0acc000000000001becfba000000000000012a52000000000000474a0780000000000020e4cc000000000000345bcca0000000000005b3bba0000000000001cc7700000000000006ce12a0000000000002d25544000000000000a2f6b500000000000040a9420000000000006131120000000000000f4ff000000000000007de6100000000000005320d300000000000013f5198000000000000bd10020000000000010670cc000000000000678bfb8000000000002d22964000000000001df9866000000000001e6fd5e0000000000009bfa9100000000000055939d000000000000011b86800000000000104fab00000000000001a33c5000000000000218540c0000000000015309ce0000000000015a41c500000000000043f0440000000000003502fc00000000000005738e0000000000001820d12000000000000d21cda0000000000005af7e74000000000000d211e600000000000177ae650000000000000e856a00000000000061ecdc4000000000003411238000000000000dda99a000000000000b3f7b70000000000003f73338000000000002ee81a4000000000001108e0500000000000097eeea80000000000019f8e54000000000002e0b38c000000000000af91e5000000000000e0ef4600000000000016fc080000000000003be6464000000000000be04e1000000000000ca6bac000000000000034f9240000000000029a7754000000000001834249000000000000d2f6fa00000000000057696cc0000000000024b3aaa0000000000007cdca70000000000004284318000000000000e45c900000000000010bd01e0000000000004dfc75000000000000c3aa6d0000000000003e0028c0000000000034aa450000000000001eeb4cc00000000000045ac8380000000000041bb1a000000000000212646c000000000001d4174d00000000000088ea3a8000000000003e172ec000000000002abd854000000000000f8c4c40000000000006694a78000000000006934340000000000003d007ee0000000000017aa468000000000000aa7cc38000000000003886ad000000000000212ed3c0000000000010b09c400000000000038bdbf0000000000007d6f834000000000001c7590400000000000043805e000000000000fe0b7d00000000000006728d8000000000002f48aa0000000000000dd08ff0000000000001d90ae0000000000000e10860000000000001f67af00000000000006789a100000000000054d19e00000000000022e91040000000000010f6218000000000000beb6820000000000006a9c1e0000000000000bf77ec00000000000076a10e0000000000013667230000000000000d98ce800000000000305e1e8000000000001c65af8000000000001fdf34b000000000000e259cc8000000000001db259c0000000000037d7ee80000000000012c62a00000000000007c34810000000000004f4444c0000000000000dbd320000000000015c02f60000000000007ea2fe80000000000022e3cdc00000000000274f2a2000000000001739555000000000000a2a80c8000000000004076a20000000000000caf0680000000000016e9655000000000000c2a37f8000000000005a2ec00000000000001efb6ec000000000001a3c6e2000000000000a98749000000000000583e6580000000000030a64ca000000000001a638660000000000008b0ef680000000000022af230000000000002d31b860000000000013af8290000000000008c780c0000000000007d065c4000000000002d71056000000000001a144190000000000001a6d42800000000000379a26400000000000389febe0000000000005f19b2000000000000ccb7578000000000003d7bf380000000000018c22c20000000000010c8ba50000000000000c39a60000000000002202284000000000000e443b2000000000001d14264
 | 7 => 0x200000000000000000580000000000000001080000000000000002fc0000000000000008890000000000000018668000000000000045c740000000000000c795800000000000023afe3000000000000661edc8000000000002449acc0000000000004c29f4000000000001bf94d4000000000000e03e52800000000000092ec0c0000000000022c14fc00000000000044ef87000000000000afdc9c800000000000043976c000000000001bba6ea000000000000ecad90000000000000116ef70000000000002629a9c000000000001ca8c0000000000000124523d000000000000aab2018000000000006b1de78000000000000d77f9c00000000000182c51b000000000000b7ec158000000000000cfb6ac000000000001526d3c000000000000089145000000000000f959be800000000000515b854000000000003670bee00000000000157475b000000000000b5573280000000000062eddfc00000000000327c7cc0000000000005ce3970000000000001f9b850000000000001bf0b04000000000000e5427e0000000000016e2f4a00000000000061574d80000000000050b71bc00000000000230c682000000000001b40812000000000000ce4b670000000000004b9b7000000000000016b94c0000000000000d193e50000000000004afbf600000000000056266b00000000000031999920000000000005eb63200000000000080103a000000000000505228c0000000000011d6b5e000000000000f603ea00000000000060e04f00000000000027fb5ec0000000000016115f0000000000000df776700000000000063ca8f0000000000003269374000000000003a7bd58000000000000a80321000000000000f2de888000000000001539364000000000002201810000000000000e752460000000000008273a2800000000000736113c000000000002b87694000000000001ac5e850000000000002a151e80000000000007643480000000000015ae882000000000001a074890000000000001d213900000000000021ab104000000000000f09568000000000001ef4a15000000000000d21f5c00000000000072f5070000000000003201d4c0000000000014dea760000000000007422038000000000004cb939800000000000053edb0000000000000884e99000000000000ed7b338000000000000e5425c00000000000113c23c0000000000011ccd830000000000007ff48b800000000000180c328000000000003cccd320000000000002c81c80000000000007c7a030000000000001466a940000000000028f0ad0000000000001ed6aa5000000000000acb4e1000000000000532ba20000000000002451cee000000000001e77cb6000000000000a1df5f0000000000003f56da40000000000012ef7ce0000000000014a3d28000000000000466cb98000000000000311cd8000000000001648f7200000000000131678d000000000000d61da7800000000000002bc90000000000001d632960000000000013cf363000000000000bdc42900000000000077e588c0000000000018ab26200000000000114222400000000000001fe8f000000000000670f75c00000000000203bc38000000000001c4d84f000000000000a0e5898000000000007cc5540000000000002f873ee00000000000112369900000000000018912d80000000000023c253c000000000002c6a5aa00000000000175e448000000000000eade640000000000003669f780000000000006d99440000000000016d7e980000000000005b65ce80000000000070d9df400000000000099b0ec000000000000f9eb69000000000000fad628800000000000418869400000000000159f9e0000000000001200076000000000000ea75af00000000000071eb25400000000000222d5bc000000000000b2a55a0000000000004430b80000000000006285094000000000001d2ede200000000000048359400000000000088938c0000000000000d89744000000000001db7c4e000000000001958012000000000000985a2f80000000000031407b80000000000011ab95400000000000154abf7000000000000d639bd000000000000328e7ac00000000000188a97600000000000085259a0000000000004ba0588000000000002e3f070000000000000166e060000000000005a32ef000000000000023b69000000000000681ee54000000000001c7bb8e000000000001b9a75f000000000000cefd638000000000003c2c968000000000002fe02d2000000000000affe7b0000000000004fa06c000000000000257f5240000000000014b0bc40000000000002365c90000000000008a6e69000000000000571ac0c0000000000036330aa00000000000052dba600000000000058508c000000000000400ce40000000000000863b100000000000016ab037000000000000ab77e400000000000047c778800000000000124a5fe00000000000019f0f40000000000002cb74e00000000000003b34fc0000000000023da2f0000000000000b5674d000000000000a2f25380000000000025d8ca00000000000014a507a000000000000c8726900000000000033367a80000000000031c13cc000000000001a05978000000000001721928000000000000ea549b00000000000036443a40000000000013c426c0000000000009a5b15000000000000c5c4858000000000007eb14c0000000000003c8db0000000000000016722f0000000000009a882c8000000000007e04414000000000001b7ceac000000000001288af50000000000000bbe0e800000000000185dfa00000000000028bc3820000000000003216e600000000000055d0548000000000005cb78f400000000000362b7ba000000000000e76465000000000000902a948000000000005dee0c40000000000039f66d2000000000001345fb8000000000000d2b43f0000000000000fc194c00000000000074d392000000000001e7dd90000000000000550d8e0000000000000b4ad740000000000009ff42a000000000001f6f21f
 | 8 => 0x800000000000000001a00000000000000004a0000000000000000d60000000000000002664000000000000006dfe000000000000013b360000000000000387740000000000000a1df08000000000001d01ebc00000000000132f725000000000000e97c0f000000000000472a814000000000003c998cc000000000001509033000000000000b946f20000000000004a32848000000000000527946000000000001c4a9df000000000000a770600000000000007617f240000000000013a435000000000000023b9b600000000000065162900000000000045eb890000000000003e8485c000000000001a074e3000000000000c86aeb8000000000004996e28000000000003c51efc0000000000005b7f3f000000000000cae1a20000000000002048be40000000000001e21c8000000000001804650000000000000d00f0b800000000000144ea200000000000019d67f6000000000001bce2d5000000000000fffd7b8000000000004e47664000000000003a73fcc00000000000071ec6a0000000000007f961d8000000000003d75d9c0000000000000c1b7600000000000072c00000000000000012d0fc80000000000035f4334000000000003e15b900000000000003d1a6a0000000000009aa13a800000000000017b3040000000000021daa66000000000001e87e8f0000000000008a78430000000000006c983ec00000000000289b8ec000000000001a5af7500000000000075195a0000000000005c69a68000000000000b5420a0000000000017f093e00000000000025a5658000000000004798e6000000000000207454000000000000020c5ae000000000000337a9c8000000000006bd42e40000000000019583fe000000000000e9367b0000000000009383fc8000000000001f922d8000000000002e384be000000000001235421000000000000169d140000000000003af02e8000000000003f15c7c000000000001da23f60000000000001d447e80000000000076251ec000000000001235f9400000000000135a6e0000000000000884334000000000000623ffbc0000000000001896380000000000004b9011000000000000347c4a0000000000006b02b1c00000000000072e49e000000000001c2b370000000000000c9f951000000000000208c644000000000001a91e46000000000001765c64000000000000c6449f8000000000001e9dfa00000000000026748360000000000011be5d900000000000009591800000000000016b19f8000000000001d9914a00000000000069ffa5000000000000dcdb358000000000003b4a6d0000000000001fb5cb80000000000002d283a000000000000660a78800000000000369e4580000000000034938d4000000000001de9597000000000000868fd380000000000047d7ae40000000000020f0e6c00000000000034b8520000000000008b1c1a0000000000000a2d5280000000000013ecede00000000000069bbbd000000000000527ad900000000000066dea64000000000003d90870000000000000c73d880000000000005391ef8000000000002cbbcbc000000000000c346b0000000000000ab356c000000000000f719d80000000000007eeafd8000000000002cf12140000000000007cad330000000000001dd83b00000000000004d7b600000000000028fc8a60000000000019f26a600000000000044c1ae0000000000005b6fb28000000000002aa401800000000000065863c0000000000009f830f800000000000236edf40000000000005a85da000000000001dc88df00000000000063c81480000000000021486b4000000000000bf93220000000000009aa451000000000000f7685a00000000000021e25900000000000038260900000000000012491a5000000000000bd93c8800000000000361ff9c0000000000019704f8000000000000c752ad0000000000003adc140000000000002177b380000000000011873b40000000000014daea4000000000000225c5180000000000027fcda0000000000003f76482000000000001c536900000000000006dc894000000000000113b750000000000003a32a66000000000000260ac20000000000001624ea0000000000002042494000000000002bef276000000000000f1613f0000000000001629e30000000000004576a60000000000001c5ffc600000000000067156b0000000000001944628000000000006cf7aa4000000000001c3466c000000000001d797ac00000000000089d2a68000000000007c610e8000000000000466b1c00000000000087d7ba000000000000476d6380000000000045a6bc4000000000000008d080000000000006b4a1b00000000000072045f8000000000002d67324000000000001c802b4000000000001362511000000000000b83c968000000000005ff822800000000000283d5ca0000000000016e53d3000000000000820f9300000000000025d5a08000000000003cea1f00000000000010288330000000000002ca4a88000000000007f69ae0000000000000d7a632000000000000f314da000000000000ad76c98000000000000036044000000000000ca2620000000000001ad743f000000000000b7f3d080000000000036d1100000000000002eaa09e000000000001249165000000000000f1912b0000000000005cf3cd8000000000003aa2fb2000000000000a0f83c000000000000eee00300000000000003c31400000000000035873860000000000010209b500000000000070308b0000000000003e31750000000000002f18d54000000000000b01a810000000000000ecde98000000000001d466780000000000011de968000000000000181f0c00000000000072d23e8000000000004487174000000000001c211d0000000000000f7325d
 | 9 => 0x200000000000000000700000000000000001540000000000000003d4000000000000000b01000000000000001f96800000000000005aad40000000000001045440000000000002eb7fe000000000000862a7980000000000001598840000000000012f379a000000000000c3fc6100000000000020510c800000000000454d18800000000000339229800000000000002fcbd000000000000d8592e800000000000630de6c0000000000004f4dd2000000000001efba5f00000000000001854a0000000000001fa361c00000000000344d3d800000000000092b11d0000000000008e64db000000000000654937800000000000158a6360000000000013fb17700000000000020e23f80000000000069254f400000000000214ad68000000000000c13368000000000000299968800000000000772ac88000000000001435ad6000000000001a25f49000000000000f9259e00000000000051184a00000000000008d4fd40000000000004b5393000000000000c29d4f80000000000011cfb58000000000000a664680000000000017066eb000000000000d2e8fc800000000000116c9440000000000004321e20000000000016d696a00000000000051e65880000000000031b0b3c0000000000026c2930000000000000aa4ec6000000000000eee50e0000000000004a68cc00000000000012ff1dc000000000000f2642b000000000000c797ca80000000000039adb340000000000021523dc00000000000172317a0000000000008074bc00000000000016961780000000000025a63d4000000000001a5622b000000000000337cc10000000000007671788000000000002677cd400000000000196bcab00000000000084e30e00000000000024d94fc00000000000027383e00000000000008e051000000000000497ab50000000000005a937900000000000035f88ce0000000000004678340000000000007fb4208000000000007a166bc000000000000bb6fc600000000000194270c000000000000f32fb88000000000004d1dce0000000000000066f660000000000009916e5000000000000f39a6e000000000000535a1200000000000009873de0000000000005ebb540000000000007aac2b8000000000007932ed0000000000000a7a5720000000000017900d40000000000001a94a20000000000003a876b00000000000035e03d6000000000000274b31000000000000ab8f1c0000000000005afc78c000000000000176c0e00000000000175d6d3000000000000bd76a60000000000002d8fee4000000000002a8b658000000000000563579000000000000dd912f00000000000037727ac000000000002f7d8a0000000000000d618c000000000000029cc770000000000004035244000000000001b011f0000000000000a14b1d000000000000c78b8580000000000063ce940000000000000ffca3c0000000000005a6bdd0000000000000af5f90000000000004e973fc0000000000018fce9a000000000001d326b20000000000008ee7a400000000000064cb394000000000002da165c00000000000030fa2b000000000000e86ca00000000000007c392a0000000000000b5b6a600000000000010af1f00000000000044098d800000000000597cb44000000000002b61e70000000000000817f80000000000000d5901a80000000000039281e00000000000013002ac000000000001d9699700000000000034acc18000000000004c9809c000000000003f21afc000000000001739f7b000000000000cdec27000000000000512ac380000000000013625a8000000000001f0703d000000000000a52dbe8000000000005eae44400000000000225b52c000000000000544fb1000000000000f8620e8000000000005f7cbfc0000000000003aecfc00000000000074d8d90000000000002041b58000000000006a09380000000000002a335b40000000000006d9f0f000000000000d62b668000000000002214cd400000000000125fd60000000000001976e870000000000008e910f8000000000003e8792c000000000002caf42a00000000000092c33b00000000000010ee4a800000000000216ea080000000000013c40da00000000000115a27a00000000000025799e800000000000427072400000000000103f61000000000000019bfa0000000000000a7e09f000000000000455fad8000000000000fcf10a000000000001963de200000000000065d3f000000000000009f26b800000000000339edcc000000000001e71e41000000000000de5c72000000000000527af58000000000003018404000000000000a6adfb0000000000008b204c8000000000007af29b8000000000001d171be000000000001c7b55e000000000000494d868000000000004e87c7c0000000000016defda0000000000015a3498000000000000adc4a2800000000000639b284000000000001515fde000000000001217ef800000000000053cb7a8000000000000f64ed80000000000032fca1e000000000000a932dd0000000000004a0b1e0000000000005aeadec00000000000004886200000000000178d99800000000000071749880000000000032d58c80000000000022c8c7e000000000000906f1f000000000000ae44d28000000000001c7985c000000000002b8b42a00000000000186ed3d000000000000567c1f0000000000005f55530000000000003987c4c000000000001b7b765000000000000af4d9a80000000000075e4bf4000000000003dfc56e000000000001bac542
 | 10 => 0xc00000000000000002200000000000000006300000000000000011d800000000000000334800000000000000936800000000000001a7bc00000000000004c22a8000000000000dae76400000000000275773e0000000000011243a300000000000056b1eb800000000000013d480000000000000f5f7b20000000000001d743000000000000014da3180000000000013654780000000000003310f20000000000017e003d0000000000009185f200000000000003a5b0c000000000001c8cfc60000000000004811b000000000000005647e8000000000003664a1800000000000140ede60000000000016128790000000000000392ee00000000000068ae42800000000000029e932000000000000611102000000000000a9a1468000000000000da9dd80000000000025d62fa000000000001496346000000000000a665e28000000000003e2d69400000000000218916c000000000000ce425b0000000000004535fb0000000000000afaadc00000000000367e5a0000000000001abaa7e00000000000044f3a8000000000000554e900000000000001843f6c0000000000003ceecd000000000000b9e0220000000000005a08820000000000001a2115a00000000000164ebf40000000000000d2fad8000000000001496448000000000000c48006000000000001d03bbd00000000000046af1c8000000000005f61c100000000000021319b6000000000000b4162200000000000004772a8000000000005a0d3040000000000033546de0000000000000c1c910000000000005a60a8000000000000752aa70000000000003f5ec1a00000000000048d679000000000000425ebb0000000000005baafc400000000000185c5c4000000000001395eca00000000000031434f00000000000044114780000000000002b436c000000000000ba0c84000000000000023b4680000000000054a29b000000000000156b1fe0000000000014c30d20000000000003000c58000000000000b0df1800000000000020fb42000000000000a1ff24000000000000e231450000000000004e6aab80000000000036cfd3400000000000002df340000000000002b6215800000000000166d07000000000000311d25e0000000000004999f7000000000000e679070000000000006cfcda800000000000383d8c20000000000010f8fd1000000000000d356050000000000001de6a200000000000015b44c40000000000018a1a900000000000002d1fe60000000000002eb6910000000000001cb84da0000000000019de6e7000000000000a2469c000000000000172e06c0000000000000e1a4a000000000000f32ec6000000000000283dde8000000000002e0c76c0000000000015ca29800000000000075ac0800000000000099e0290000000000000f308340000000000036cce1a000000000000702c8e000000000000a71d53000000000000427b84800000000000097ac36000000000001cb71f70000000000000dc5d2000000000000256ece8000000000000a04ee000000000000072c473000000000000e76e620000000000004cfd8f8000000000003a9ca8600000000000097767e00000000000049bfd400000000000062945100000000000006731fc000000000000590181000000000000657eb0000000000000684f3ec00000000000135d29e0000000000006070210000000000006f66578000000000006c4d6d4000000000001552e16000000000000d4c2ea0000000000002c6c520000000000004dd0bd80000000000026738260000000000015ad739000000000000d9e9000000000000004104b6c00000000000270c074000000000001a02b4700000000000087239f0000000000000c3359c00000000000023ddf600000000000040c977000000000000913414800000000000668d0d0000000000002c9c4c40000000000012c89e3000000000000dddb530000000000006317eb00000000000030bec02000000000000fbf85c00000000000029f9d6000000000000063551c000000000001da379c000000000001a9becf0000000000006cb41780000000000055c95ec000000000002600ebc00000000000106f8ac0000000000008c2a0b80000000000002915ec0000000000018588c8000000000000069632000000000000b178258000000000007b04204000000000000eb7264000000000001af41c90000000000003d72540000000000004add5600000000000008e8b38000000000000e892d5000000000000bffe7a000000000000565722400000000000250719400000000000095d9d900000000000044b96880000000000012b16f8000000000000e3448a00000000000041cb820000000000001d4a770000000000006412b04000000000001e6910e000000000000105f22000000000000c814b10000000000001e8e008000000000001c1c45600000000000093b1f300000000000045449e800000000000065ede0000000000002ae89b0000000000001e6758c0000000000008b16cb8000000000004736f4400000000000035e9e60000000000000e696400000000000021033b80000000000047b70a40000000000005d99400000000000004def19000000000000682313000000000000774e228000000000003731fa8000000000000086f80
 | 11 => 0x300000000000000000a00000000000000001d4000000000000000542000000000000000f22000000000000002b8b800000000000007d504000000000000168aa000000000000040e218000000000000bac72200000000000019ba1d8000000000000c3fc2c000000000000a38ba40000000000006c6f8a00000000000008911a8000000000000ad480800000000000085c8ec00000000000058a8df0000000000005aa24fc000000000000f3b112000000000000e6eb630000000000009950740000000000006d78eac00000000000052bdd8000000000000ad54a20000000000001a57c700000000000076104400000000000021824a6000000000000c6e8990000000000004a58f28000000000004eb1cac0000000000019a55620000000000000c4a3d000000000000b58e1200000000000074acca00000000000007cc4ec000000000000a932e4000000000000462e1b8000000000003c0ce900000000000023b1a3c00000000000089e04b00000000000008a896800000000000692685400000000000188e6a6000000000000817aad000000000000f4edf400000000000060efdf8000000000002bf5e4000000000000032bd61000000000000e7125c00000000000059d624c0000000000006b4984000000000001c257a500000000000049f0fd0000000000001afb900000000000003ed4694000000000000523fef000000000000ba4e778000000000007c8a0400000000000021d59c20000000000002b84b000000000000020fd61000000000000453ff600000000000024411260000000000003465800000000000005915b7000000000000317ad94000000000001888af60000000000007e7f14000000000000a257f200000000000054a5bd0000000000003a5b0360000000000019ddd03000000000000c0e24400000000000067e12440000000000003ad82000000000000156db13000000000000cdd78c0000000000003653ad400000000000089644c0000000000019e17d00000000000006fe35e0000000000002b1344c0000000000008c1b7400000000000073917b00000000000011929880000000000070d2e880000000000007cc148000000000001633fce0000000000005df16580000000000074f4cb80000000000011a5a9c000000000000cb6a7d0000000000008790928000000000001cb7bd0000000000000061034000000000001b6c5dd000000000000149d19000000000000700e0f8000000000001c8c2da000000000001264b370000000000006adc180000000000006077d2c0000000000021aa97c0000000000015c44ae00000000000065c26600000000000076fd5740000000000022ef85c00000000000105ffd5000000000000b436338000000000002a1b450000000000002217856000000000001ba27ba000000000000496d01800000000000162a3a400000000000002726c000000000000f292830000000000008c91cc800000000000119b1ac000000000001d0caca000000000000658efa00000000000094cc918000000000000ef7bc8000000000003d5bc260000000000015e8d3a000000000000b0173e8000000000004e6da200000000000014631b4000000000001c31f64000000000000230a360000000000001a20ec4000000000002dbe35000000000000195ab82000000000000f977fa800000000000711ba98000000000000fcf1220000000000017f0bbb0000000000007c200800000000000012037bc000000000002d9228c00000000000071bd8b0000000000006bdff30000000000003320554000000000003a182ac0000000000006972920000000000003b202f0000000000005e2c4d0000000000003f3fdd600000000000069c197000000000000eda2d90000000000000943bd00000000000016ff84e0000000000012ad19b0000000000002076120000000000003048980000000000001a9368e000000000001da8aba0000000000002bd82f8000000000007d02af0000000000001f94a9e000000000001f8beff000000000000ea276900000000000054170e80000000000019074c2000000000001cad144000000000000144b4c00000000000079b59c40000000000023a78b0000000000001b44fe4000000000000b0b1cc00000000000031c7d4400000000000154f6d0000000000000f7a075000000000000fc5cab8000000000004fe1888000000000003fafcee0000000000015e501c000000000000f473cf00000000000025fadc40000000000008f6f4800000000000049fbed000000000000afc8ae0000000000005912cfc0000000000014abfb40000000000019451170000000000000366fe80000000000056ba3fc000000000002bee53000000000000171a2b90000000000008a9f17000000000000532852400000000000179c1c40000000000011953af0000000000007a99e88000000000003256f78000000000000002d04000000000000254b9f0000000000007ef16080000000000026afc60000000000002bca7c800000000000088dfa3
 | 12 => 0x1000000000000000003000000000000000008b000000000000000191000000000000000483800000000000000d00400000000000002573600000000000006be3d000000000000136d7800000000000037fa4ec00000000000014e2690000000000000db0430000000000003bfa30800000000000192028400000000000122668c0000000000007c634700000000000063b886400000000000015fd22000000000001c5a163000000000000be212100000000000008118340000000000006fa7360000000000012f6a1f000000000000b2c12f0000000000005fdd33800000000000367df36000000000001afe996000000000000c0b9988000000000005d91d6c0000000000020722ba00000000000101a3b40000000000009be547000000000000727aecc0000000000015e10e0000000000000385168000000000000517eae80000000000004608440000000000039cf46c000000000001e4e050000000000000fb82e28000000000004cd37a80000000000011b3f620000000000018843f800000000000023e5720000000000004a69808000000000003076c000000000000014fca82000000000000e038ee0000000000002f03d680000000000031f6c58000000000000b41676000000000000f41df18000000000001c095d00000000000003e06d2000000000001ee35f3000000000000fc30b100000000000061928780000000000007a5da6000000000001ae535e0000000000008e5eed000000000000678ad380000000000019653cc00000000000029ebad00000000000027dc160000000000004424554000000000002eb5fce0000000000001556300000000000006b73af8000000000003696238000000000001948e92000000000000668deb00000000000082e1ea8000000000001c11df0000000000001a54a72000000000000bd89ab000000000000d1bcf30000000000004dfb41400000000000089b38c0000000000012760770000000000009a979c8000000000007c143300000000000007af28e0000000000017d9cd8000000000000080c3c0000000000007c6755800000000000177074e0000000000002216180000000000000577d48000000000002decc88000000000002d50e260000000000006bd770000000000000092cc200000000000039a2e5c000000000002b38a8c000000000001c8aeb700000000000043f46d0000000000004042b90000000000000754aba0000000000012f7f2c0000000000005ff5268000000000006284050000000000000041006000000000001019c7f000000000000a90402800000000000716b3c8000000000003381afe000000000001fc0d45000000000000f05cbd0000000000001f9b134000000000002748ec80000000000005180560000000000007538ff000000000000776b0ac00000000000202a8b2000000000001ea5bfa000000000000c98a4c8000000000000962664000000000001471b0e0000000000011c6909000000000000a9dd280000000000004ce2e580000000000017407500000000000006a2b27000000000000d6546080000000000004e0f24000000000002a93304000000000001f6adfd0000000000002271950000000000000472684000000000001a4139000000000000037ff34000000000000120adc8000000000000479978000000000001ad18d0000000000000e23538000000000000c9f58300000000000062f9794000000000003d664ca000000000001c7c482000000000000da462d8000000000001be8c60000000000000d9ae0c000000000001c8364f00000000000020e44c000000000000778e424000000000001c4c45a00000000000157171300000000000090944e00000000000049940c8000000000002d399c8000000000000ec872f000000000000c273d680000000000056383340000000000002d8acc000000000001e91059000000000000793ea28000000000000d2c1c4000000000003abdede000000000001122fef00000000000006c8fe8000000000000850000000000000003ad545400000000000087b76900000000000043c95e0000000000006cb995c0000000000033b60dc000000000001fdf531000000000000996621800000000000169cb40000000000003da426e000000000001552d73000000000000c9866700000000000012eb53400000000000180da2a0000000000006a87290000000000009519d2800000000000016ba04000000000000cd68540000000000005f896600000000000029b6d5000000000000018218c000000000000f9462c0000000000015aa74d0000000000007b732d800000000000408b868000000000002f2e486000000000000bd85ae000000000000672a7c8000000000004b3d228000000000002b48392000000000000f35227
 | 13 => 0x500000000000000000e800000000000000029c00000000000000078a0000000000000015bd000000000000003eac00000000000000b4af4000000000000208f460000000000005de2330000000000000eba2f0000000000000cbd5d4000000000000bb52f4000000000001e8c0a1000000000000d63c940000000000007d90d280000000000026a6fc800000000000088382400000000000053864780000000000078670080000000000036d75740000000000009c53c20000000000001219290000000000000598ae80000000000031b1a42000000000000b00b270000000000000480228000000000002fca110000000000003ca143600000000000028dbae000000000000546bc08000000000004216e040000000000013d11ee0000000000019b9cff000000000000c504c880000000000026ffac4000000000001bd069000000000000173efeb000000000000866745800000000000109c46c00000000000111efa60000000000019dfab6000000000000d3a9ae80000000000017d88e80000000000012e9a64000000000000b914670000000000006ca67c00000000000046cd7ac0000000000030dd0d60000000000008c3bd4000000000000dcce6800000000000014caf0000000000000182be18000000000000a0a78c0000000000004418b980000000000052cbf040000000000037f34a60000000000019bb87e00000000000094b70000000000000077564f80000000000015d73280000000000005207850000000000004f68510000000000003b789fc000000000000909dc800000000000148292000000000000016f08a8000000000002d17d900000000000016973c40000000000012ef79300000000000048e6c680000000000035ff6e4000000000001d35d9000000000000087286b000000000000c6580e800000000000725c9cc0000000000024aadb00000000000019b85e7000000000000d0ddfb0000000000001de0004000000000003957f0200000000000092495100000000000098786d8000000000006948414000000000002e9dda6000000000001eba360000000000000a5b8e400000000000003abb1c000000000002c7e9720000000000011f2522000000000000d845b980000000000034812fc0000000000021ff23a00000000000022187f0000000000000da8e1800000000000004c374000000000003c66336000000000000b2d616000000000000233db80000000000006a2671c0000000000003e8da6000000000000940495000000000000d55ae7000000000000047adc8000000000003779d74000000000000e5b697000000000000f3f8ef800000000000203b774000000000001101a30000000000001cdc47d000000000000eaff6a00000000000063d125c0000000000006506660000000000000cf97a0000000000001f5b6c000000000000728e5a00000000000036b874a0000000000013eff14000000000000a4de648000000000004f25e900000000000031da7f200000000000040587800000000000024ff7b80000000000061721940000000000024328ee0000000000006dc16a00000000000025f60780000000000032a86040000000000023c99c20000000000012bf63b000000000000c37c9f0000000000001e71cb4000000000003ba530c000000000000e5f15d0000000000003dbcf100000000000027eeac0000000000003f2ebac000000000000b27df200000000000006bdf500000000000002562e00000000000033b8d56000000000001499a190000000000006e637900000000000042fdd30000000000003c4c942000000000001079fbd00000000000005bcc48000000000000da2648000000000000d12d060000000000000936180000000000006f6fd80000000000007bd80a400000000000012048c00000000000052c0570000000000004ace46000000000000001c038000000000000e26c640000000000018c5f33000000000000cde44900000000000060eba5c000000000003082e78000000000000cba1d300000000000082368880000000000048524bc000000000001fb99980000000000009e5f3b000000000000dd3f0580000000000002fb97c000000000001da00e6000000000001ce35330000000000008170f680000000000067feff0000000000001c13d2000000000000155e8e3000000000000de642900000000000030fe748000000000000bad27a0000000000014df24000000000000074e6568000000000003a54540000000000000763dd8000000000001bccb96
 | 14 => 0x80000000000000000180000000000000000460000000000000000ca000000000000000249000000000000000698800000000000001307c000000000000036e7900000000000009e6a18000000000001c9192400000000000127060c000000000000de7ac7000000000000e98df88000000000005a74054000000000003caa81e0000000000007671fb000000000000249d680000000000003c8f07c00000000000302b05a00000000000163b9770000000000002ed3f2800000000000331d314000000000001cbeafa000000000000e4e2e40000000000001f0ce68000000000000d433880000000000009d865a000000000001c46e850000000000000d399f80000000000058f03740000000000027498fa0000000000008ed00f0000000000007052690000000000004affd1400000000000344cd4a000000000001169fce000000000000dbddda8000000000001aacbb0000000000000964d000000000000015eaf83000000000000469af50000000000000a74b4c000000000001bee986000000000000adefc30000000000004171458000000000007b5ffe00000000000009c0cee000000000001bfa1d0000000000000b177ea80000000000018161e4000000000002d437fc000000000000eff876000000000000571ebb0000000000002cdb6240000000000025608a40000000000007258840000000000000bcf650000000000005701ccc000000000001cd2490000000000001ce88a300000000000042ff610000000000003594f7000000000000163ee680000000000000b385a000000000000e767870000000000002a22760000000000003d206ca0000000000000b72c100000000000017977c00000000000019305140000000000035e52f6000000000001819be3000000000000c5f35080000000000035c6724000000000001db60a200000000000016d23a0000000000009329720000000000007456c740000000000005b4950000000000000910cb1000000000000febac58000000000003bddb8c000000000003620b000000000000009313b200000000000058352980000000000031c1284000000000003fa406c000000000000b23c920000000000006e6c1e0000000000000e3ee4c00000000000139b4b2000000000001e4fc840000000000006cf1de8000000000007cc7d38000000000001b82eb20000000000010cabc6000000000000773c538000000000005c57d8800000000000366601e00000000000035171c00000000000016647c00000000000055a7bbc0000000000026883d0000000000001bc9adc00000000000069ed768000000000005968ac00000000000014b05e00000000000011fa795000000000000a51b9a000000000000579a71000000000000145e8ce00000000000006d85f00000000000072940f8000000000004f079ec0000000000011e2b4c0000000000002eeeed000000000000ef47518000000000000ae57e800000000000329c5f8000000000001658bd8000000000000b426b980000000000039bd514000000000001021fd0000000000000fcee570000000000004e0cce0000000000003b07f040000000000027c13f0000000000001a7f447000000000000e50a2a8000000000002afb1c4000000000001cb3d220000000000017bcfd4000000000000d0d7630000000000004a3dddc000000000001ec8a520000000000016279e70000000000000dbfe70000000000003f879dc000000000002b983b4000000000001a8b87d000000000000a7ab7e8000000000004e7308800000000000327c5bc000000000001104c2700000000000002ac1a8000000000006f46c88000000000001f96824000000000001e8c96b0000000000002b322f000000000000486b6540000000000027737740000000000010e3ef000000000000077530380000000000047560b4000000000002a77ec00000000000001f1172000000000000bc45ef8000000000006cddb98000000000002f7617200000000000052ae72000000000000da88b68000000000003c884dc0000000000032db75c000000000001ab8b480000000000002094300000000000002a1df2400000000000098e3120000000000004449b70000000000007992940000000000007a0e72800000000000355df280000000000006d2108
 | 15 => 0x200000000000000000700000000000000001500000000000000003dc000000000000000b2a00000000000000203f000000000000005d16800000000000010cbc4000000000000307db80000000000008c014f0000000000009440230000000000000f4c60c000000000002ad5a2e00000000000069329e0000000000001d874000000000000064d24540000000000011f8e66000000000001e5fe81000000000000bce1918000000000002b7049400000000000248aafe000000000001bf055f0000000000002419e480000000000030706cc000000000001ce898a000000000001764806000000000000d52570000000000000114c9bc00000000000018a19000000000000126fc740000000000009e348b800000000000368ce000000000000002adcca000000000001f330f200000000000043b3a6000000000000673064400000000000090e7e20000000000008ceb8f000000000000edb04e0000000000005ed0d0c000000000003f926f600000000000119d8b30000000000006c2ac5800000000000322f8a00000000000019519f0000000000000c99ba800000000000001618180000000000015068d800000000000030ac8c0000000000008f317c000000000000c43fe18000000000001bbc65c000000000002dce4700000000000015004d20000000000006bd61280000000000002132c00000000000007795440000000000005c017c0000000000008152e50000000000007d44720000000000000e1199600000000000168bee40000000000006d80f600000000000002a123c0000000000007f8520000000000001718e0300000000000081caac80000000000030e68840000000000035c0b06000000000000b07095000000000000f70ec4000000000000681e85c0000000000002b8986000000000001b06cb5000000000000a71fc9000000000000783b7d4000000000003bb413c0000000000018085c900000000000016ad3300000000000041f192400000000000115d572000000000001c19c98000000000000c9e68e0000000000004940360000000000000004e30000000000000e834a000000000000090d26c80000000000044d322c000000000001f9bce40000000000005b54030000000000000209780000000000005b967000000000000038ce68a000000000000bbcd63000000000000e9f3018000000000001272244000000000000d6a144000000000001f7a3f4000000000000dde96080000000000076503a40000000000035256a40000000000000020fd000000000000d0ef9c8000000000003a9a79400000000000267d97800000000000009958900000000000018ab5b8000000000003a69aac000000000001d19a8c00000000000051133c000000000000b44d1980000000000072e1f600000000000028aede800000000000001792100000000000040f95400000000000030c010800000000000398587c000000000000043dc7000000000000e6fd1f80000000000001098f0000000000002c71a020000000000015a13b3000000000000b7af3b0000000000005b0066c000000000002908b220000000000019b02dc0000000000002287298000000000001be434c00000000000251b93e0000000000011061ab00000000000047a35200000000000038b66d8000000000000ab8ad6000000000000a3eebe0000000000003650f50000000000000ee08a800000000000009f5c00000000000011444590000000000001e4fda00000000000051ba580000000000001a4c6600000000000011205d7000000000000bbe136800000000000637542000000000000055c91000000000000193711700000000000017bea08000000000006595fec00000000000090b08e000000000000dee0a10000000000009b87200000000000006c0f250000000000000c8e47a0000000000000b18c400000000000006be6900000000000028a88d00000000000023d47c40000000000011510e000000000000063fda10000000000000e8b8380000000000024409d000000000000144104f
 | 16 => 0x800000000000000002400000000000000006800000000000000013000000000000000036e8000000000000009e9400000000000001ca10000000000000052b1e0000000000000eee090000000000002b211a8000000000003c992ce0000000000007f9ea200000000000000e7b000000000000051e056800000000000357e930000000000001e3e25e0000000000006a6a3e000000000000104be48000000000003c825de00000000000051fa240000000000004d30cd000000000000444e7a8000000000000ba57b600000000000104ed0f0000000000009fcb64800000000000684de240000000000001e88d40000000000003c35780000000000006a04d980000000000042c1480000000000000fc41d2000000000001c5b84f000000000000e135f38000000000003012eb0000000000003fa33e40000000000005fe73f000000000000218aa68000000000004ce4d8c0000000000027351f6000000000000f1e37e000000000000fa85448000000000005055c58000000000000711cd6000000000001ce9d470000000000003713ce8000000000003b492a000000000000320394e0000000000004fd35b00000000000073c91b0000000000003f2ff08000000000003806b46000000000000b3682d000000000000965ccd8000000000003581044000000000000e1780e0000000000003fc3bb00000000000020b09680000000000032d7328000000000002b83ff6000000000000dc6687000000000000c609a18000000000000b336a40000000000011cf29c00000000000071fcbc000000000000cade838000000000002737f500000000000023cf74600000000000160ffa300000000000034f8c40000000000001bbeaa0000000000001a806a00000000000001fe7cb0000000000001098cd8000000000005daac2c0000000000003bbc7a000000000001a0f0c600000000000088be538000000000001255924000000000003d87e540000000000009cc32a0000000000002f4fc600000000000003bb08c000000000002bd92fa000000000001deb5960000000000004cc026000000000000665f158000000000003b9be1e000000000000ae6695000000000000091c74000000000000119d09c0000000000024de7ee0000000000011cab3f0000000000009816bb0000000000006dc27c80000000000007e14d400000000000031462a000000000000a04a260000000000002ff2f640000000000030f8cf80000000000011378c8000000000000b0660b80000000000038a62ec00000000000135cc8e000000000000fba24e000000000000efbe8e8000000000002467fdc000000000000d2dab60000000000004b712a000000000000b571f900000000000064904b40000000000036bb1d2000000000000a8b86600000000000089eb5180000000000055f61680000000000018d5fb200000000000161d047000000000000d0ba498000000000001ea31940000000000014aa088000000000000f46ca7000000000000bb2b0000000000000037090c8000000000000b7eda2000000000000a2c7630000000000004b75e88000000000006cee8e400000000000037b640000000000000be8e0600000000000064febf000000000000677c2f4000000000000dad7f6000000000000af8bda000000000000dcbfba000000000000201902c000000000001e2fe500000000000010fb0680000000000009fbfcb00000000000022917b00000000000011825f8000000000001bb5ef900000000000050a3db0000000000007ca96c8000000000003b40d88000000000001f34817000000000000a6c970800000000000011fd70000000000001a109a6000000000001cb6478000000000000fadc9a8000000000000eea5ec0000000000002406a6000000000001131e8c
 | 17 => 0x200000000000000000b00000000000000002080000000000000005dc0000000000000010f4000000000000003101000000000000008d9f000000000000019947000000000000049ed68000000000000d5aa2e000000000000698fb680000000000079091400000000000027ccc5a000000000000381318000000000000e54429800000000000586e548000000000000297166000000000001be32b1000000000000d97c51000000000000378d900000000000002d8423a00000000000182b752000000000000bc34e200000000000066a6838000000000001097590000000000000917aae0000000000008d5f1c8000000000006263b44000000000001bf0fb2000000000000688a9b000000000000aaed5f800000000000543391c000000000001fa2896000000000000fd6bbb000000000000585dd10000000000004297a50000000000002713712000000000000e7e990000000000000054c1b0000000000002c5b8dc00000000000371c9e00000000000008321f60000000000006244ac8000000000005b8a718000000000002d4a0de000000000001371fc6000000000000fa54cf8000000000003596e6000000000000082b8ce000000000000cdbb070000000000004718698000000000001ed40c40000000000025a35fc000000000001fa3d5e0000000000009f10318000000000004dff70c0000000000025d3c50000000000001afdfb700000000000071dd5d8000000000000116cdc0000000000008a842c0000000000005d81fd0000000000009c4eb3800000000000098191c00000000000382fa2400000000000004f1790000000000005a966a00000000000009a4cf8000000000003f7b54a000000000000fa4e4600000000000035054d0000000000001b0804c00000000000263f59a0000000000001389210000000000001b589d8000000000004ec82d40000000000022a02f2000000000001a942990000000000007996728000000000006c358980000000000038e744a000000000000f792490000000000006ad2470000000000007deb3ec00000000000054072e0000000000010ec0c5000000000000f917a0000000000000240ef4c000000000002f77b12000000000000085f74000000000000bf953000000000000050af9cc0000000000005ae77c000000000001438f4300000000000069b8a000000000000006a0bd0000000000002fa5098000000000000efd830000000000000ced87c8000000000003e4922c000000000002b423700000000000015de73d000000000000887cf38000000000007f52980000000000003c578aa0000000000014ad543000000000000f766c4800000000000274365800000000000319801800000000000147dc6000000000000054a7c38000000000007a66030000000000001e628c00000000000011e17130000000000002eafa200000000000071e27240000000000006c7a4a000000000001f572bb000000000000025e6e8000000000007433970000000000002091776000000000000473c62000000000000a460c18000000000001892f08000000000002c4e7c600000000000159415100000000000011c51d0000000000007bc0b34000000000001b5cadc000000000001fc34370000000000002f974a0000000000005f0212400000000000374a7e2000000000000c492a30000000000007400f3800000000000043fc9800000000000033a77e000000000000da4f52000000000000a5ab7b0000000000001c427cc000000000001c38ac400000000000024181f
 | 18 => 0x100000000000000000340000000000000000a00000000000000001d2000000000000000543000000000000000f37400000000000002bfe000000000000007f30c00000000000016fbff800000000000427547800000000000002b058000000000000bb06590000000000006f0ce9000000000000721cb60000000000003a03ae6000000000001405d490000000000008bf68580000000000025b0a600000000000021d148200000000000183f8ef000000000000d46e1a8000000000003aeb82000000000000092f5820000000000004ea975000000000000834930800000000000088f008000000000002d813ba00000000000040f0fd0000000000002d8d848000000000006f3ba9c0000000000026e1c72000000000000842a0c000000000000cca5e080000000000004a75dc0000000000029459ac0000000000004f8e690000000000003c2e408000000000007f1c84000000000000369eb38000000000000975504000000000000405a480000000000000f94eb40000000000028ccc34000000000001697cff0000000000007ed43000000000000020cce8400000000000073749a000000000001a7de8f0000000000005133188000000000000e646980000000000036ff5fc00000000000026f330000000000000003b99800000000000652e974000000000000b8ac220000000000007d158500000000000086814e8000000000005883628000000000002889c4a000000000001214c04000000000000e44f040000000000000a32c9800000000000077760c0000000000004ea2400000000000007c1fc600000000000004e49b8000000000001051a6e000000000000ef14ad0000000000005fa9e08000000000002e6a100000000000002257a6400000000000080df730000000000006200b00000000000005771d80000000000003191a0a000000000001077b35000000000000ca6d7f80000000000014c2fd0000000000003decc000000000000001bf6e5000000000000ce7aef80000000000001026b8000000000002065efa00000000000175fd8a000000000000c1a4c880000000000046a953c000000000000ae6c6c000000000001ac9778000000000000c288068000000000004a68d9c00000000000051cd1600000000000023a2fd0000000000000c8ed20000000000007186b300000000000001c414a000000000000d73f57000000000000f727598000000000004ae1dec0000000000016b40c2000000000001c75d4200000000000054e3738000000000007ce83ec000000000003959c6600000000000122e35600000000000039bd4e0000000000007704b6c00000000000254df66000000000000f599b80000000000009b235a00000000000022792c0000000000000bdc8a8000000000001bda244000000000000147f088000000000004416428000000000000b5422c00000000000141420100000000000068fb488000000000002604c88000000000000e25fc80000000000019b988a0000000000002f416580000000000034a8330000000000001de079400000000000026e3570000000000009c30e78000000000007660c8c000000000001575c48000000000001311f430000000000001c4e4f0000000000000ca79900000000000020346b40000000000013f301d
 | 19 => 0x60000000000000000110000000000000000320000000000000000910000000000000001a3e000000000000004bea00000000000000db91800000000000027b12c00000000000072cede0000000000014c174c000000000000c0a2310000000000005ae88e4000000000002714b9c000000000001905acb0000000000004d5ff380000000000046e1df00000000000021bd29e000000000001291b850000000000002a2fa880000000000007277b80000000000016a1c18000000000000bf954b000000000000b43a9780000000000027ec6bc0000000000000c68f200000000000093386b0000000000009403b2800000000000779f240000000000001a92084000000000000f8260600000000000003322e80000000000008e39680000000000039463500000000000002f7aa900000000000017b0f78000000000006a0cf00000000000000c949bc00000000000074b342000000000000e4573680000000000025b9eb8000000000000fb8e76000000000000d5945d00000000000064b0b0000000000000201cc9000000000000336e3fc000000000000de5973000000000000f46ca080000000000060329040000000000023835d600000000000163a1c30000000000005bf62f80000000000045ea464000000000000005906000000000000c1145c0000000000002194110000000000006999e80000000000002df9a4c000000000001cd6a58000000000000c8de69000000000000313ab48000000000002bd0aa8000000000000cce69c000000000000fe2b9f00000000000008eb1f0000000000001c4bdee000000000001a017eb00000000000097a1cc800000000000131c3280000000000007c2308000000000001cec635000000000000dc994e80000000000059d6de4000000000000cc5cf400000000000107f3a300000000000014aa428000000000003ec97cc000000000003bac9f80000000000001707800000000000005b7c110000000000006a4e2d8000000000002a0f7e40000000000004b94270000000000005080ed0000000000002a07dd80000000000002af806000000000000e144ee000000000000a8d1078000000000004b737c400000000000384d7300000000000018c055c0000000000006d878d80000000000047990b4000000000001c40c94000000000000125ff7000000000000a8ad91800000000000242f95c0000000000036151f8000000000000399ab3000000000000d08b3e00000000000073039b80000000000029226a600000000000123b60d0000000000008e04080000000000006a13f40000000000003e546b6000000000001d1c6a2000000000000df19508000000000007efd9a800000000000359bd4a0000000000013599aa000000000000bb37bf00000000000035316dc000000000002660d3c000000000000152f09000000000000d5175080000000000068c9214000000000002ef30060000000000011e9dff00000000000036d33a000000000000141a974000000000003771c94000000000001763908
 | 20 => 0x180000000000000000540000000000000000fa0000000000000002d60000000000000008368000000000000017c34000000000000044c100000000000000c6eee00000000000023f9ce8000000000006819750000000000002d3b54e0000000000007b371c000000000000a99cfd8000000000004598c8c000000000003ba660e0000000000011707d30000000000003efc658000000000007930b7c000000000003b73ef4000000000000fce4dd000000000000eedbe2800000000000728b5bc000000000000e7a1dc00000000000171966500000000000076685780000000000062561280000000000034940f2000000000001d7c87b00000000000086ae3d00000000000051f9744000000000000bf63a80000000000013eff9f000000000000f7dad70000000000006bf78f80000000000029209f4000000000001a2bf05000000000000e0b89d00000000000076926cc00000000000095b69400000000000033ff3b0000000000007c62038000000000005eabc4c000000000003829c700000000000006b79cd00000000000018f5440000000000004822af0000000000000c4fdc4000000000001347e1a0000000000002e2c1c0000000000004e3fd28000000000003270a72000000000000256dfa000000000000cc62058000000000002eceecc0000000000014201f4000000000000669b3300000000000083941c0000000000007ce32b4000000000001f06dfa000000000000a62b6300000000000013a29880000000000047519180000000000005fd5de000000000000f65aab000000000000b035a900000000000010c55e0000000000000ce520600000000000008bd5c0000000000002de9dd0000000000003fc2e7800000000000322d6fe0000000000002ca0f2000000000000ee1c9c80000000000038a27080000000000001bd4220000000000003bb0b1000000000000c13f3d0000000000001671b000000000000019c82840000000000009c40d8000000000000d444f4800000000000686d824000000000002171068000000000001e70d670000000000000e649b000000000000112044000000000000346c2a6000000000000c85357000000000000a0be030000000000003220bc8000000000003d5922a000000000001f9973a00000000000048130f0000000000006463ae4000000000003c12b740000000000012d7e500000000000000115ac80000000000014c732800000000000170ebd60000000000017a21cf00000000000056f7dc00000000000018f6e98000000000003e7089e000000000000c60a480000000000001f323d0000000000002360bd0000000000002db3702000000000000541346000000000000dfe5f5800000000000066b050000000000000fa8eec000000000001e7dacc
 | 21 => 0x800000000000000001b00000000000000004e8000000000000000e4000000000000000294200000000000000776d0000000000000159a780000000000003e8718000000000000b4fb880000000000000bdbc3000000000000ec5e04800000000000256dad80000000000022759fc000000000000f9550b0000000000006ed38400000000000042ac5700000000000018a41600000000000007993d000000000000076cb580000000000004ab2b78000000000002cbc106000000000000a4b087000000000000e4338980000000000048d2f18000000000003841382000000000001149838000000000000fb0d080000000000006e8fac80000000000021f1e320000000000009e7df50000000000000ce82e800000000000190d4b4000000000003f2634e0000000000018728a900000000000021c6ce0000000000006734f54000000000001822cac000000000000b898460000000000004fc12e80000000000071009340000000000011c8e32000000000000e8a1c70000000000008d9b3400000000000062da6a400000000000005a9d40000000000019befdd000000000000b67f5b800000000000390f9c800000000000367a7f0000000000000d8ee69000000000000d59da60000000000005339e0c0000000000036aa656000000000000e23a7300000000000001517980000000000031bd7240000000000037093c800000000000050cb850000000000005f21230000000000007503d680000000000037877a60000000000003d64c3000000000000170f838000000000004be29800000000000028f723600000000000166e362000000000000e79d8100000000000013f66f0000000000003bad776000000000000e813060000000000000326c1000000000000476f6580000000000008458a6000000000001a256ce0000000000000e36468000000000004eeb2b40000000000034daefa000000000001bfc46b000000000000abc13c00000000000050128a0000000000002f150fc0000000000018b65b800000000000084065000000000000039f2f780000000000032701a6000000000001c4a8a7000000000000385f788000000000001accd68000000000000d50ecc000000000000d68679000000000000f5797d0000000000000ed88a0000000000002eb6d3e0000000000004f4f9d0000000000003e94820000000000006feb2d400000000000181bd320000000000019460f10000000000003af8570000000000007e660e4000000000003391e16000000000000ac64e5
 | 22 => 0x1000000000000000002800000000000000008800000000000000018c00000000000000047d000000000000000cff8000000000000025a1c00000000000006cf3400000000000013b6f2000000000000391461000000000000254449c000000000001e85b18000000000000993cf8000000000000c18b1a8000000000001cbe878000000000002788ac60000000000017a1f380000000000000d818200000000000047b7314000000000002cc3832000000000001a19682000000000000a11fe68000000000006906cd00000000000004d2ee40000000000004d660900000000000045bb79800000000000393403c000000000001894e600000000000007d86240000000000004d440e0000000000005399d04000000000003464e62000000000000ac01b60000000000008937030000000000003cbc25c0000000000009072b200000000000035c78b000000000000ee60d60000000000000312b98000000000000cc91dc000000000001178274000000000000977602000000000000602c2300000000000020d0466000000000000475a40000000000000af1ed7800000000000490575400000000000123d004000000000001ce4485000000000000a3f49f80000000000068be878000000000001f70b680000000000015a82f6000000000000c0ace100000000000050279b80000000000000353f800000000000053379f000000000000baed6b80000000000047d3438000000000001a33080000000000001e1de620000000000005b58828000000000006d39e80000000000002d563ce0000000000008cf00f0000000000006600710000000000001835ed40000000000032c8b1c000000000001b64fe3000000000000b767b9800000000000521d6d8000000000002a6ea880000000000007b73ea0000000000005f780680000000000011dd3e800000000000276493a00000000000136aef3000000000000d0033b0000000000002cd2d2c00000000000025e67e0000000000019db74d0000000000001097c10000000000001b8ba5c0000000000010a406400000000000167768000000000000050c5508000000000000dc08e40000000000020dd8ca0000000000014e87160000000000004cad7b8000000000006840ce40000000000003f7dca0000000000016ecda9
 | 23 => 0x400000000000000000e00000000000000002b00000000000000007d00000000000000016b00000000000000041b400000000000000be47000000000000022709800000000000063bcdc00000000000120d922000000000001448c5000000000000076d507800000000000693f5580000000000024901280000000000014fad1a0000000000003004628000000000007c46b6000000000000208deae00000000000167a15b000000000000e3cc568000000000004558bec000000000002e905c800000000000093b1f7000000000000f45e208000000000003e5102400000000000360232400000000000120ed02000000000000bd999a8000000000006e1ed9c000000000003125e040000000000012be5c60000000000006c65008000000000002d93c4c000000000000874d8400000000000088c00a00000000000084e1cf000000000000351e1b000000000000310128a00000000000107158f000000000000e266b98000000000000cc3f840000000000024f704a000000000001d9572600000000000096cccc0000000000001d968c40000000000003656da00000000000016f65c000000000000bb34fb000000000000303f55c0000000000032bfd4c0000000000017c28de0000000000007b129a0000000000001c0c800000000000003eb0df2000000000001662aba0000000000002a09e30000000000005384454000000000003429f7800000000000109e82c000000000000584cd10000000000007667380000000000001de3e78000000000001c3db45000000000000e406d1000000000000732c23c000000000001079034000000000000e1da4b00000000000049cfef80000000000013ca8100000000000004a971c00000000000176d9e6000000000000332d4d80000000000032b8e100000000000034b78de0000000000011726ea000000000000813bfd80000000000036e36f8000000000000f0e33600000000000062be4f00000000000098d8698000000000005c30d780000000000014406ec0000000000016259af
 | 24 => 0x100000000000000000480000000000000000d800000000000000027a00000000000000072f0000000000000014d0800000000000003c4a80000000000000aea520000000000001f9e660000000000005b97da00000000000009555680000000000000a76720000000000012cb43700000000000032ed248000000000001f96bd0000000000000b27daa00000000000179b4bc000000000000474c92000000000000671486c0000000000032c350e000000000000e2fb06000000000000b56313000000000000209af2800000000000346dc0e00000000000098344e0000000000007de1530000000000004392c8c0000000000002801920000000000016c0fbb0000000000004087578000000000000d90d7c000000000001668b2e00000000000017d706000000000000e34cfe00000000000077f407c0000000000023ff4fa000000000001e170150000000000007ef7b3800000000000126bbfc0000000000026d30fe000000000001def980000000000000eefde40000000000005569f680000000000037a5d50000000000000fd1c42000000000000dd1e7a8000000000005548a2800000000000155372e00000000000037c0c0000000000000a125be8000000000003d3efc8000000000001771202000000000001dab33c000000000000bc197680000000000033c01540000000000013ff7180000000000004934fb000000000000dcab0e0000000000006ad0d8c00000000000314514a00000000000122c521000000000000e2c3c0800000000000748a828000000000000c44bdc000000000001e5d1f300000000000042b57780000000000020c0024000000000000baa66e000000000001cc8a710000000000002afbef8000000000000bd7be8000000000000ee677c00000000000152c356
 | 25 => 0x80000000000000000180000000000000000450000000000000000c980000000000000024800000000000000069c20000000000000132690000000000000377c80000000000000a0c428000000000001d1d09a00000000000145b66e00000000000046eb27800000000000447fa4400000000000066569600000000000167ac26000000000000a49a2a0000000000005579784000000000002493bb6000000000000c41d08000000000000df202e8000000000007932b7c000000000000ff772c00000000000188f6f20000000000004ec70c8000000000003d5a67c000000000003bd771600000000000132730700000000000034c0aa8000000000001963d38000000000000df9c5a000000000000c466d5000000000000df35ce800000000000577bde0000000000000923a9c00000000000186e066000000000000ce3a71000000000000716d91000000000000285aa3c0000000000006f728000000000000082a3b100000000000033f927c000000000001810d44000000000000955e20000000000000114e818000000000005ffda10000000000003d24d94000000000000f810be000000000000ce618e8000000000001f21a08000000000003c5890e00000000000164997900000000000031e79580000000000076cf718000000000002d9dcd0000000000000f28bfb000000000000f0b49e000000000000599e60800000000000296f37400000000000068bd76000000000000020b7c00000000000051184d00000000000007b21480000000000017e3e34
 | 26 => 0x20000000000000000078000000000000000160000000000000000402000000000000000b9d0000000000000021a900000000000000618c000000000000011ab060000000000003333d80000000000009463a30000000000002e0d9fc000000000001e6198c000000000001c5679b0000000000005b4d110000000000001261e38000000000001655dee0000000000000f9f8c00000000000075e47f800000000000050fd9400000000000001132a000000000000ded5b4000000000000a9e1e80000000000005c9fc2c000000000003b3a6fe000000000000ffe5de0000000000008f03cd0000000000001a2b2500000000000015e62280000000000005eac7b0000000000002827308000000000003dc8f980000000000010c3a8000000000000184c7290000000000000178e78000000000007db2d500000000000029404580000000000017ba07b00000000000029b6240000000000000a12370000000000003c233b2000000000000ff6e2c0000000000009ccdd500000000000052c22000000000000007d85340000000000014d0b85000000000000c7596400000000000076b5f0c0000000000020e500e000000000001ae7eea00000000000025eee80000000000002cd13bc0000000000019734a60000000000015adc95
 | 27 => 0xc0000000000000000260000000000000000700000000000000001470000000000000003b4400000000000000abc800000000000001f1ea00000000000005a33a000000000000105757c000000000002f5e14a00000000000094e07d000000000000e03c900000000000001c630f8000000000000a61654000000000001e71fb600000000000042a3988000000000005d07b8c0000000000024d2aae000000000001375b1400000000000073c49b8000000000005cb329400000000000001cb12000000000001384bb600000000000011e3cd80000000000032ecfdc000000000002081f5a000000000000c448a5000000000000d6dec98000000000007b0c290000000000001225b700000000000013e694a000000000000bfbe4980000000000040859040000000000020ad41c000000000000fb1f68000000000000d1fd7a000000000000241c1f8000000000001a9caa0000000000000abde42000000000000261a14800000000000010c5f4000000000001f85f1e00000000000111e959
 | 28 => 0x400000000000000000c00000000000000002400000000000000006880000000000000012ef0000000000000036e6000000000000009f2740000000000001cd66c000000000000539ab1000000000000f262880000000000003ebba3000000000000356e25e0000000000013370fd00000000000075b8790000000000003dab4d00000000000008d6d3c0000000000015a53bb000000000000a16a75000000000000098ce500000000000016939600000000000012681f400000000000061c6d78000000000001a8fbbc000000000001a21a1200000000000135b2a80000000000003a0da60000000000004df0ad4000000000003a9fa6c000000000000d2b2a900000000000059c6ef0000000000002f40c6000000000000335fe060000000000008cb915
 | 29 => 0x1400000000000000003e0000000000000000b800000000000000021700000000000000060fc00000000000001193a000000000000032f6e000000000000093c6c0000000000001ac7fbc000000000000da83ce00000000000012f840000000000000cfd8b88000000000005907d240000000000031d0ea2000000000001d6bda7000000000000bdd7ab00000000000059e7300000000000002bb0ff60000000000017f30ed000000000000d188c50000000000005179258000000000001ea6b5800000000000054d6c5
 | 30 => 0x200000000000000000700000000000000001400000000000000003b0000000000000000ab8000000000000001f19000000000000005a3100000000000001058f80000000000002f68b8000000000000897ddf0000000000008ebf6a000000000000047316c0000000000019fdb02000000000001f8e553
 | 31 => 0x800000000000000002400000000000000006800000000000000012f
 | _ => 0

-- The source table has 32 layers. Evaluate the same base-K scan with
-- a shared offset and no recursive calls in the inner loop.
private def solid (n d p : ℕ) : ℕ :=
  let off := Nat.mul 73 (Nat.sub 313 n)
  let v0 := 0
  let v1 := scaled d p (Nat.add (Nat.mul K v0) (Nat.shiftRight (layers 31) off))
  let v2 := scaled d p (Nat.add (Nat.mul K v1) (Nat.shiftRight (layers 30) off))
  let v3 := scaled d p (Nat.add (Nat.mul K v2) (Nat.shiftRight (layers 29) off))
  let v4 := scaled d p (Nat.add (Nat.mul K v3) (Nat.shiftRight (layers 28) off))
  let v5 := scaled d p (Nat.add (Nat.mul K v4) (Nat.shiftRight (layers 27) off))
  let v6 := scaled d p (Nat.add (Nat.mul K v5) (Nat.shiftRight (layers 26) off))
  let v7 := scaled d p (Nat.add (Nat.mul K v6) (Nat.shiftRight (layers 25) off))
  let v8 := scaled d p (Nat.add (Nat.mul K v7) (Nat.shiftRight (layers 24) off))
  let v9 := scaled d p (Nat.add (Nat.mul K v8) (Nat.shiftRight (layers 23) off))
  let v10 := scaled d p (Nat.add (Nat.mul K v9) (Nat.shiftRight (layers 22) off))
  let v11 := scaled d p (Nat.add (Nat.mul K v10) (Nat.shiftRight (layers 21) off))
  let v12 := scaled d p (Nat.add (Nat.mul K v11) (Nat.shiftRight (layers 20) off))
  let v13 := scaled d p (Nat.add (Nat.mul K v12) (Nat.shiftRight (layers 19) off))
  let v14 := scaled d p (Nat.add (Nat.mul K v13) (Nat.shiftRight (layers 18) off))
  let v15 := scaled d p (Nat.add (Nat.mul K v14) (Nat.shiftRight (layers 17) off))
  let v16 := scaled d p (Nat.add (Nat.mul K v15) (Nat.shiftRight (layers 16) off))
  let v17 := scaled d p (Nat.add (Nat.mul K v16) (Nat.shiftRight (layers 15) off))
  let v18 := scaled d p (Nat.add (Nat.mul K v17) (Nat.shiftRight (layers 14) off))
  let v19 := scaled d p (Nat.add (Nat.mul K v18) (Nat.shiftRight (layers 13) off))
  let v20 := scaled d p (Nat.add (Nat.mul K v19) (Nat.shiftRight (layers 12) off))
  let v21 := scaled d p (Nat.add (Nat.mul K v20) (Nat.shiftRight (layers 11) off))
  let v22 := scaled d p (Nat.add (Nat.mul K v21) (Nat.shiftRight (layers 10) off))
  let v23 := scaled d p (Nat.add (Nat.mul K v22) (Nat.shiftRight (layers 9) off))
  let v24 := scaled d p (Nat.add (Nat.mul K v23) (Nat.shiftRight (layers 8) off))
  let v25 := scaled d p (Nat.add (Nat.mul K v24) (Nat.shiftRight (layers 7) off))
  let v26 := scaled d p (Nat.add (Nat.mul K v25) (Nat.shiftRight (layers 6) off))
  let v27 := scaled d p (Nat.add (Nat.mul K v26) (Nat.shiftRight (layers 5) off))
  let v28 := scaled d p (Nat.add (Nat.mul K v27) (Nat.shiftRight (layers 4) off))
  let v29 := scaled d p (Nat.add (Nat.mul K v28) (Nat.shiftRight (layers 3) off))
  let v30 := scaled d p (Nat.add (Nat.mul K v29) (Nat.shiftRight (layers 2) off))
  let v31 := scaled d p (Nat.add (Nat.mul K v30) (Nat.shiftRight (layers 1) off))
  let v32 := scaled d p (Nat.add (Nat.mul K v31) (Nat.shiftRight (layers 0) off))
  v32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private lemma solid_eq (n d p : ℕ) : solid n d p = packScan layers n d p 32 := by
  rfl

private def run (n p : ℕ) : Bool :=
  let q := solid n (radix n) p
  q % B % p == 0 || rapid n p (p-2) q != 0 || rapid n p (p-3) q != 0

-- Only one inclusion for this sieve is required. A prime p > 313
-- must be coprime to 313!, and primes below that cutoff are checked
-- directly. The certificates verify each bit needed over the entire
-- range once. Every row then reuses that check.
private def eligible (p : ℕ) : Bool :=
  if p ≤ 313 then isPrimeB p else Nat.gcd p (Nat.factorial 313) == 1

private def flags : ℕ := 0x10824494416100430400410810084000080410826806930004400082010020d04124030080520082104080112820800080c10810c00186094414080c100040008028149000005000300921200000844001124121000044a0114400100100016106c10402004882902912002430ca01060020060008340104300804004209900108a40840a6110000480020090880020d801208841104104221000020060109a20148240064309200940940841200040a0810180802480114482980022006094090984402000514410082c101001008b00004009804000a4002802900004030090420102500400886920420004004110c20882110004082122422010c900020305200000a2906c100840340b60861105040840328000024045a0c02810112024500020000c10000190c84004002022110416810400006500880104102806404012000100900000000800132022420800014022c205a04a0182512100110c208041001024140809848001000a4c000140009820a00001025005004100208108121821800340908100044a00040800324000200a4106520100500806910010102004c208024009800100921020024044100848101020000a04301848220040940228929109800148041801029001000800020008200244000009128a2004090104d300000000b2084010402500804906030400404086810532800010090102402c82504000112830182484402802000086030814006c20002080004890510022180404804832c00100480080910c04000c841160200804208021044000a24a0882100c02120094830180430900000016000c00420400004192120020184080102d028821a00100020200221340001100108824040829024000840304100049304000840828808004060800201969204804304a20128224020b4404986002180000002084810824120890010000024420c10082c22802114820084112080190434802812c80400400000420906184014090122820020c82104400026400800006000100080426004c005244948000904221840200140840120a00244028901021840800b0104520c02420810814020904100490000512182404400000020122184000814c12402000c129028308000b0020100800c80010884190020402400c909944004a4100800002d028800004820868105241948020800021860800108929020204904200800000860948240004205220040820008008a21044909121120204240121001304004000200001005060b0434000000ca01204a2800402500110834880102182024c10810020d04500c008108020200948041009224020148360144104821a04108109204a4524002112800c040208941001008201004009960109000204900040100044004141808108260000808009000061308000848204045b00000125201800944b0802020c80400c02102010d841a40a01140020a04a00040844000260100920001101201800028868028044204041801200000100208860008a2434806902020486184082110900080484006082502006404820010502002500c10904810404114020080c32c000048840921020a0534802002810400020422114c108260b0ca0004110d005000a40008005005308000861204004044028821229800048000044008024000940800204865000008108000a2000094184502d04400810000c304a40a00000861208a01904240909308040000801140224a0020412080800124524c000008121a0430090104c02006104012804c021a0090000112020884010022110032502124434900120022120484004420c844208b00128009a2090480082002406080816014120020110806080810ca4100084182910404020800812002d004044120144208204000308024001000948820024228021940300041101845a08040000324005040041029305800240a0812100022420082182000580080c109028001040008060060320221840020804221040b00360808000000344000105008021108201104021000140909044200205848828049028a00b4820180430820180084000932000420404102000080110486102c02c820040241860021820308009168201820a0032810812986014880182410024504034010830504080026810110800124480100412482094884002020d00504c06880020900024092800510120480020004d028001048900809004220a04221101024841240228100200061a0814000000020010096010c309a2184082804d021a0480082102800426410034010400522000820180132004414080900010900090400082400c80024016804000086584802916100100024c06080510924500000090800026000c148168224040304a0010400006080084010422402004804116800120520022002800806404412084100c200108a28844101004000161940324205144009805005001204308824228a2500004802020584504030912410124020010084c10c024000068900004821908301169004000900a08925324060100a0004002000120c92082800d00000c229029000a20b40b2004802c005840268840001240a0410982030c00480424112012884134084814020800004880010820c800a40220020100a0430c801028221220100140841225840304220801104040004208121100800844101961220800348100148100a65a0c00910000802094024000c021041100068848124224a0404910002000120026110020c80104c84910400120034414180010420120c120065008a4420ca0082932020100882884502102490c000029000805200a41108224020808309044008a00104809908200825a4080914800826404082006810d00090802014510106490424016030c004004a0882110d04120400114120020420c12184420886420000000d000a40348b0082d10122484024010802520100402180812000084004100c120841900900944004224248040824200264044008040128004908060040109261148a20148224845000301801000800b4402012812882134c949001008a0510080906000502120492010d00886080406186932c004008840809200a00308020001124204240221905121040b0824882000820524c021008004000840a2910500006410424002d100001800b4880420420590020906010c001000a2890820c06000c10094422080020016086400580080c000149029004308100061225200000068841020065204320100024a0034002182022806180c140001220204048848104100a24048b0914010804024006180920520584006090810080020820196920000490484992c120020200b4806422480100804906010d840048b0106010084434430100502d021940328000201264900209120128041804868024300800240201844029824244028104104001a48120000109224104a2184d000200140960841000a04200109029004201100248128000060044200164005800308040928009a0004c001121129024908a0100410406084090814c124060a08140028328a01140021105109821a04a4106400d00424c021020201844004108004028060048a6180022120190810084c205801b0c120828220045900a0812522c04090014114002002034406914c00da45044009008128220808b6100430800500800880432100480c041861020a01a0486800502080104824012020580414010196c20c02100c32806d000020a04300809205020148a68100024061000249140108240204061121308860b0830092100000014082894c30922020092816000120480c921045004025148808101121864b0802810120c040a0024080d309001a40b4902020080510c94814c20c200804b0100d021260a44840868100241900820905101a0520402182930c04494022182010c80010cb0104002182124096104820420400482906400800080c36006032824114814010002104100c161028208201940a6900d128061244008921004a05300040104004a21248a2016012900490c061001308245908b00808105a20204069868124a4030420800c005840948148964229220200809828109225804a21064109820204120049125000848948105300865b00260841204a04244a2092522506000884996502500130c00806400d205048228141120804b4cb2000902d02014824890d02084580c10090930824594084102c22906090410180520da2524c969820200a65840a01148109824a40a6102c30c264100b28141324a4510436986900ca44304a49929325861b4cb7
private def passes (p : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight flags (Nat.div p 4)) 1) 1

private def sieve (j : ℕ) : Bool :=
  (List.range 448).all fun i =>
    let p := 4*(448*j+i)+3
    !eligible p || passes p

private lemma cover0 : sieve 0 = true := by decide +kernel
private lemma cover1 : sieve 1 = true := by decide +kernel
private lemma cover2 : sieve 2 = true := by decide +kernel
private lemma cover3 : sieve 3 = true := by decide +kernel
private lemma cover4 : sieve 4 = true := by decide +kernel
private lemma cover5 : sieve 5 = true := by decide +kernel
private lemma cover6 : sieve 6 = true := by decide +kernel
private lemma cover7 : sieve 7 = true := by decide +kernel
private lemma cover8 : sieve 8 = true := by decide +kernel
private lemma cover9 : sieve 9 = true := by decide +kernel
private lemma cover10 : sieve 10 = true := by decide +kernel
private lemma cover11 : sieve 11 = true := by decide +kernel
private lemma cover12 : sieve 12 = true := by decide +kernel
private lemma cover13 : sieve 13 = true := by decide +kernel
private lemma cover14 : sieve 14 = true := by decide +kernel
private lemma cover15 : sieve 15 = true := by decide +kernel
private lemma cover16 : sieve 16 = true := by decide +kernel
private lemma cover17 : sieve 17 = true := by decide +kernel
private lemma cover18 : sieve 18 = true := by decide +kernel
private lemma cover19 : sieve 19 = true := by decide +kernel
private lemma cover20 : sieve 20 = true := by decide +kernel
private lemma cover21 : sieve 21 = true := by decide +kernel
private lemma cover22 : sieve 22 = true := by decide +kernel
private lemma cover23 : sieve 23 = true := by decide +kernel
private lemma cover24 : sieve 24 = true := by decide +kernel
private lemma cover25 : sieve 25 = true := by decide +kernel
private lemma cover26 : sieve 26 = true := by decide +kernel
private lemma cover27 : sieve 27 = true := by decide +kernel
private lemma cover28 : sieve 28 = true := by decide +kernel
private lemma cover29 : sieve 29 = true := by decide +kernel
private lemma cover30 : sieve 30 = true := by decide +kernel
private lemma cover31 : sieve 31 = true := by decide +kernel
private lemma cover32 : sieve 32 = true := by decide +kernel
private lemma cover33 : sieve 33 = true := by decide +kernel
private lemma cover34 : sieve 34 = true := by decide +kernel
private lemma cover35 : sieve 35 = true := by decide +kernel
private lemma cover36 : sieve 36 = true := by decide +kernel
private lemma cover37 : sieve 37 = true := by decide +kernel
private lemma cover38 : sieve 38 = true := by decide +kernel
private lemma cover39 : sieve 39 = true := by decide +kernel
private lemma cover40 : sieve 40 = true := by decide +kernel
private lemma cover41 : sieve 41 = true := by decide +kernel
private lemma cover42 : sieve 42 = true := by decide +kernel
private lemma cover43 : sieve 43 = true := by decide +kernel
private lemma cover44 : sieve 44 = true := by decide +kernel
private lemma cover45 : sieve 45 = true := by decide +kernel
private lemma cover46 : sieve 46 = true := by decide +kernel
private lemma cover47 : sieve 47 = true := by decide +kernel
private lemma cover48 : sieve 48 = true := by decide +kernel
private lemma cover49 : sieve 49 = true := by decide +kernel
private lemma cover50 : sieve 50 = true := by decide +kernel
private lemma cover51 : sieve 51 = true := by decide +kernel
private lemma cover52 : sieve 52 = true := by decide +kernel
private lemma cover53 : sieve 53 = true := by decide +kernel
private lemma cover54 : sieve 54 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private lemma sieve_all (j : ℕ) (hj : j ≤ 54) : sieve j = true := by
  interval_cases j
  · exact cover0
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8
  · exact cover9
  · exact cover10
  · exact cover11
  · exact cover12
  · exact cover13
  · exact cover14
  · exact cover15
  · exact cover16
  · exact cover17
  · exact cover18
  · exact cover19
  · exact cover20
  · exact cover21
  · exact cover22
  · exact cover23
  · exact cover24
  · exact cover25
  · exact cover26
  · exact cover27
  · exact cover28
  · exact cover29
  · exact cover30
  · exact cover31
  · exact cover32
  · exact cover33
  · exact cover34
  · exact cover35
  · exact cover36
  · exact cover37
  · exact cover38
  · exact cover39
  · exact cover40
  · exact cover41
  · exact cover42
  · exact cover43
  · exact cover44
  · exact cover45
  · exact cover46
  · exact cover47
  · exact cover48
  · exact cover49
  · exact cover50
  · exact cover51
  · exact cover52
  · exact cover53
  · exact cover54

private lemma keep {p : ℕ} (hp : p.Prime) (hr : p%4=3) (bound : p < 313*314) :
    passes p = true := by
  have ok := sieve_all (p/1792) (by omega)
  have picked := List.all_eq_true.mp ok (p/4%448) (List.mem_range.mpr (by omega))
  rw [show 4 * (448 * (p/1792) + p/4%448) + 3 = p by omega] at picked
  have h : eligible p = true := by
    unfold eligible
    split
    · exact isPrimeB_of_prime hp
    exact beq_iff_eq.mpr (hp.coprime_factorial_of_lt (by omega))
  simpa only [h, Bool.not_true, Bool.false_or] using picked

private def block (n j : ℕ) : Bool :=
  (List.range 448).all fun i =>
    let p := 4*(448*j+i)+3
    p < 2*n+3 || n*(n+1) ≤ p || !passes p || run n p

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tabgood : layerCheck layers = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tabvals : (List.range 314).all
    (fun i => actual layers 32 i == schroderFast (313-i)) = true := by decide +kernel

private lemma tab {i : ℕ} (hi : i ≤ 313) : actual layers 32 i = schroder (313-i) := by
  rw [← schroderFast_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp tabvals i (List.mem_range.mpr (by omega)))

private lemma run_sound {n p : ℕ} (hn : 13 < n) (hn' : n ≤ 313)
    (hp : p.Prime) (hl : 2*n+3 ≤ p) (hh : p < n*(n+1))
    (hs : (schroder n : ZMod p) ≠ 0) (h : run n p = true) :
    ¬ schroderPoly p n ∣ (X^(p-1)-1 : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : n < 2^(radix n) := by unfold radix; split_ifs <;> norm_num <;> omega
  have hb : p < 2^17 := hh.trans_le (by
    have : n*(n+1) ≤ 313*314 := Nat.mul_le_mul hn' (Nat.succ_le_succ hn')
    omega)
  obtain ⟨hq, ht, hz⟩ := packSpec layers tabgood hn' hd hp.pos hb 32 le_rfl
  let q := packScan layers n (radix n) p 32
  have hcoeff (i : ℕ) (hi : i ≤ n) : (dg q i : ZMod p) = schroder (n-i) := by
    dsimp [q]
    rw [ht,tab (by omega),show 313-(313-n+i) = n-i by omega]
  have hc : coded (ZMod p) (2^(radix n)) q = schroderPoly p n := by
    ext i
    rw [coded_coeff _ hq.2]
    by_cases hi : i ≤ n
    · rw [sch_coeff _ _ _ hi]; exact hcoeff i hi
    rw [hz _ (by omega),Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by rw [sch_degree]; omega)]
  have hq0 : q%B%p ≠ 0 := by
    intro he
    apply hs
    have hh0 := hcoeff 0 (by omega)
    rw [Nat.sub_zero, dg, pow_zero, Nat.div_one] at hh0
    rw [← hh0]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero he)
  have hdeg := sch_degree p n
  rw [← hc] at hdeg ⊢
  unfold run at h
  rw [solid_eq] at h
  change (q % B % p == 0 || rapid n p (p-2) q != 0 || rapid n p (p-3) q != 0) = true at h
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,hq0,false_or] at h
  rcases h with hr|hr
  · exact nonsplit (depth_bound hn' hh) (by omega) hb hq hdeg (by omega) (by omega) hr
  exact nonsplit (depth_bound hn' hh) (by omega) hb hq hdeg (by omega) (by omega) hr

private lemma block_sound {n p : ℕ} (hn : 13 < n) (hn' : n ≤ 313)
    (hp : p.Prime) (hl : 2*n+3 ≤ p) (hh : p < n*(n+1)) (hr : p%4=3)
    (hs : (schroder n : ZMod p) ≠ 0) (h : block n (p/1792) = true) :
    ¬ schroderPoly p n ∣ (X^(p-1)-1 : (ZMod p)[X]) := by
  have hpass : passes p = true := keep hp hr (lt_of_lt_of_le hh
    (Nat.mul_le_mul hn' (Nat.succ_le_succ hn')))
  have ht := List.all_eq_true.mp h (p/4%448) (List.mem_range.mpr (by omega))
  rw [show 4 * (448 * (p/1792) + p/4%448) + 3 = p by omega] at ht
  apply run_sound hn hn' hp hl hh hs
  simpa only [hpass, Bool.not_true, not_lt_of_ge hl, not_le_of_gt hh, decide_false,
    Bool.false_or] using ht

private def indices : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private lemma picked {n : ℕ} (hn : 13 < n) (hn' : n ≤ 313) (hp : n.Prime) :
    n ∈ indices := by
  have hc : (List.range 314).all
      (fun i => i ≤ 13 || !isPrimeB i || indices.contains i) = true := by decide +kernel
  have h := List.all_eq_true.mp hc n (List.mem_range.mpr (by omega))
  simpa only [not_le_of_gt hn, decide_false, isPrimeB_of_prime hp, Bool.not_true,
    Bool.false_or, List.contains_iff_mem] using h

private lemma b17_0 : block 17 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row17 (i : ℕ) (hi : i ≤ 0) : block 17 i = true := by
  interval_cases i
  · exact b17_0
private lemma b19_0 : block 19 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row19 (i : ℕ) (hi : i ≤ 0) : block 19 i = true := by
  interval_cases i
  · exact b19_0
private lemma b23_0 : block 23 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row23 (i : ℕ) (hi : i ≤ 0) : block 23 i = true := by
  interval_cases i
  · exact b23_0
private lemma b29_0 : block 29 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row29 (i : ℕ) (hi : i ≤ 0) : block 29 i = true := by
  interval_cases i
  · exact b29_0
private lemma b31_0 : block 31 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row31 (i : ℕ) (hi : i ≤ 0) : block 31 i = true := by
  interval_cases i
  · exact b31_0
private lemma b37_0 : block 37 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row37 (i : ℕ) (hi : i ≤ 0) : block 37 i = true := by
  interval_cases i
  · exact b37_0
private lemma b41_0 : block 41 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row41 (i : ℕ) (hi : i ≤ 0) : block 41 i = true := by
  interval_cases i
  · exact b41_0
private lemma b43_0 : block 43 0 = true := by decide +kernel
private lemma b43_1 : block 43 1 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row43 (i : ℕ) (hi : i ≤ 1) : block 43 i = true := by
  interval_cases i
  · exact b43_0
  · exact b43_1
private lemma b47_0 : block 47 0 = true := by decide +kernel
private lemma b47_1 : block 47 1 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row47 (i : ℕ) (hi : i ≤ 1) : block 47 i = true := by
  interval_cases i
  · exact b47_0
  · exact b47_1
private lemma b53_0 : block 53 0 = true := by decide +kernel
private lemma b53_1 : block 53 1 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row53 (i : ℕ) (hi : i ≤ 1) : block 53 i = true := by
  interval_cases i
  · exact b53_0
  · exact b53_1
private lemma b59_0 : block 59 0 = true := by decide +kernel
private lemma b59_1 : block 59 1 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row59 (i : ℕ) (hi : i ≤ 1) : block 59 i = true := by
  interval_cases i
  · exact b59_0
  · exact b59_1
private lemma b61_0 : block 61 0 = true := by decide +kernel
private lemma b61_1 : block 61 1 = true := by decide +kernel
private lemma b61_2 : block 61 2 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row61 (i : ℕ) (hi : i ≤ 2) : block 61 i = true := by
  interval_cases i
  · exact b61_0
  · exact b61_1
  · exact b61_2
private lemma b67_0 : block 67 0 = true := by decide +kernel
private lemma b67_1 : block 67 1 = true := by decide +kernel
private lemma b67_2 : block 67 2 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row67 (i : ℕ) (hi : i ≤ 2) : block 67 i = true := by
  interval_cases i
  · exact b67_0
  · exact b67_1
  · exact b67_2
private lemma b71_0 : block 71 0 = true := by decide +kernel
private lemma b71_1 : block 71 1 = true := by decide +kernel
private lemma b71_2 : block 71 2 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row71 (i : ℕ) (hi : i ≤ 2) : block 71 i = true := by
  interval_cases i
  · exact b71_0
  · exact b71_1
  · exact b71_2
private lemma b73_0 : block 73 0 = true := by decide +kernel
private lemma b73_1 : block 73 1 = true := by decide +kernel
private lemma b73_2 : block 73 2 = true := by decide +kernel
private lemma b73_3 : block 73 3 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row73 (i : ℕ) (hi : i ≤ 3) : block 73 i = true := by
  interval_cases i
  · exact b73_0
  · exact b73_1
  · exact b73_2
  · exact b73_3
private lemma b79_0 : block 79 0 = true := by decide +kernel
private lemma b79_1 : block 79 1 = true := by decide +kernel
private lemma b79_2 : block 79 2 = true := by decide +kernel
private lemma b79_3 : block 79 3 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row79 (i : ℕ) (hi : i ≤ 3) : block 79 i = true := by
  interval_cases i
  · exact b79_0
  · exact b79_1
  · exact b79_2
  · exact b79_3
private lemma b83_0 : block 83 0 = true := by decide +kernel
private lemma b83_1 : block 83 1 = true := by decide +kernel
private lemma b83_2 : block 83 2 = true := by decide +kernel
private lemma b83_3 : block 83 3 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row83 (i : ℕ) (hi : i ≤ 3) : block 83 i = true := by
  interval_cases i
  · exact b83_0
  · exact b83_1
  · exact b83_2
  · exact b83_3
private lemma b89_0 : block 89 0 = true := by decide +kernel
private lemma b89_1 : block 89 1 = true := by decide +kernel
private lemma b89_2 : block 89 2 = true := by decide +kernel
private lemma b89_3 : block 89 3 = true := by decide +kernel
private lemma b89_4 : block 89 4 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row89 (i : ℕ) (hi : i ≤ 4) : block 89 i = true := by
  interval_cases i
  · exact b89_0
  · exact b89_1
  · exact b89_2
  · exact b89_3
  · exact b89_4
private lemma b97_0 : block 97 0 = true := by decide +kernel
private lemma b97_1 : block 97 1 = true := by decide +kernel
private lemma b97_2 : block 97 2 = true := by decide +kernel
private lemma b97_3 : block 97 3 = true := by decide +kernel
private lemma b97_4 : block 97 4 = true := by decide +kernel
private lemma b97_5 : block 97 5 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row97 (i : ℕ) (hi : i ≤ 5) : block 97 i = true := by
  interval_cases i
  · exact b97_0
  · exact b97_1
  · exact b97_2
  · exact b97_3
  · exact b97_4
  · exact b97_5
private lemma b101_0 : block 101 0 = true := by decide +kernel
private lemma b101_1 : block 101 1 = true := by decide +kernel
private lemma b101_2 : block 101 2 = true := by decide +kernel
private lemma b101_3 : block 101 3 = true := by decide +kernel
private lemma b101_4 : block 101 4 = true := by decide +kernel
private lemma b101_5 : block 101 5 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row101 (i : ℕ) (hi : i ≤ 5) : block 101 i = true := by
  interval_cases i
  · exact b101_0
  · exact b101_1
  · exact b101_2
  · exact b101_3
  · exact b101_4
  · exact b101_5
private lemma b103_0 : block 103 0 = true := by decide +kernel
private lemma b103_1 : block 103 1 = true := by decide +kernel
private lemma b103_2 : block 103 2 = true := by decide +kernel
private lemma b103_3 : block 103 3 = true := by decide +kernel
private lemma b103_4 : block 103 4 = true := by decide +kernel
private lemma b103_5 : block 103 5 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row103 (i : ℕ) (hi : i ≤ 5) : block 103 i = true := by
  interval_cases i
  · exact b103_0
  · exact b103_1
  · exact b103_2
  · exact b103_3
  · exact b103_4
  · exact b103_5
private lemma b107_0 : block 107 0 = true := by decide +kernel
private lemma b107_1 : block 107 1 = true := by decide +kernel
private lemma b107_2 : block 107 2 = true := by decide +kernel
private lemma b107_3 : block 107 3 = true := by decide +kernel
private lemma b107_4 : block 107 4 = true := by decide +kernel
private lemma b107_5 : block 107 5 = true := by decide +kernel
private lemma b107_6 : block 107 6 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row107 (i : ℕ) (hi : i ≤ 6) : block 107 i = true := by
  interval_cases i
  · exact b107_0
  · exact b107_1
  · exact b107_2
  · exact b107_3
  · exact b107_4
  · exact b107_5
  · exact b107_6
private lemma b109_0 : block 109 0 = true := by decide +kernel
private lemma b109_1 : block 109 1 = true := by decide +kernel
private lemma b109_2 : block 109 2 = true := by decide +kernel
private lemma b109_3 : block 109 3 = true := by decide +kernel
private lemma b109_4 : block 109 4 = true := by decide +kernel
private lemma b109_5 : block 109 5 = true := by decide +kernel
private lemma b109_6 : block 109 6 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row109 (i : ℕ) (hi : i ≤ 6) : block 109 i = true := by
  interval_cases i
  · exact b109_0
  · exact b109_1
  · exact b109_2
  · exact b109_3
  · exact b109_4
  · exact b109_5
  · exact b109_6
private lemma b113_0 : block 113 0 = true := by decide +kernel
private lemma b113_1 : block 113 1 = true := by decide +kernel
private lemma b113_2 : block 113 2 = true := by decide +kernel
private lemma b113_3 : block 113 3 = true := by decide +kernel
private lemma b113_4 : block 113 4 = true := by decide +kernel
private lemma b113_5 : block 113 5 = true := by decide +kernel
private lemma b113_6 : block 113 6 = true := by decide +kernel
private lemma b113_7 : block 113 7 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row113 (i : ℕ) (hi : i ≤ 7) : block 113 i = true := by
  interval_cases i
  · exact b113_0
  · exact b113_1
  · exact b113_2
  · exact b113_3
  · exact b113_4
  · exact b113_5
  · exact b113_6
  · exact b113_7
private lemma b127_0 : block 127 0 = true := by decide +kernel
private lemma b127_1 : block 127 1 = true := by decide +kernel
private lemma b127_2 : block 127 2 = true := by decide +kernel
private lemma b127_3 : block 127 3 = true := by decide +kernel
private lemma b127_4 : block 127 4 = true := by decide +kernel
private lemma b127_5 : block 127 5 = true := by decide +kernel
private lemma b127_6 : block 127 6 = true := by decide +kernel
private lemma b127_7 : block 127 7 = true := by decide +kernel
private lemma b127_8 : block 127 8 = true := by decide +kernel
private lemma b127_9 : block 127 9 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row127 (i : ℕ) (hi : i ≤ 9) : block 127 i = true := by
  interval_cases i
  · exact b127_0
  · exact b127_1
  · exact b127_2
  · exact b127_3
  · exact b127_4
  · exact b127_5
  · exact b127_6
  · exact b127_7
  · exact b127_8
  · exact b127_9
private lemma b131_0 : block 131 0 = true := by decide +kernel
private lemma b131_1 : block 131 1 = true := by decide +kernel
private lemma b131_2 : block 131 2 = true := by decide +kernel
private lemma b131_3 : block 131 3 = true := by decide +kernel
private lemma b131_4 : block 131 4 = true := by decide +kernel
private lemma b131_5 : block 131 5 = true := by decide +kernel
private lemma b131_6 : block 131 6 = true := by decide +kernel
private lemma b131_7 : block 131 7 = true := by decide +kernel
private lemma b131_8 : block 131 8 = true := by decide +kernel
private lemma b131_9 : block 131 9 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row131 (i : ℕ) (hi : i ≤ 9) : block 131 i = true := by
  interval_cases i
  · exact b131_0
  · exact b131_1
  · exact b131_2
  · exact b131_3
  · exact b131_4
  · exact b131_5
  · exact b131_6
  · exact b131_7
  · exact b131_8
  · exact b131_9
private lemma b137_0 : block 137 0 = true := by decide +kernel
private lemma b137_1 : block 137 1 = true := by decide +kernel
private lemma b137_2 : block 137 2 = true := by decide +kernel
private lemma b137_3 : block 137 3 = true := by decide +kernel
private lemma b137_4 : block 137 4 = true := by decide +kernel
private lemma b137_5 : block 137 5 = true := by decide +kernel
private lemma b137_6 : block 137 6 = true := by decide +kernel
private lemma b137_7 : block 137 7 = true := by decide +kernel
private lemma b137_8 : block 137 8 = true := by decide +kernel
private lemma b137_9 : block 137 9 = true := by decide +kernel
private lemma b137_10 : block 137 10 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row137 (i : ℕ) (hi : i ≤ 10) : block 137 i = true := by
  interval_cases i
  · exact b137_0
  · exact b137_1
  · exact b137_2
  · exact b137_3
  · exact b137_4
  · exact b137_5
  · exact b137_6
  · exact b137_7
  · exact b137_8
  · exact b137_9
  · exact b137_10
private lemma b139_0 : block 139 0 = true := by decide +kernel
private lemma b139_1 : block 139 1 = true := by decide +kernel
private lemma b139_2 : block 139 2 = true := by decide +kernel
private lemma b139_3 : block 139 3 = true := by decide +kernel
private lemma b139_4 : block 139 4 = true := by decide +kernel
private lemma b139_5 : block 139 5 = true := by decide +kernel
private lemma b139_6 : block 139 6 = true := by decide +kernel
private lemma b139_7 : block 139 7 = true := by decide +kernel
private lemma b139_8 : block 139 8 = true := by decide +kernel
private lemma b139_9 : block 139 9 = true := by decide +kernel
private lemma b139_10 : block 139 10 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row139 (i : ℕ) (hi : i ≤ 10) : block 139 i = true := by
  interval_cases i
  · exact b139_0
  · exact b139_1
  · exact b139_2
  · exact b139_3
  · exact b139_4
  · exact b139_5
  · exact b139_6
  · exact b139_7
  · exact b139_8
  · exact b139_9
  · exact b139_10
private lemma b149_0 : block 149 0 = true := by decide +kernel
private lemma b149_1 : block 149 1 = true := by decide +kernel
private lemma b149_2 : block 149 2 = true := by decide +kernel
private lemma b149_3 : block 149 3 = true := by decide +kernel
private lemma b149_4 : block 149 4 = true := by decide +kernel
private lemma b149_5 : block 149 5 = true := by decide +kernel
private lemma b149_6 : block 149 6 = true := by decide +kernel
private lemma b149_7 : block 149 7 = true := by decide +kernel
private lemma b149_8 : block 149 8 = true := by decide +kernel
private lemma b149_9 : block 149 9 = true := by decide +kernel
private lemma b149_10 : block 149 10 = true := by decide +kernel
private lemma b149_11 : block 149 11 = true := by decide +kernel
private lemma b149_12 : block 149 12 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row149 (i : ℕ) (hi : i ≤ 12) : block 149 i = true := by
  interval_cases i
  · exact b149_0
  · exact b149_1
  · exact b149_2
  · exact b149_3
  · exact b149_4
  · exact b149_5
  · exact b149_6
  · exact b149_7
  · exact b149_8
  · exact b149_9
  · exact b149_10
  · exact b149_11
  · exact b149_12
private lemma b151_0 : block 151 0 = true := by decide +kernel
private lemma b151_1 : block 151 1 = true := by decide +kernel
private lemma b151_2 : block 151 2 = true := by decide +kernel
private lemma b151_3 : block 151 3 = true := by decide +kernel
private lemma b151_4 : block 151 4 = true := by decide +kernel
private lemma b151_5 : block 151 5 = true := by decide +kernel
private lemma b151_6 : block 151 6 = true := by decide +kernel
private lemma b151_7 : block 151 7 = true := by decide +kernel
private lemma b151_8 : block 151 8 = true := by decide +kernel
private lemma b151_9 : block 151 9 = true := by decide +kernel
private lemma b151_10 : block 151 10 = true := by decide +kernel
private lemma b151_11 : block 151 11 = true := by decide +kernel
private lemma b151_12 : block 151 12 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row151 (i : ℕ) (hi : i ≤ 12) : block 151 i = true := by
  interval_cases i
  · exact b151_0
  · exact b151_1
  · exact b151_2
  · exact b151_3
  · exact b151_4
  · exact b151_5
  · exact b151_6
  · exact b151_7
  · exact b151_8
  · exact b151_9
  · exact b151_10
  · exact b151_11
  · exact b151_12
private lemma b157_0 : block 157 0 = true := by decide +kernel
private lemma b157_1 : block 157 1 = true := by decide +kernel
private lemma b157_2 : block 157 2 = true := by decide +kernel
private lemma b157_3 : block 157 3 = true := by decide +kernel
private lemma b157_4 : block 157 4 = true := by decide +kernel
private lemma b157_5 : block 157 5 = true := by decide +kernel
private lemma b157_6 : block 157 6 = true := by decide +kernel
private lemma b157_7 : block 157 7 = true := by decide +kernel
private lemma b157_8 : block 157 8 = true := by decide +kernel
private lemma b157_9 : block 157 9 = true := by decide +kernel
private lemma b157_10 : block 157 10 = true := by decide +kernel
private lemma b157_11 : block 157 11 = true := by decide +kernel
private lemma b157_12 : block 157 12 = true := by decide +kernel
private lemma b157_13 : block 157 13 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row157 (i : ℕ) (hi : i ≤ 13) : block 157 i = true := by
  interval_cases i
  · exact b157_0
  · exact b157_1
  · exact b157_2
  · exact b157_3
  · exact b157_4
  · exact b157_5
  · exact b157_6
  · exact b157_7
  · exact b157_8
  · exact b157_9
  · exact b157_10
  · exact b157_11
  · exact b157_12
  · exact b157_13
private lemma b163_0 : block 163 0 = true := by decide +kernel
private lemma b163_1 : block 163 1 = true := by decide +kernel
private lemma b163_2 : block 163 2 = true := by decide +kernel
private lemma b163_3 : block 163 3 = true := by decide +kernel
private lemma b163_4 : block 163 4 = true := by decide +kernel
private lemma b163_5 : block 163 5 = true := by decide +kernel
private lemma b163_6 : block 163 6 = true := by decide +kernel
private lemma b163_7 : block 163 7 = true := by decide +kernel
private lemma b163_8 : block 163 8 = true := by decide +kernel
private lemma b163_9 : block 163 9 = true := by decide +kernel
private lemma b163_10 : block 163 10 = true := by decide +kernel
private lemma b163_11 : block 163 11 = true := by decide +kernel
private lemma b163_12 : block 163 12 = true := by decide +kernel
private lemma b163_13 : block 163 13 = true := by decide +kernel
private lemma b163_14 : block 163 14 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row163 (i : ℕ) (hi : i ≤ 14) : block 163 i = true := by
  interval_cases i
  · exact b163_0
  · exact b163_1
  · exact b163_2
  · exact b163_3
  · exact b163_4
  · exact b163_5
  · exact b163_6
  · exact b163_7
  · exact b163_8
  · exact b163_9
  · exact b163_10
  · exact b163_11
  · exact b163_12
  · exact b163_13
  · exact b163_14
private lemma b167_0 : block 167 0 = true := by decide +kernel
private lemma b167_1 : block 167 1 = true := by decide +kernel
private lemma b167_2 : block 167 2 = true := by decide +kernel
private lemma b167_3 : block 167 3 = true := by decide +kernel
private lemma b167_4 : block 167 4 = true := by decide +kernel
private lemma b167_5 : block 167 5 = true := by decide +kernel
private lemma b167_6 : block 167 6 = true := by decide +kernel
private lemma b167_7 : block 167 7 = true := by decide +kernel
private lemma b167_8 : block 167 8 = true := by decide +kernel
private lemma b167_9 : block 167 9 = true := by decide +kernel
private lemma b167_10 : block 167 10 = true := by decide +kernel
private lemma b167_11 : block 167 11 = true := by decide +kernel
private lemma b167_12 : block 167 12 = true := by decide +kernel
private lemma b167_13 : block 167 13 = true := by decide +kernel
private lemma b167_14 : block 167 14 = true := by decide +kernel
private lemma b167_15 : block 167 15 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row167 (i : ℕ) (hi : i ≤ 15) : block 167 i = true := by
  interval_cases i
  · exact b167_0
  · exact b167_1
  · exact b167_2
  · exact b167_3
  · exact b167_4
  · exact b167_5
  · exact b167_6
  · exact b167_7
  · exact b167_8
  · exact b167_9
  · exact b167_10
  · exact b167_11
  · exact b167_12
  · exact b167_13
  · exact b167_14
  · exact b167_15
private lemma b173_0 : block 173 0 = true := by decide +kernel
private lemma b173_1 : block 173 1 = true := by decide +kernel
private lemma b173_2 : block 173 2 = true := by decide +kernel
private lemma b173_3 : block 173 3 = true := by decide +kernel
private lemma b173_4 : block 173 4 = true := by decide +kernel
private lemma b173_5 : block 173 5 = true := by decide +kernel
private lemma b173_6 : block 173 6 = true := by decide +kernel
private lemma b173_7 : block 173 7 = true := by decide +kernel
private lemma b173_8 : block 173 8 = true := by decide +kernel
private lemma b173_9 : block 173 9 = true := by decide +kernel
private lemma b173_10 : block 173 10 = true := by decide +kernel
private lemma b173_11 : block 173 11 = true := by decide +kernel
private lemma b173_12 : block 173 12 = true := by decide +kernel
private lemma b173_13 : block 173 13 = true := by decide +kernel
private lemma b173_14 : block 173 14 = true := by decide +kernel
private lemma b173_15 : block 173 15 = true := by decide +kernel
private lemma b173_16 : block 173 16 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row173 (i : ℕ) (hi : i ≤ 16) : block 173 i = true := by
  interval_cases i
  · exact b173_0
  · exact b173_1
  · exact b173_2
  · exact b173_3
  · exact b173_4
  · exact b173_5
  · exact b173_6
  · exact b173_7
  · exact b173_8
  · exact b173_9
  · exact b173_10
  · exact b173_11
  · exact b173_12
  · exact b173_13
  · exact b173_14
  · exact b173_15
  · exact b173_16
private lemma b179_0 : block 179 0 = true := by decide +kernel
private lemma b179_1 : block 179 1 = true := by decide +kernel
private lemma b179_2 : block 179 2 = true := by decide +kernel
private lemma b179_3 : block 179 3 = true := by decide +kernel
private lemma b179_4 : block 179 4 = true := by decide +kernel
private lemma b179_5 : block 179 5 = true := by decide +kernel
private lemma b179_6 : block 179 6 = true := by decide +kernel
private lemma b179_7 : block 179 7 = true := by decide +kernel
private lemma b179_8 : block 179 8 = true := by decide +kernel
private lemma b179_9 : block 179 9 = true := by decide +kernel
private lemma b179_10 : block 179 10 = true := by decide +kernel
private lemma b179_11 : block 179 11 = true := by decide +kernel
private lemma b179_12 : block 179 12 = true := by decide +kernel
private lemma b179_13 : block 179 13 = true := by decide +kernel
private lemma b179_14 : block 179 14 = true := by decide +kernel
private lemma b179_15 : block 179 15 = true := by decide +kernel
private lemma b179_16 : block 179 16 = true := by decide +kernel
private lemma b179_17 : block 179 17 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row179 (i : ℕ) (hi : i ≤ 17) : block 179 i = true := by
  interval_cases i
  · exact b179_0
  · exact b179_1
  · exact b179_2
  · exact b179_3
  · exact b179_4
  · exact b179_5
  · exact b179_6
  · exact b179_7
  · exact b179_8
  · exact b179_9
  · exact b179_10
  · exact b179_11
  · exact b179_12
  · exact b179_13
  · exact b179_14
  · exact b179_15
  · exact b179_16
  · exact b179_17
private lemma b181_0 : block 181 0 = true := by decide +kernel
private lemma b181_1 : block 181 1 = true := by decide +kernel
private lemma b181_2 : block 181 2 = true := by decide +kernel
private lemma b181_3 : block 181 3 = true := by decide +kernel
private lemma b181_4 : block 181 4 = true := by decide +kernel
private lemma b181_5 : block 181 5 = true := by decide +kernel
private lemma b181_6 : block 181 6 = true := by decide +kernel
private lemma b181_7 : block 181 7 = true := by decide +kernel
private lemma b181_8 : block 181 8 = true := by decide +kernel
private lemma b181_9 : block 181 9 = true := by decide +kernel
private lemma b181_10 : block 181 10 = true := by decide +kernel
private lemma b181_11 : block 181 11 = true := by decide +kernel
private lemma b181_12 : block 181 12 = true := by decide +kernel
private lemma b181_13 : block 181 13 = true := by decide +kernel
private lemma b181_14 : block 181 14 = true := by decide +kernel
private lemma b181_15 : block 181 15 = true := by decide +kernel
private lemma b181_16 : block 181 16 = true := by decide +kernel
private lemma b181_17 : block 181 17 = true := by decide +kernel
private lemma b181_18 : block 181 18 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row181 (i : ℕ) (hi : i ≤ 18) : block 181 i = true := by
  interval_cases i
  · exact b181_0
  · exact b181_1
  · exact b181_2
  · exact b181_3
  · exact b181_4
  · exact b181_5
  · exact b181_6
  · exact b181_7
  · exact b181_8
  · exact b181_9
  · exact b181_10
  · exact b181_11
  · exact b181_12
  · exact b181_13
  · exact b181_14
  · exact b181_15
  · exact b181_16
  · exact b181_17
  · exact b181_18
private lemma b191_0 : block 191 0 = true := by decide +kernel
private lemma b191_1 : block 191 1 = true := by decide +kernel
private lemma b191_2 : block 191 2 = true := by decide +kernel
private lemma b191_3 : block 191 3 = true := by decide +kernel
private lemma b191_4 : block 191 4 = true := by decide +kernel
private lemma b191_5 : block 191 5 = true := by decide +kernel
private lemma b191_6 : block 191 6 = true := by decide +kernel
private lemma b191_7 : block 191 7 = true := by decide +kernel
private lemma b191_8 : block 191 8 = true := by decide +kernel
private lemma b191_9 : block 191 9 = true := by decide +kernel
private lemma b191_10 : block 191 10 = true := by decide +kernel
private lemma b191_11 : block 191 11 = true := by decide +kernel
private lemma b191_12 : block 191 12 = true := by decide +kernel
private lemma b191_13 : block 191 13 = true := by decide +kernel
private lemma b191_14 : block 191 14 = true := by decide +kernel
private lemma b191_15 : block 191 15 = true := by decide +kernel
private lemma b191_16 : block 191 16 = true := by decide +kernel
private lemma b191_17 : block 191 17 = true := by decide +kernel
private lemma b191_18 : block 191 18 = true := by decide +kernel
private lemma b191_19 : block 191 19 = true := by decide +kernel
private lemma b191_20 : block 191 20 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row191 (i : ℕ) (hi : i ≤ 20) : block 191 i = true := by
  interval_cases i
  · exact b191_0
  · exact b191_1
  · exact b191_2
  · exact b191_3
  · exact b191_4
  · exact b191_5
  · exact b191_6
  · exact b191_7
  · exact b191_8
  · exact b191_9
  · exact b191_10
  · exact b191_11
  · exact b191_12
  · exact b191_13
  · exact b191_14
  · exact b191_15
  · exact b191_16
  · exact b191_17
  · exact b191_18
  · exact b191_19
  · exact b191_20
private lemma b193_0 : block 193 0 = true := by decide +kernel
private lemma b193_1 : block 193 1 = true := by decide +kernel
private lemma b193_2 : block 193 2 = true := by decide +kernel
private lemma b193_3 : block 193 3 = true := by decide +kernel
private lemma b193_4 : block 193 4 = true := by decide +kernel
private lemma b193_5 : block 193 5 = true := by decide +kernel
private lemma b193_6 : block 193 6 = true := by decide +kernel
private lemma b193_7 : block 193 7 = true := by decide +kernel
private lemma b193_8 : block 193 8 = true := by decide +kernel
private lemma b193_9 : block 193 9 = true := by decide +kernel
private lemma b193_10 : block 193 10 = true := by decide +kernel
private lemma b193_11 : block 193 11 = true := by decide +kernel
private lemma b193_12 : block 193 12 = true := by decide +kernel
private lemma b193_13 : block 193 13 = true := by decide +kernel
private lemma b193_14 : block 193 14 = true := by decide +kernel
private lemma b193_15 : block 193 15 = true := by decide +kernel
private lemma b193_16 : block 193 16 = true := by decide +kernel
private lemma b193_17 : block 193 17 = true := by decide +kernel
private lemma b193_18 : block 193 18 = true := by decide +kernel
private lemma b193_19 : block 193 19 = true := by decide +kernel
private lemma b193_20 : block 193 20 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row193 (i : ℕ) (hi : i ≤ 20) : block 193 i = true := by
  interval_cases i
  · exact b193_0
  · exact b193_1
  · exact b193_2
  · exact b193_3
  · exact b193_4
  · exact b193_5
  · exact b193_6
  · exact b193_7
  · exact b193_8
  · exact b193_9
  · exact b193_10
  · exact b193_11
  · exact b193_12
  · exact b193_13
  · exact b193_14
  · exact b193_15
  · exact b193_16
  · exact b193_17
  · exact b193_18
  · exact b193_19
  · exact b193_20
private lemma b197_0 : block 197 0 = true := by decide +kernel
private lemma b197_1 : block 197 1 = true := by decide +kernel
private lemma b197_2 : block 197 2 = true := by decide +kernel
private lemma b197_3 : block 197 3 = true := by decide +kernel
private lemma b197_4 : block 197 4 = true := by decide +kernel
private lemma b197_5 : block 197 5 = true := by decide +kernel
private lemma b197_6 : block 197 6 = true := by decide +kernel
private lemma b197_7 : block 197 7 = true := by decide +kernel
private lemma b197_8 : block 197 8 = true := by decide +kernel
private lemma b197_9 : block 197 9 = true := by decide +kernel
private lemma b197_10 : block 197 10 = true := by decide +kernel
private lemma b197_11 : block 197 11 = true := by decide +kernel
private lemma b197_12 : block 197 12 = true := by decide +kernel
private lemma b197_13 : block 197 13 = true := by decide +kernel
private lemma b197_14 : block 197 14 = true := by decide +kernel
private lemma b197_15 : block 197 15 = true := by decide +kernel
private lemma b197_16 : block 197 16 = true := by decide +kernel
private lemma b197_17 : block 197 17 = true := by decide +kernel
private lemma b197_18 : block 197 18 = true := by decide +kernel
private lemma b197_19 : block 197 19 = true := by decide +kernel
private lemma b197_20 : block 197 20 = true := by decide +kernel
private lemma b197_21 : block 197 21 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row197 (i : ℕ) (hi : i ≤ 21) : block 197 i = true := by
  interval_cases i
  · exact b197_0
  · exact b197_1
  · exact b197_2
  · exact b197_3
  · exact b197_4
  · exact b197_5
  · exact b197_6
  · exact b197_7
  · exact b197_8
  · exact b197_9
  · exact b197_10
  · exact b197_11
  · exact b197_12
  · exact b197_13
  · exact b197_14
  · exact b197_15
  · exact b197_16
  · exact b197_17
  · exact b197_18
  · exact b197_19
  · exact b197_20
  · exact b197_21
private lemma b199_0 : block 199 0 = true := by decide +kernel
private lemma b199_1 : block 199 1 = true := by decide +kernel
private lemma b199_2 : block 199 2 = true := by decide +kernel
private lemma b199_3 : block 199 3 = true := by decide +kernel
private lemma b199_4 : block 199 4 = true := by decide +kernel
private lemma b199_5 : block 199 5 = true := by decide +kernel
private lemma b199_6 : block 199 6 = true := by decide +kernel
private lemma b199_7 : block 199 7 = true := by decide +kernel
private lemma b199_8 : block 199 8 = true := by decide +kernel
private lemma b199_9 : block 199 9 = true := by decide +kernel
private lemma b199_10 : block 199 10 = true := by decide +kernel
private lemma b199_11 : block 199 11 = true := by decide +kernel
private lemma b199_12 : block 199 12 = true := by decide +kernel
private lemma b199_13 : block 199 13 = true := by decide +kernel
private lemma b199_14 : block 199 14 = true := by decide +kernel
private lemma b199_15 : block 199 15 = true := by decide +kernel
private lemma b199_16 : block 199 16 = true := by decide +kernel
private lemma b199_17 : block 199 17 = true := by decide +kernel
private lemma b199_18 : block 199 18 = true := by decide +kernel
private lemma b199_19 : block 199 19 = true := by decide +kernel
private lemma b199_20 : block 199 20 = true := by decide +kernel
private lemma b199_21 : block 199 21 = true := by decide +kernel
private lemma b199_22 : block 199 22 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row199 (i : ℕ) (hi : i ≤ 22) : block 199 i = true := by
  interval_cases i
  · exact b199_0
  · exact b199_1
  · exact b199_2
  · exact b199_3
  · exact b199_4
  · exact b199_5
  · exact b199_6
  · exact b199_7
  · exact b199_8
  · exact b199_9
  · exact b199_10
  · exact b199_11
  · exact b199_12
  · exact b199_13
  · exact b199_14
  · exact b199_15
  · exact b199_16
  · exact b199_17
  · exact b199_18
  · exact b199_19
  · exact b199_20
  · exact b199_21
  · exact b199_22
private lemma b211_0 : block 211 0 = true := by decide +kernel
private lemma b211_1 : block 211 1 = true := by decide +kernel
private lemma b211_2 : block 211 2 = true := by decide +kernel
private lemma b211_3 : block 211 3 = true := by decide +kernel
private lemma b211_4 : block 211 4 = true := by decide +kernel
private lemma b211_5 : block 211 5 = true := by decide +kernel
private lemma b211_6 : block 211 6 = true := by decide +kernel
private lemma b211_7 : block 211 7 = true := by decide +kernel
private lemma b211_8 : block 211 8 = true := by decide +kernel
private lemma b211_9 : block 211 9 = true := by decide +kernel
private lemma b211_10 : block 211 10 = true := by decide +kernel
private lemma b211_11 : block 211 11 = true := by decide +kernel
private lemma b211_12 : block 211 12 = true := by decide +kernel
private lemma b211_13 : block 211 13 = true := by decide +kernel
private lemma b211_14 : block 211 14 = true := by decide +kernel
private lemma b211_15 : block 211 15 = true := by decide +kernel
private lemma b211_16 : block 211 16 = true := by decide +kernel
private lemma b211_17 : block 211 17 = true := by decide +kernel
private lemma b211_18 : block 211 18 = true := by decide +kernel
private lemma b211_19 : block 211 19 = true := by decide +kernel
private lemma b211_20 : block 211 20 = true := by decide +kernel
private lemma b211_21 : block 211 21 = true := by decide +kernel
private lemma b211_22 : block 211 22 = true := by decide +kernel
private lemma b211_23 : block 211 23 = true := by decide +kernel
private lemma b211_24 : block 211 24 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row211 (i : ℕ) (hi : i ≤ 24) : block 211 i = true := by
  interval_cases i
  · exact b211_0
  · exact b211_1
  · exact b211_2
  · exact b211_3
  · exact b211_4
  · exact b211_5
  · exact b211_6
  · exact b211_7
  · exact b211_8
  · exact b211_9
  · exact b211_10
  · exact b211_11
  · exact b211_12
  · exact b211_13
  · exact b211_14
  · exact b211_15
  · exact b211_16
  · exact b211_17
  · exact b211_18
  · exact b211_19
  · exact b211_20
  · exact b211_21
  · exact b211_22
  · exact b211_23
  · exact b211_24
private lemma b223_0 : block 223 0 = true := by decide +kernel
private lemma b223_1 : block 223 1 = true := by decide +kernel
private lemma b223_2 : block 223 2 = true := by decide +kernel
private lemma b223_3 : block 223 3 = true := by decide +kernel
private lemma b223_4 : block 223 4 = true := by decide +kernel
private lemma b223_5 : block 223 5 = true := by decide +kernel
private lemma b223_6 : block 223 6 = true := by decide +kernel
private lemma b223_7 : block 223 7 = true := by decide +kernel
private lemma b223_8 : block 223 8 = true := by decide +kernel
private lemma b223_9 : block 223 9 = true := by decide +kernel
private lemma b223_10 : block 223 10 = true := by decide +kernel
private lemma b223_11 : block 223 11 = true := by decide +kernel
private lemma b223_12 : block 223 12 = true := by decide +kernel
private lemma b223_13 : block 223 13 = true := by decide +kernel
private lemma b223_14 : block 223 14 = true := by decide +kernel
private lemma b223_15 : block 223 15 = true := by decide +kernel
private lemma b223_16 : block 223 16 = true := by decide +kernel
private lemma b223_17 : block 223 17 = true := by decide +kernel
private lemma b223_18 : block 223 18 = true := by decide +kernel
private lemma b223_19 : block 223 19 = true := by decide +kernel
private lemma b223_20 : block 223 20 = true := by decide +kernel
private lemma b223_21 : block 223 21 = true := by decide +kernel
private lemma b223_22 : block 223 22 = true := by decide +kernel
private lemma b223_23 : block 223 23 = true := by decide +kernel
private lemma b223_24 : block 223 24 = true := by decide +kernel
private lemma b223_25 : block 223 25 = true := by decide +kernel
private lemma b223_26 : block 223 26 = true := by decide +kernel
private lemma b223_27 : block 223 27 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row223 (i : ℕ) (hi : i ≤ 27) : block 223 i = true := by
  interval_cases i
  · exact b223_0
  · exact b223_1
  · exact b223_2
  · exact b223_3
  · exact b223_4
  · exact b223_5
  · exact b223_6
  · exact b223_7
  · exact b223_8
  · exact b223_9
  · exact b223_10
  · exact b223_11
  · exact b223_12
  · exact b223_13
  · exact b223_14
  · exact b223_15
  · exact b223_16
  · exact b223_17
  · exact b223_18
  · exact b223_19
  · exact b223_20
  · exact b223_21
  · exact b223_22
  · exact b223_23
  · exact b223_24
  · exact b223_25
  · exact b223_26
  · exact b223_27
private lemma b227_0 : block 227 0 = true := by decide +kernel
private lemma b227_1 : block 227 1 = true := by decide +kernel
private lemma b227_2 : block 227 2 = true := by decide +kernel
private lemma b227_3 : block 227 3 = true := by decide +kernel
private lemma b227_4 : block 227 4 = true := by decide +kernel
private lemma b227_5 : block 227 5 = true := by decide +kernel
private lemma b227_6 : block 227 6 = true := by decide +kernel
private lemma b227_7 : block 227 7 = true := by decide +kernel
private lemma b227_8 : block 227 8 = true := by decide +kernel
private lemma b227_9 : block 227 9 = true := by decide +kernel
private lemma b227_10 : block 227 10 = true := by decide +kernel
private lemma b227_11 : block 227 11 = true := by decide +kernel
private lemma b227_12 : block 227 12 = true := by decide +kernel
private lemma b227_13 : block 227 13 = true := by decide +kernel
private lemma b227_14 : block 227 14 = true := by decide +kernel
private lemma b227_15 : block 227 15 = true := by decide +kernel
private lemma b227_16 : block 227 16 = true := by decide +kernel
private lemma b227_17 : block 227 17 = true := by decide +kernel
private lemma b227_18 : block 227 18 = true := by decide +kernel
private lemma b227_19 : block 227 19 = true := by decide +kernel
private lemma b227_20 : block 227 20 = true := by decide +kernel
private lemma b227_21 : block 227 21 = true := by decide +kernel
private lemma b227_22 : block 227 22 = true := by decide +kernel
private lemma b227_23 : block 227 23 = true := by decide +kernel
private lemma b227_24 : block 227 24 = true := by decide +kernel
private lemma b227_25 : block 227 25 = true := by decide +kernel
private lemma b227_26 : block 227 26 = true := by decide +kernel
private lemma b227_27 : block 227 27 = true := by decide +kernel
private lemma b227_28 : block 227 28 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row227 (i : ℕ) (hi : i ≤ 28) : block 227 i = true := by
  interval_cases i
  · exact b227_0
  · exact b227_1
  · exact b227_2
  · exact b227_3
  · exact b227_4
  · exact b227_5
  · exact b227_6
  · exact b227_7
  · exact b227_8
  · exact b227_9
  · exact b227_10
  · exact b227_11
  · exact b227_12
  · exact b227_13
  · exact b227_14
  · exact b227_15
  · exact b227_16
  · exact b227_17
  · exact b227_18
  · exact b227_19
  · exact b227_20
  · exact b227_21
  · exact b227_22
  · exact b227_23
  · exact b227_24
  · exact b227_25
  · exact b227_26
  · exact b227_27
  · exact b227_28
private lemma b229_0 : block 229 0 = true := by decide +kernel
private lemma b229_1 : block 229 1 = true := by decide +kernel
private lemma b229_2 : block 229 2 = true := by decide +kernel
private lemma b229_3 : block 229 3 = true := by decide +kernel
private lemma b229_4 : block 229 4 = true := by decide +kernel
private lemma b229_5 : block 229 5 = true := by decide +kernel
private lemma b229_6 : block 229 6 = true := by decide +kernel
private lemma b229_7 : block 229 7 = true := by decide +kernel
private lemma b229_8 : block 229 8 = true := by decide +kernel
private lemma b229_9 : block 229 9 = true := by decide +kernel
private lemma b229_10 : block 229 10 = true := by decide +kernel
private lemma b229_11 : block 229 11 = true := by decide +kernel
private lemma b229_12 : block 229 12 = true := by decide +kernel
private lemma b229_13 : block 229 13 = true := by decide +kernel
private lemma b229_14 : block 229 14 = true := by decide +kernel
private lemma b229_15 : block 229 15 = true := by decide +kernel
private lemma b229_16 : block 229 16 = true := by decide +kernel
private lemma b229_17 : block 229 17 = true := by decide +kernel
private lemma b229_18 : block 229 18 = true := by decide +kernel
private lemma b229_19 : block 229 19 = true := by decide +kernel
private lemma b229_20 : block 229 20 = true := by decide +kernel
private lemma b229_21 : block 229 21 = true := by decide +kernel
private lemma b229_22 : block 229 22 = true := by decide +kernel
private lemma b229_23 : block 229 23 = true := by decide +kernel
private lemma b229_24 : block 229 24 = true := by decide +kernel
private lemma b229_25 : block 229 25 = true := by decide +kernel
private lemma b229_26 : block 229 26 = true := by decide +kernel
private lemma b229_27 : block 229 27 = true := by decide +kernel
private lemma b229_28 : block 229 28 = true := by decide +kernel
private lemma b229_29 : block 229 29 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row229 (i : ℕ) (hi : i ≤ 29) : block 229 i = true := by
  interval_cases i
  · exact b229_0
  · exact b229_1
  · exact b229_2
  · exact b229_3
  · exact b229_4
  · exact b229_5
  · exact b229_6
  · exact b229_7
  · exact b229_8
  · exact b229_9
  · exact b229_10
  · exact b229_11
  · exact b229_12
  · exact b229_13
  · exact b229_14
  · exact b229_15
  · exact b229_16
  · exact b229_17
  · exact b229_18
  · exact b229_19
  · exact b229_20
  · exact b229_21
  · exact b229_22
  · exact b229_23
  · exact b229_24
  · exact b229_25
  · exact b229_26
  · exact b229_27
  · exact b229_28
  · exact b229_29
private lemma b233_0 : block 233 0 = true := by decide +kernel
private lemma b233_1 : block 233 1 = true := by decide +kernel
private lemma b233_2 : block 233 2 = true := by decide +kernel
private lemma b233_3 : block 233 3 = true := by decide +kernel
private lemma b233_4 : block 233 4 = true := by decide +kernel
private lemma b233_5 : block 233 5 = true := by decide +kernel
private lemma b233_6 : block 233 6 = true := by decide +kernel
private lemma b233_7 : block 233 7 = true := by decide +kernel
private lemma b233_8 : block 233 8 = true := by decide +kernel
private lemma b233_9 : block 233 9 = true := by decide +kernel
private lemma b233_10 : block 233 10 = true := by decide +kernel
private lemma b233_11 : block 233 11 = true := by decide +kernel
private lemma b233_12 : block 233 12 = true := by decide +kernel
private lemma b233_13 : block 233 13 = true := by decide +kernel
private lemma b233_14 : block 233 14 = true := by decide +kernel
private lemma b233_15 : block 233 15 = true := by decide +kernel
private lemma b233_16 : block 233 16 = true := by decide +kernel
private lemma b233_17 : block 233 17 = true := by decide +kernel
private lemma b233_18 : block 233 18 = true := by decide +kernel
private lemma b233_19 : block 233 19 = true := by decide +kernel
private lemma b233_20 : block 233 20 = true := by decide +kernel
private lemma b233_21 : block 233 21 = true := by decide +kernel
private lemma b233_22 : block 233 22 = true := by decide +kernel
private lemma b233_23 : block 233 23 = true := by decide +kernel
private lemma b233_24 : block 233 24 = true := by decide +kernel
private lemma b233_25 : block 233 25 = true := by decide +kernel
private lemma b233_26 : block 233 26 = true := by decide +kernel
private lemma b233_27 : block 233 27 = true := by decide +kernel
private lemma b233_28 : block 233 28 = true := by decide +kernel
private lemma b233_29 : block 233 29 = true := by decide +kernel
private lemma b233_30 : block 233 30 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row233 (i : ℕ) (hi : i ≤ 30) : block 233 i = true := by
  interval_cases i
  · exact b233_0
  · exact b233_1
  · exact b233_2
  · exact b233_3
  · exact b233_4
  · exact b233_5
  · exact b233_6
  · exact b233_7
  · exact b233_8
  · exact b233_9
  · exact b233_10
  · exact b233_11
  · exact b233_12
  · exact b233_13
  · exact b233_14
  · exact b233_15
  · exact b233_16
  · exact b233_17
  · exact b233_18
  · exact b233_19
  · exact b233_20
  · exact b233_21
  · exact b233_22
  · exact b233_23
  · exact b233_24
  · exact b233_25
  · exact b233_26
  · exact b233_27
  · exact b233_28
  · exact b233_29
  · exact b233_30
private lemma b239_0 : block 239 0 = true := by decide +kernel
private lemma b239_1 : block 239 1 = true := by decide +kernel
private lemma b239_2 : block 239 2 = true := by decide +kernel
private lemma b239_3 : block 239 3 = true := by decide +kernel
private lemma b239_4 : block 239 4 = true := by decide +kernel
private lemma b239_5 : block 239 5 = true := by decide +kernel
private lemma b239_6 : block 239 6 = true := by decide +kernel
private lemma b239_7 : block 239 7 = true := by decide +kernel
private lemma b239_8 : block 239 8 = true := by decide +kernel
private lemma b239_9 : block 239 9 = true := by decide +kernel
private lemma b239_10 : block 239 10 = true := by decide +kernel
private lemma b239_11 : block 239 11 = true := by decide +kernel
private lemma b239_12 : block 239 12 = true := by decide +kernel
private lemma b239_13 : block 239 13 = true := by decide +kernel
private lemma b239_14 : block 239 14 = true := by decide +kernel
private lemma b239_15 : block 239 15 = true := by decide +kernel
private lemma b239_16 : block 239 16 = true := by decide +kernel
private lemma b239_17 : block 239 17 = true := by decide +kernel
private lemma b239_18 : block 239 18 = true := by decide +kernel
private lemma b239_19 : block 239 19 = true := by decide +kernel
private lemma b239_20 : block 239 20 = true := by decide +kernel
private lemma b239_21 : block 239 21 = true := by decide +kernel
private lemma b239_22 : block 239 22 = true := by decide +kernel
private lemma b239_23 : block 239 23 = true := by decide +kernel
private lemma b239_24 : block 239 24 = true := by decide +kernel
private lemma b239_25 : block 239 25 = true := by decide +kernel
private lemma b239_26 : block 239 26 = true := by decide +kernel
private lemma b239_27 : block 239 27 = true := by decide +kernel
private lemma b239_28 : block 239 28 = true := by decide +kernel
private lemma b239_29 : block 239 29 = true := by decide +kernel
private lemma b239_30 : block 239 30 = true := by decide +kernel
private lemma b239_31 : block 239 31 = true := by decide +kernel
private lemma b239_32 : block 239 32 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row239 (i : ℕ) (hi : i ≤ 32) : block 239 i = true := by
  interval_cases i
  · exact b239_0
  · exact b239_1
  · exact b239_2
  · exact b239_3
  · exact b239_4
  · exact b239_5
  · exact b239_6
  · exact b239_7
  · exact b239_8
  · exact b239_9
  · exact b239_10
  · exact b239_11
  · exact b239_12
  · exact b239_13
  · exact b239_14
  · exact b239_15
  · exact b239_16
  · exact b239_17
  · exact b239_18
  · exact b239_19
  · exact b239_20
  · exact b239_21
  · exact b239_22
  · exact b239_23
  · exact b239_24
  · exact b239_25
  · exact b239_26
  · exact b239_27
  · exact b239_28
  · exact b239_29
  · exact b239_30
  · exact b239_31
  · exact b239_32
private lemma b241_0 : block 241 0 = true := by decide +kernel
private lemma b241_1 : block 241 1 = true := by decide +kernel
private lemma b241_2 : block 241 2 = true := by decide +kernel
private lemma b241_3 : block 241 3 = true := by decide +kernel
private lemma b241_4 : block 241 4 = true := by decide +kernel
private lemma b241_5 : block 241 5 = true := by decide +kernel
private lemma b241_6 : block 241 6 = true := by decide +kernel
private lemma b241_7 : block 241 7 = true := by decide +kernel
private lemma b241_8 : block 241 8 = true := by decide +kernel
private lemma b241_9 : block 241 9 = true := by decide +kernel
private lemma b241_10 : block 241 10 = true := by decide +kernel
private lemma b241_11 : block 241 11 = true := by decide +kernel
private lemma b241_12 : block 241 12 = true := by decide +kernel
private lemma b241_13 : block 241 13 = true := by decide +kernel
private lemma b241_14 : block 241 14 = true := by decide +kernel
private lemma b241_15 : block 241 15 = true := by decide +kernel
private lemma b241_16 : block 241 16 = true := by decide +kernel
private lemma b241_17 : block 241 17 = true := by decide +kernel
private lemma b241_18 : block 241 18 = true := by decide +kernel
private lemma b241_19 : block 241 19 = true := by decide +kernel
private lemma b241_20 : block 241 20 = true := by decide +kernel
private lemma b241_21 : block 241 21 = true := by decide +kernel
private lemma b241_22 : block 241 22 = true := by decide +kernel
private lemma b241_23 : block 241 23 = true := by decide +kernel
private lemma b241_24 : block 241 24 = true := by decide +kernel
private lemma b241_25 : block 241 25 = true := by decide +kernel
private lemma b241_26 : block 241 26 = true := by decide +kernel
private lemma b241_27 : block 241 27 = true := by decide +kernel
private lemma b241_28 : block 241 28 = true := by decide +kernel
private lemma b241_29 : block 241 29 = true := by decide +kernel
private lemma b241_30 : block 241 30 = true := by decide +kernel
private lemma b241_31 : block 241 31 = true := by decide +kernel
private lemma b241_32 : block 241 32 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row241 (i : ℕ) (hi : i ≤ 32) : block 241 i = true := by
  interval_cases i
  · exact b241_0
  · exact b241_1
  · exact b241_2
  · exact b241_3
  · exact b241_4
  · exact b241_5
  · exact b241_6
  · exact b241_7
  · exact b241_8
  · exact b241_9
  · exact b241_10
  · exact b241_11
  · exact b241_12
  · exact b241_13
  · exact b241_14
  · exact b241_15
  · exact b241_16
  · exact b241_17
  · exact b241_18
  · exact b241_19
  · exact b241_20
  · exact b241_21
  · exact b241_22
  · exact b241_23
  · exact b241_24
  · exact b241_25
  · exact b241_26
  · exact b241_27
  · exact b241_28
  · exact b241_29
  · exact b241_30
  · exact b241_31
  · exact b241_32
private lemma b251_0 : block 251 0 = true := by decide +kernel
private lemma b251_1 : block 251 1 = true := by decide +kernel
private lemma b251_2 : block 251 2 = true := by decide +kernel
private lemma b251_3 : block 251 3 = true := by decide +kernel
private lemma b251_4 : block 251 4 = true := by decide +kernel
private lemma b251_5 : block 251 5 = true := by decide +kernel
private lemma b251_6 : block 251 6 = true := by decide +kernel
private lemma b251_7 : block 251 7 = true := by decide +kernel
private lemma b251_8 : block 251 8 = true := by decide +kernel
private lemma b251_9 : block 251 9 = true := by decide +kernel
private lemma b251_10 : block 251 10 = true := by decide +kernel
private lemma b251_11 : block 251 11 = true := by decide +kernel
private lemma b251_12 : block 251 12 = true := by decide +kernel
private lemma b251_13 : block 251 13 = true := by decide +kernel
private lemma b251_14 : block 251 14 = true := by decide +kernel
private lemma b251_15 : block 251 15 = true := by decide +kernel
private lemma b251_16 : block 251 16 = true := by decide +kernel
private lemma b251_17 : block 251 17 = true := by decide +kernel
private lemma b251_18 : block 251 18 = true := by decide +kernel
private lemma b251_19 : block 251 19 = true := by decide +kernel
private lemma b251_20 : block 251 20 = true := by decide +kernel
private lemma b251_21 : block 251 21 = true := by decide +kernel
private lemma b251_22 : block 251 22 = true := by decide +kernel
private lemma b251_23 : block 251 23 = true := by decide +kernel
private lemma b251_24 : block 251 24 = true := by decide +kernel
private lemma b251_25 : block 251 25 = true := by decide +kernel
private lemma b251_26 : block 251 26 = true := by decide +kernel
private lemma b251_27 : block 251 27 = true := by decide +kernel
private lemma b251_28 : block 251 28 = true := by decide +kernel
private lemma b251_29 : block 251 29 = true := by decide +kernel
private lemma b251_30 : block 251 30 = true := by decide +kernel
private lemma b251_31 : block 251 31 = true := by decide +kernel
private lemma b251_32 : block 251 32 = true := by decide +kernel
private lemma b251_33 : block 251 33 = true := by decide +kernel
private lemma b251_34 : block 251 34 = true := by decide +kernel
private lemma b251_35 : block 251 35 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row251 (i : ℕ) (hi : i ≤ 35) : block 251 i = true := by
  interval_cases i
  · exact b251_0
  · exact b251_1
  · exact b251_2
  · exact b251_3
  · exact b251_4
  · exact b251_5
  · exact b251_6
  · exact b251_7
  · exact b251_8
  · exact b251_9
  · exact b251_10
  · exact b251_11
  · exact b251_12
  · exact b251_13
  · exact b251_14
  · exact b251_15
  · exact b251_16
  · exact b251_17
  · exact b251_18
  · exact b251_19
  · exact b251_20
  · exact b251_21
  · exact b251_22
  · exact b251_23
  · exact b251_24
  · exact b251_25
  · exact b251_26
  · exact b251_27
  · exact b251_28
  · exact b251_29
  · exact b251_30
  · exact b251_31
  · exact b251_32
  · exact b251_33
  · exact b251_34
  · exact b251_35
private lemma b257_0 : block 257 0 = true := by decide +kernel
private lemma b257_1 : block 257 1 = true := by decide +kernel
private lemma b257_2 : block 257 2 = true := by decide +kernel
private lemma b257_3 : block 257 3 = true := by decide +kernel
private lemma b257_4 : block 257 4 = true := by decide +kernel
private lemma b257_5 : block 257 5 = true := by decide +kernel
private lemma b257_6 : block 257 6 = true := by decide +kernel
private lemma b257_7 : block 257 7 = true := by decide +kernel
private lemma b257_8 : block 257 8 = true := by decide +kernel
private lemma b257_9 : block 257 9 = true := by decide +kernel
private lemma b257_10 : block 257 10 = true := by decide +kernel
private lemma b257_11 : block 257 11 = true := by decide +kernel
private lemma b257_12 : block 257 12 = true := by decide +kernel
private lemma b257_13 : block 257 13 = true := by decide +kernel
private lemma b257_14 : block 257 14 = true := by decide +kernel
private lemma b257_15 : block 257 15 = true := by decide +kernel
private lemma b257_16 : block 257 16 = true := by decide +kernel
private lemma b257_17 : block 257 17 = true := by decide +kernel
private lemma b257_18 : block 257 18 = true := by decide +kernel
private lemma b257_19 : block 257 19 = true := by decide +kernel
private lemma b257_20 : block 257 20 = true := by decide +kernel
private lemma b257_21 : block 257 21 = true := by decide +kernel
private lemma b257_22 : block 257 22 = true := by decide +kernel
private lemma b257_23 : block 257 23 = true := by decide +kernel
private lemma b257_24 : block 257 24 = true := by decide +kernel
private lemma b257_25 : block 257 25 = true := by decide +kernel
private lemma b257_26 : block 257 26 = true := by decide +kernel
private lemma b257_27 : block 257 27 = true := by decide +kernel
private lemma b257_28 : block 257 28 = true := by decide +kernel
private lemma b257_29 : block 257 29 = true := by decide +kernel
private lemma b257_30 : block 257 30 = true := by decide +kernel
private lemma b257_31 : block 257 31 = true := by decide +kernel
private lemma b257_32 : block 257 32 = true := by decide +kernel
private lemma b257_33 : block 257 33 = true := by decide +kernel
private lemma b257_34 : block 257 34 = true := by decide +kernel
private lemma b257_35 : block 257 35 = true := by decide +kernel
private lemma b257_36 : block 257 36 = true := by decide +kernel
private lemma b257_37 : block 257 37 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row257 (i : ℕ) (hi : i ≤ 37) : block 257 i = true := by
  interval_cases i
  · exact b257_0
  · exact b257_1
  · exact b257_2
  · exact b257_3
  · exact b257_4
  · exact b257_5
  · exact b257_6
  · exact b257_7
  · exact b257_8
  · exact b257_9
  · exact b257_10
  · exact b257_11
  · exact b257_12
  · exact b257_13
  · exact b257_14
  · exact b257_15
  · exact b257_16
  · exact b257_17
  · exact b257_18
  · exact b257_19
  · exact b257_20
  · exact b257_21
  · exact b257_22
  · exact b257_23
  · exact b257_24
  · exact b257_25
  · exact b257_26
  · exact b257_27
  · exact b257_28
  · exact b257_29
  · exact b257_30
  · exact b257_31
  · exact b257_32
  · exact b257_33
  · exact b257_34
  · exact b257_35
  · exact b257_36
  · exact b257_37
private lemma b263_0 : block 263 0 = true := by decide +kernel
private lemma b263_1 : block 263 1 = true := by decide +kernel
private lemma b263_2 : block 263 2 = true := by decide +kernel
private lemma b263_3 : block 263 3 = true := by decide +kernel
private lemma b263_4 : block 263 4 = true := by decide +kernel
private lemma b263_5 : block 263 5 = true := by decide +kernel
private lemma b263_6 : block 263 6 = true := by decide +kernel
private lemma b263_7 : block 263 7 = true := by decide +kernel
private lemma b263_8 : block 263 8 = true := by decide +kernel
private lemma b263_9 : block 263 9 = true := by decide +kernel
private lemma b263_10 : block 263 10 = true := by decide +kernel
private lemma b263_11 : block 263 11 = true := by decide +kernel
private lemma b263_12 : block 263 12 = true := by decide +kernel
private lemma b263_13 : block 263 13 = true := by decide +kernel
private lemma b263_14 : block 263 14 = true := by decide +kernel
private lemma b263_15 : block 263 15 = true := by decide +kernel
private lemma b263_16 : block 263 16 = true := by decide +kernel
private lemma b263_17 : block 263 17 = true := by decide +kernel
private lemma b263_18 : block 263 18 = true := by decide +kernel
private lemma b263_19 : block 263 19 = true := by decide +kernel
private lemma b263_20 : block 263 20 = true := by decide +kernel
private lemma b263_21 : block 263 21 = true := by decide +kernel
private lemma b263_22 : block 263 22 = true := by decide +kernel
private lemma b263_23 : block 263 23 = true := by decide +kernel
private lemma b263_24 : block 263 24 = true := by decide +kernel
private lemma b263_25 : block 263 25 = true := by decide +kernel
private lemma b263_26 : block 263 26 = true := by decide +kernel
private lemma b263_27 : block 263 27 = true := by decide +kernel
private lemma b263_28 : block 263 28 = true := by decide +kernel
private lemma b263_29 : block 263 29 = true := by decide +kernel
private lemma b263_30 : block 263 30 = true := by decide +kernel
private lemma b263_31 : block 263 31 = true := by decide +kernel
private lemma b263_32 : block 263 32 = true := by decide +kernel
private lemma b263_33 : block 263 33 = true := by decide +kernel
private lemma b263_34 : block 263 34 = true := by decide +kernel
private lemma b263_35 : block 263 35 = true := by decide +kernel
private lemma b263_36 : block 263 36 = true := by decide +kernel
private lemma b263_37 : block 263 37 = true := by decide +kernel
private lemma b263_38 : block 263 38 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row263 (i : ℕ) (hi : i ≤ 38) : block 263 i = true := by
  interval_cases i
  · exact b263_0
  · exact b263_1
  · exact b263_2
  · exact b263_3
  · exact b263_4
  · exact b263_5
  · exact b263_6
  · exact b263_7
  · exact b263_8
  · exact b263_9
  · exact b263_10
  · exact b263_11
  · exact b263_12
  · exact b263_13
  · exact b263_14
  · exact b263_15
  · exact b263_16
  · exact b263_17
  · exact b263_18
  · exact b263_19
  · exact b263_20
  · exact b263_21
  · exact b263_22
  · exact b263_23
  · exact b263_24
  · exact b263_25
  · exact b263_26
  · exact b263_27
  · exact b263_28
  · exact b263_29
  · exact b263_30
  · exact b263_31
  · exact b263_32
  · exact b263_33
  · exact b263_34
  · exact b263_35
  · exact b263_36
  · exact b263_37
  · exact b263_38
private lemma b269_0 : block 269 0 = true := by decide +kernel
private lemma b269_1 : block 269 1 = true := by decide +kernel
private lemma b269_2 : block 269 2 = true := by decide +kernel
private lemma b269_3 : block 269 3 = true := by decide +kernel
private lemma b269_4 : block 269 4 = true := by decide +kernel
private lemma b269_5 : block 269 5 = true := by decide +kernel
private lemma b269_6 : block 269 6 = true := by decide +kernel
private lemma b269_7 : block 269 7 = true := by decide +kernel
private lemma b269_8 : block 269 8 = true := by decide +kernel
private lemma b269_9 : block 269 9 = true := by decide +kernel
private lemma b269_10 : block 269 10 = true := by decide +kernel
private lemma b269_11 : block 269 11 = true := by decide +kernel
private lemma b269_12 : block 269 12 = true := by decide +kernel
private lemma b269_13 : block 269 13 = true := by decide +kernel
private lemma b269_14 : block 269 14 = true := by decide +kernel
private lemma b269_15 : block 269 15 = true := by decide +kernel
private lemma b269_16 : block 269 16 = true := by decide +kernel
private lemma b269_17 : block 269 17 = true := by decide +kernel
private lemma b269_18 : block 269 18 = true := by decide +kernel
private lemma b269_19 : block 269 19 = true := by decide +kernel
private lemma b269_20 : block 269 20 = true := by decide +kernel
private lemma b269_21 : block 269 21 = true := by decide +kernel
private lemma b269_22 : block 269 22 = true := by decide +kernel
private lemma b269_23 : block 269 23 = true := by decide +kernel
private lemma b269_24 : block 269 24 = true := by decide +kernel
private lemma b269_25 : block 269 25 = true := by decide +kernel
private lemma b269_26 : block 269 26 = true := by decide +kernel
private lemma b269_27 : block 269 27 = true := by decide +kernel
private lemma b269_28 : block 269 28 = true := by decide +kernel
private lemma b269_29 : block 269 29 = true := by decide +kernel
private lemma b269_30 : block 269 30 = true := by decide +kernel
private lemma b269_31 : block 269 31 = true := by decide +kernel
private lemma b269_32 : block 269 32 = true := by decide +kernel
private lemma b269_33 : block 269 33 = true := by decide +kernel
private lemma b269_34 : block 269 34 = true := by decide +kernel
private lemma b269_35 : block 269 35 = true := by decide +kernel
private lemma b269_36 : block 269 36 = true := by decide +kernel
private lemma b269_37 : block 269 37 = true := by decide +kernel
private lemma b269_38 : block 269 38 = true := by decide +kernel
private lemma b269_39 : block 269 39 = true := by decide +kernel
private lemma b269_40 : block 269 40 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row269 (i : ℕ) (hi : i ≤ 40) : block 269 i = true := by
  interval_cases i
  · exact b269_0
  · exact b269_1
  · exact b269_2
  · exact b269_3
  · exact b269_4
  · exact b269_5
  · exact b269_6
  · exact b269_7
  · exact b269_8
  · exact b269_9
  · exact b269_10
  · exact b269_11
  · exact b269_12
  · exact b269_13
  · exact b269_14
  · exact b269_15
  · exact b269_16
  · exact b269_17
  · exact b269_18
  · exact b269_19
  · exact b269_20
  · exact b269_21
  · exact b269_22
  · exact b269_23
  · exact b269_24
  · exact b269_25
  · exact b269_26
  · exact b269_27
  · exact b269_28
  · exact b269_29
  · exact b269_30
  · exact b269_31
  · exact b269_32
  · exact b269_33
  · exact b269_34
  · exact b269_35
  · exact b269_36
  · exact b269_37
  · exact b269_38
  · exact b269_39
  · exact b269_40
private lemma b271_0 : block 271 0 = true := by decide +kernel
private lemma b271_1 : block 271 1 = true := by decide +kernel
private lemma b271_2 : block 271 2 = true := by decide +kernel
private lemma b271_3 : block 271 3 = true := by decide +kernel
private lemma b271_4 : block 271 4 = true := by decide +kernel
private lemma b271_5 : block 271 5 = true := by decide +kernel
private lemma b271_6 : block 271 6 = true := by decide +kernel
private lemma b271_7 : block 271 7 = true := by decide +kernel
private lemma b271_8 : block 271 8 = true := by decide +kernel
private lemma b271_9 : block 271 9 = true := by decide +kernel
private lemma b271_10 : block 271 10 = true := by decide +kernel
private lemma b271_11 : block 271 11 = true := by decide +kernel
private lemma b271_12 : block 271 12 = true := by decide +kernel
private lemma b271_13 : block 271 13 = true := by decide +kernel
private lemma b271_14 : block 271 14 = true := by decide +kernel
private lemma b271_15 : block 271 15 = true := by decide +kernel
private lemma b271_16 : block 271 16 = true := by decide +kernel
private lemma b271_17 : block 271 17 = true := by decide +kernel
private lemma b271_18 : block 271 18 = true := by decide +kernel
private lemma b271_19 : block 271 19 = true := by decide +kernel
private lemma b271_20 : block 271 20 = true := by decide +kernel
private lemma b271_21 : block 271 21 = true := by decide +kernel
private lemma b271_22 : block 271 22 = true := by decide +kernel
private lemma b271_23 : block 271 23 = true := by decide +kernel
private lemma b271_24 : block 271 24 = true := by decide +kernel
private lemma b271_25 : block 271 25 = true := by decide +kernel
private lemma b271_26 : block 271 26 = true := by decide +kernel
private lemma b271_27 : block 271 27 = true := by decide +kernel
private lemma b271_28 : block 271 28 = true := by decide +kernel
private lemma b271_29 : block 271 29 = true := by decide +kernel
private lemma b271_30 : block 271 30 = true := by decide +kernel
private lemma b271_31 : block 271 31 = true := by decide +kernel
private lemma b271_32 : block 271 32 = true := by decide +kernel
private lemma b271_33 : block 271 33 = true := by decide +kernel
private lemma b271_34 : block 271 34 = true := by decide +kernel
private lemma b271_35 : block 271 35 = true := by decide +kernel
private lemma b271_36 : block 271 36 = true := by decide +kernel
private lemma b271_37 : block 271 37 = true := by decide +kernel
private lemma b271_38 : block 271 38 = true := by decide +kernel
private lemma b271_39 : block 271 39 = true := by decide +kernel
private lemma b271_40 : block 271 40 = true := by decide +kernel
private lemma b271_41 : block 271 41 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row271 (i : ℕ) (hi : i ≤ 41) : block 271 i = true := by
  interval_cases i
  · exact b271_0
  · exact b271_1
  · exact b271_2
  · exact b271_3
  · exact b271_4
  · exact b271_5
  · exact b271_6
  · exact b271_7
  · exact b271_8
  · exact b271_9
  · exact b271_10
  · exact b271_11
  · exact b271_12
  · exact b271_13
  · exact b271_14
  · exact b271_15
  · exact b271_16
  · exact b271_17
  · exact b271_18
  · exact b271_19
  · exact b271_20
  · exact b271_21
  · exact b271_22
  · exact b271_23
  · exact b271_24
  · exact b271_25
  · exact b271_26
  · exact b271_27
  · exact b271_28
  · exact b271_29
  · exact b271_30
  · exact b271_31
  · exact b271_32
  · exact b271_33
  · exact b271_34
  · exact b271_35
  · exact b271_36
  · exact b271_37
  · exact b271_38
  · exact b271_39
  · exact b271_40
  · exact b271_41
private lemma b277_0 : block 277 0 = true := by decide +kernel
private lemma b277_1 : block 277 1 = true := by decide +kernel
private lemma b277_2 : block 277 2 = true := by decide +kernel
private lemma b277_3 : block 277 3 = true := by decide +kernel
private lemma b277_4 : block 277 4 = true := by decide +kernel
private lemma b277_5 : block 277 5 = true := by decide +kernel
private lemma b277_6 : block 277 6 = true := by decide +kernel
private lemma b277_7 : block 277 7 = true := by decide +kernel
private lemma b277_8 : block 277 8 = true := by decide +kernel
private lemma b277_9 : block 277 9 = true := by decide +kernel
private lemma b277_10 : block 277 10 = true := by decide +kernel
private lemma b277_11 : block 277 11 = true := by decide +kernel
private lemma b277_12 : block 277 12 = true := by decide +kernel
private lemma b277_13 : block 277 13 = true := by decide +kernel
private lemma b277_14 : block 277 14 = true := by decide +kernel
private lemma b277_15 : block 277 15 = true := by decide +kernel
private lemma b277_16 : block 277 16 = true := by decide +kernel
private lemma b277_17 : block 277 17 = true := by decide +kernel
private lemma b277_18 : block 277 18 = true := by decide +kernel
private lemma b277_19 : block 277 19 = true := by decide +kernel
private lemma b277_20 : block 277 20 = true := by decide +kernel
private lemma b277_21 : block 277 21 = true := by decide +kernel
private lemma b277_22 : block 277 22 = true := by decide +kernel
private lemma b277_23 : block 277 23 = true := by decide +kernel
private lemma b277_24 : block 277 24 = true := by decide +kernel
private lemma b277_25 : block 277 25 = true := by decide +kernel
private lemma b277_26 : block 277 26 = true := by decide +kernel
private lemma b277_27 : block 277 27 = true := by decide +kernel
private lemma b277_28 : block 277 28 = true := by decide +kernel
private lemma b277_29 : block 277 29 = true := by decide +kernel
private lemma b277_30 : block 277 30 = true := by decide +kernel
private lemma b277_31 : block 277 31 = true := by decide +kernel
private lemma b277_32 : block 277 32 = true := by decide +kernel
private lemma b277_33 : block 277 33 = true := by decide +kernel
private lemma b277_34 : block 277 34 = true := by decide +kernel
private lemma b277_35 : block 277 35 = true := by decide +kernel
private lemma b277_36 : block 277 36 = true := by decide +kernel
private lemma b277_37 : block 277 37 = true := by decide +kernel
private lemma b277_38 : block 277 38 = true := by decide +kernel
private lemma b277_39 : block 277 39 = true := by decide +kernel
private lemma b277_40 : block 277 40 = true := by decide +kernel
private lemma b277_41 : block 277 41 = true := by decide +kernel
private lemma b277_42 : block 277 42 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row277 (i : ℕ) (hi : i ≤ 42) : block 277 i = true := by
  interval_cases i
  · exact b277_0
  · exact b277_1
  · exact b277_2
  · exact b277_3
  · exact b277_4
  · exact b277_5
  · exact b277_6
  · exact b277_7
  · exact b277_8
  · exact b277_9
  · exact b277_10
  · exact b277_11
  · exact b277_12
  · exact b277_13
  · exact b277_14
  · exact b277_15
  · exact b277_16
  · exact b277_17
  · exact b277_18
  · exact b277_19
  · exact b277_20
  · exact b277_21
  · exact b277_22
  · exact b277_23
  · exact b277_24
  · exact b277_25
  · exact b277_26
  · exact b277_27
  · exact b277_28
  · exact b277_29
  · exact b277_30
  · exact b277_31
  · exact b277_32
  · exact b277_33
  · exact b277_34
  · exact b277_35
  · exact b277_36
  · exact b277_37
  · exact b277_38
  · exact b277_39
  · exact b277_40
  · exact b277_41
  · exact b277_42
private lemma b281_0 : block 281 0 = true := by decide +kernel
private lemma b281_1 : block 281 1 = true := by decide +kernel
private lemma b281_2 : block 281 2 = true := by decide +kernel
private lemma b281_3 : block 281 3 = true := by decide +kernel
private lemma b281_4 : block 281 4 = true := by decide +kernel
private lemma b281_5 : block 281 5 = true := by decide +kernel
private lemma b281_6 : block 281 6 = true := by decide +kernel
private lemma b281_7 : block 281 7 = true := by decide +kernel
private lemma b281_8 : block 281 8 = true := by decide +kernel
private lemma b281_9 : block 281 9 = true := by decide +kernel
private lemma b281_10 : block 281 10 = true := by decide +kernel
private lemma b281_11 : block 281 11 = true := by decide +kernel
private lemma b281_12 : block 281 12 = true := by decide +kernel
private lemma b281_13 : block 281 13 = true := by decide +kernel
private lemma b281_14 : block 281 14 = true := by decide +kernel
private lemma b281_15 : block 281 15 = true := by decide +kernel
private lemma b281_16 : block 281 16 = true := by decide +kernel
private lemma b281_17 : block 281 17 = true := by decide +kernel
private lemma b281_18 : block 281 18 = true := by decide +kernel
private lemma b281_19 : block 281 19 = true := by decide +kernel
private lemma b281_20 : block 281 20 = true := by decide +kernel
private lemma b281_21 : block 281 21 = true := by decide +kernel
private lemma b281_22 : block 281 22 = true := by decide +kernel
private lemma b281_23 : block 281 23 = true := by decide +kernel
private lemma b281_24 : block 281 24 = true := by decide +kernel
private lemma b281_25 : block 281 25 = true := by decide +kernel
private lemma b281_26 : block 281 26 = true := by decide +kernel
private lemma b281_27 : block 281 27 = true := by decide +kernel
private lemma b281_28 : block 281 28 = true := by decide +kernel
private lemma b281_29 : block 281 29 = true := by decide +kernel
private lemma b281_30 : block 281 30 = true := by decide +kernel
private lemma b281_31 : block 281 31 = true := by decide +kernel
private lemma b281_32 : block 281 32 = true := by decide +kernel
private lemma b281_33 : block 281 33 = true := by decide +kernel
private lemma b281_34 : block 281 34 = true := by decide +kernel
private lemma b281_35 : block 281 35 = true := by decide +kernel
private lemma b281_36 : block 281 36 = true := by decide +kernel
private lemma b281_37 : block 281 37 = true := by decide +kernel
private lemma b281_38 : block 281 38 = true := by decide +kernel
private lemma b281_39 : block 281 39 = true := by decide +kernel
private lemma b281_40 : block 281 40 = true := by decide +kernel
private lemma b281_41 : block 281 41 = true := by decide +kernel
private lemma b281_42 : block 281 42 = true := by decide +kernel
private lemma b281_43 : block 281 43 = true := by decide +kernel
private lemma b281_44 : block 281 44 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row281 (i : ℕ) (hi : i ≤ 44) : block 281 i = true := by
  interval_cases i
  · exact b281_0
  · exact b281_1
  · exact b281_2
  · exact b281_3
  · exact b281_4
  · exact b281_5
  · exact b281_6
  · exact b281_7
  · exact b281_8
  · exact b281_9
  · exact b281_10
  · exact b281_11
  · exact b281_12
  · exact b281_13
  · exact b281_14
  · exact b281_15
  · exact b281_16
  · exact b281_17
  · exact b281_18
  · exact b281_19
  · exact b281_20
  · exact b281_21
  · exact b281_22
  · exact b281_23
  · exact b281_24
  · exact b281_25
  · exact b281_26
  · exact b281_27
  · exact b281_28
  · exact b281_29
  · exact b281_30
  · exact b281_31
  · exact b281_32
  · exact b281_33
  · exact b281_34
  · exact b281_35
  · exact b281_36
  · exact b281_37
  · exact b281_38
  · exact b281_39
  · exact b281_40
  · exact b281_41
  · exact b281_42
  · exact b281_43
  · exact b281_44
private lemma b283_0 : block 283 0 = true := by decide +kernel
private lemma b283_1 : block 283 1 = true := by decide +kernel
private lemma b283_2 : block 283 2 = true := by decide +kernel
private lemma b283_3 : block 283 3 = true := by decide +kernel
private lemma b283_4 : block 283 4 = true := by decide +kernel
private lemma b283_5 : block 283 5 = true := by decide +kernel
private lemma b283_6 : block 283 6 = true := by decide +kernel
private lemma b283_7 : block 283 7 = true := by decide +kernel
private lemma b283_8 : block 283 8 = true := by decide +kernel
private lemma b283_9 : block 283 9 = true := by decide +kernel
private lemma b283_10 : block 283 10 = true := by decide +kernel
private lemma b283_11 : block 283 11 = true := by decide +kernel
private lemma b283_12 : block 283 12 = true := by decide +kernel
private lemma b283_13 : block 283 13 = true := by decide +kernel
private lemma b283_14 : block 283 14 = true := by decide +kernel
private lemma b283_15 : block 283 15 = true := by decide +kernel
private lemma b283_16 : block 283 16 = true := by decide +kernel
private lemma b283_17 : block 283 17 = true := by decide +kernel
private lemma b283_18 : block 283 18 = true := by decide +kernel
private lemma b283_19 : block 283 19 = true := by decide +kernel
private lemma b283_20 : block 283 20 = true := by decide +kernel
private lemma b283_21 : block 283 21 = true := by decide +kernel
private lemma b283_22 : block 283 22 = true := by decide +kernel
private lemma b283_23 : block 283 23 = true := by decide +kernel
private lemma b283_24 : block 283 24 = true := by decide +kernel
private lemma b283_25 : block 283 25 = true := by decide +kernel
private lemma b283_26 : block 283 26 = true := by decide +kernel
private lemma b283_27 : block 283 27 = true := by decide +kernel
private lemma b283_28 : block 283 28 = true := by decide +kernel
private lemma b283_29 : block 283 29 = true := by decide +kernel
private lemma b283_30 : block 283 30 = true := by decide +kernel
private lemma b283_31 : block 283 31 = true := by decide +kernel
private lemma b283_32 : block 283 32 = true := by decide +kernel
private lemma b283_33 : block 283 33 = true := by decide +kernel
private lemma b283_34 : block 283 34 = true := by decide +kernel
private lemma b283_35 : block 283 35 = true := by decide +kernel
private lemma b283_36 : block 283 36 = true := by decide +kernel
private lemma b283_37 : block 283 37 = true := by decide +kernel
private lemma b283_38 : block 283 38 = true := by decide +kernel
private lemma b283_39 : block 283 39 = true := by decide +kernel
private lemma b283_40 : block 283 40 = true := by decide +kernel
private lemma b283_41 : block 283 41 = true := by decide +kernel
private lemma b283_42 : block 283 42 = true := by decide +kernel
private lemma b283_43 : block 283 43 = true := by decide +kernel
private lemma b283_44 : block 283 44 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row283 (i : ℕ) (hi : i ≤ 44) : block 283 i = true := by
  interval_cases i
  · exact b283_0
  · exact b283_1
  · exact b283_2
  · exact b283_3
  · exact b283_4
  · exact b283_5
  · exact b283_6
  · exact b283_7
  · exact b283_8
  · exact b283_9
  · exact b283_10
  · exact b283_11
  · exact b283_12
  · exact b283_13
  · exact b283_14
  · exact b283_15
  · exact b283_16
  · exact b283_17
  · exact b283_18
  · exact b283_19
  · exact b283_20
  · exact b283_21
  · exact b283_22
  · exact b283_23
  · exact b283_24
  · exact b283_25
  · exact b283_26
  · exact b283_27
  · exact b283_28
  · exact b283_29
  · exact b283_30
  · exact b283_31
  · exact b283_32
  · exact b283_33
  · exact b283_34
  · exact b283_35
  · exact b283_36
  · exact b283_37
  · exact b283_38
  · exact b283_39
  · exact b283_40
  · exact b283_41
  · exact b283_42
  · exact b283_43
  · exact b283_44
private lemma b293_0 : block 293 0 = true := by decide +kernel
private lemma b293_1 : block 293 1 = true := by decide +kernel
private lemma b293_2 : block 293 2 = true := by decide +kernel
private lemma b293_3 : block 293 3 = true := by decide +kernel
private lemma b293_4 : block 293 4 = true := by decide +kernel
private lemma b293_5 : block 293 5 = true := by decide +kernel
private lemma b293_6 : block 293 6 = true := by decide +kernel
private lemma b293_7 : block 293 7 = true := by decide +kernel
private lemma b293_8 : block 293 8 = true := by decide +kernel
private lemma b293_9 : block 293 9 = true := by decide +kernel
private lemma b293_10 : block 293 10 = true := by decide +kernel
private lemma b293_11 : block 293 11 = true := by decide +kernel
private lemma b293_12 : block 293 12 = true := by decide +kernel
private lemma b293_13 : block 293 13 = true := by decide +kernel
private lemma b293_14 : block 293 14 = true := by decide +kernel
private lemma b293_15 : block 293 15 = true := by decide +kernel
private lemma b293_16 : block 293 16 = true := by decide +kernel
private lemma b293_17 : block 293 17 = true := by decide +kernel
private lemma b293_18 : block 293 18 = true := by decide +kernel
private lemma b293_19 : block 293 19 = true := by decide +kernel
private lemma b293_20 : block 293 20 = true := by decide +kernel
private lemma b293_21 : block 293 21 = true := by decide +kernel
private lemma b293_22 : block 293 22 = true := by decide +kernel
private lemma b293_23 : block 293 23 = true := by decide +kernel
private lemma b293_24 : block 293 24 = true := by decide +kernel
private lemma b293_25 : block 293 25 = true := by decide +kernel
private lemma b293_26 : block 293 26 = true := by decide +kernel
private lemma b293_27 : block 293 27 = true := by decide +kernel
private lemma b293_28 : block 293 28 = true := by decide +kernel
private lemma b293_29 : block 293 29 = true := by decide +kernel
private lemma b293_30 : block 293 30 = true := by decide +kernel
private lemma b293_31 : block 293 31 = true := by decide +kernel
private lemma b293_32 : block 293 32 = true := by decide +kernel
private lemma b293_33 : block 293 33 = true := by decide +kernel
private lemma b293_34 : block 293 34 = true := by decide +kernel
private lemma b293_35 : block 293 35 = true := by decide +kernel
private lemma b293_36 : block 293 36 = true := by decide +kernel
private lemma b293_37 : block 293 37 = true := by decide +kernel
private lemma b293_38 : block 293 38 = true := by decide +kernel
private lemma b293_39 : block 293 39 = true := by decide +kernel
private lemma b293_40 : block 293 40 = true := by decide +kernel
private lemma b293_41 : block 293 41 = true := by decide +kernel
private lemma b293_42 : block 293 42 = true := by decide +kernel
private lemma b293_43 : block 293 43 = true := by decide +kernel
private lemma b293_44 : block 293 44 = true := by decide +kernel
private lemma b293_45 : block 293 45 = true := by decide +kernel
private lemma b293_46 : block 293 46 = true := by decide +kernel
private lemma b293_47 : block 293 47 = true := by decide +kernel
private lemma b293_48 : block 293 48 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row293 (i : ℕ) (hi : i ≤ 48) : block 293 i = true := by
  interval_cases i
  · exact b293_0
  · exact b293_1
  · exact b293_2
  · exact b293_3
  · exact b293_4
  · exact b293_5
  · exact b293_6
  · exact b293_7
  · exact b293_8
  · exact b293_9
  · exact b293_10
  · exact b293_11
  · exact b293_12
  · exact b293_13
  · exact b293_14
  · exact b293_15
  · exact b293_16
  · exact b293_17
  · exact b293_18
  · exact b293_19
  · exact b293_20
  · exact b293_21
  · exact b293_22
  · exact b293_23
  · exact b293_24
  · exact b293_25
  · exact b293_26
  · exact b293_27
  · exact b293_28
  · exact b293_29
  · exact b293_30
  · exact b293_31
  · exact b293_32
  · exact b293_33
  · exact b293_34
  · exact b293_35
  · exact b293_36
  · exact b293_37
  · exact b293_38
  · exact b293_39
  · exact b293_40
  · exact b293_41
  · exact b293_42
  · exact b293_43
  · exact b293_44
  · exact b293_45
  · exact b293_46
  · exact b293_47
  · exact b293_48
private lemma b307_0 : block 307 0 = true := by decide +kernel
private lemma b307_1 : block 307 1 = true := by decide +kernel
private lemma b307_2 : block 307 2 = true := by decide +kernel
private lemma b307_3 : block 307 3 = true := by decide +kernel
private lemma b307_4 : block 307 4 = true := by decide +kernel
private lemma b307_5 : block 307 5 = true := by decide +kernel
private lemma b307_6 : block 307 6 = true := by decide +kernel
private lemma b307_7 : block 307 7 = true := by decide +kernel
private lemma b307_8 : block 307 8 = true := by decide +kernel
private lemma b307_9 : block 307 9 = true := by decide +kernel
private lemma b307_10 : block 307 10 = true := by decide +kernel
private lemma b307_11 : block 307 11 = true := by decide +kernel
private lemma b307_12 : block 307 12 = true := by decide +kernel
private lemma b307_13 : block 307 13 = true := by decide +kernel
private lemma b307_14 : block 307 14 = true := by decide +kernel
private lemma b307_15 : block 307 15 = true := by decide +kernel
private lemma b307_16 : block 307 16 = true := by decide +kernel
private lemma b307_17 : block 307 17 = true := by decide +kernel
private lemma b307_18 : block 307 18 = true := by decide +kernel
private lemma b307_19 : block 307 19 = true := by decide +kernel
private lemma b307_20 : block 307 20 = true := by decide +kernel
private lemma b307_21 : block 307 21 = true := by decide +kernel
private lemma b307_22 : block 307 22 = true := by decide +kernel
private lemma b307_23 : block 307 23 = true := by decide +kernel
private lemma b307_24 : block 307 24 = true := by decide +kernel
private lemma b307_25 : block 307 25 = true := by decide +kernel
private lemma b307_26 : block 307 26 = true := by decide +kernel
private lemma b307_27 : block 307 27 = true := by decide +kernel
private lemma b307_28 : block 307 28 = true := by decide +kernel
private lemma b307_29 : block 307 29 = true := by decide +kernel
private lemma b307_30 : block 307 30 = true := by decide +kernel
private lemma b307_31 : block 307 31 = true := by decide +kernel
private lemma b307_32 : block 307 32 = true := by decide +kernel
private lemma b307_33 : block 307 33 = true := by decide +kernel
private lemma b307_34 : block 307 34 = true := by decide +kernel
private lemma b307_35 : block 307 35 = true := by decide +kernel
private lemma b307_36 : block 307 36 = true := by decide +kernel
private lemma b307_37 : block 307 37 = true := by decide +kernel
private lemma b307_38 : block 307 38 = true := by decide +kernel
private lemma b307_39 : block 307 39 = true := by decide +kernel
private lemma b307_40 : block 307 40 = true := by decide +kernel
private lemma b307_41 : block 307 41 = true := by decide +kernel
private lemma b307_42 : block 307 42 = true := by decide +kernel
private lemma b307_43 : block 307 43 = true := by decide +kernel
private lemma b307_44 : block 307 44 = true := by decide +kernel
private lemma b307_45 : block 307 45 = true := by decide +kernel
private lemma b307_46 : block 307 46 = true := by decide +kernel
private lemma b307_47 : block 307 47 = true := by decide +kernel
private lemma b307_48 : block 307 48 = true := by decide +kernel
private lemma b307_49 : block 307 49 = true := by decide +kernel
private lemma b307_50 : block 307 50 = true := by decide +kernel
private lemma b307_51 : block 307 51 = true := by decide +kernel
private lemma b307_52 : block 307 52 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row307 (i : ℕ) (hi : i ≤ 52) : block 307 i = true := by
  interval_cases i
  · exact b307_0
  · exact b307_1
  · exact b307_2
  · exact b307_3
  · exact b307_4
  · exact b307_5
  · exact b307_6
  · exact b307_7
  · exact b307_8
  · exact b307_9
  · exact b307_10
  · exact b307_11
  · exact b307_12
  · exact b307_13
  · exact b307_14
  · exact b307_15
  · exact b307_16
  · exact b307_17
  · exact b307_18
  · exact b307_19
  · exact b307_20
  · exact b307_21
  · exact b307_22
  · exact b307_23
  · exact b307_24
  · exact b307_25
  · exact b307_26
  · exact b307_27
  · exact b307_28
  · exact b307_29
  · exact b307_30
  · exact b307_31
  · exact b307_32
  · exact b307_33
  · exact b307_34
  · exact b307_35
  · exact b307_36
  · exact b307_37
  · exact b307_38
  · exact b307_39
  · exact b307_40
  · exact b307_41
  · exact b307_42
  · exact b307_43
  · exact b307_44
  · exact b307_45
  · exact b307_46
  · exact b307_47
  · exact b307_48
  · exact b307_49
  · exact b307_50
  · exact b307_51
  · exact b307_52
private lemma b311_0 : block 311 0 = true := by decide +kernel
private lemma b311_1 : block 311 1 = true := by decide +kernel
private lemma b311_2 : block 311 2 = true := by decide +kernel
private lemma b311_3 : block 311 3 = true := by decide +kernel
private lemma b311_4 : block 311 4 = true := by decide +kernel
private lemma b311_5 : block 311 5 = true := by decide +kernel
private lemma b311_6 : block 311 6 = true := by decide +kernel
private lemma b311_7 : block 311 7 = true := by decide +kernel
private lemma b311_8 : block 311 8 = true := by decide +kernel
private lemma b311_9 : block 311 9 = true := by decide +kernel
private lemma b311_10 : block 311 10 = true := by decide +kernel
private lemma b311_11 : block 311 11 = true := by decide +kernel
private lemma b311_12 : block 311 12 = true := by decide +kernel
private lemma b311_13 : block 311 13 = true := by decide +kernel
private lemma b311_14 : block 311 14 = true := by decide +kernel
private lemma b311_15 : block 311 15 = true := by decide +kernel
private lemma b311_16 : block 311 16 = true := by decide +kernel
private lemma b311_17 : block 311 17 = true := by decide +kernel
private lemma b311_18 : block 311 18 = true := by decide +kernel
private lemma b311_19 : block 311 19 = true := by decide +kernel
private lemma b311_20 : block 311 20 = true := by decide +kernel
private lemma b311_21 : block 311 21 = true := by decide +kernel
private lemma b311_22 : block 311 22 = true := by decide +kernel
private lemma b311_23 : block 311 23 = true := by decide +kernel
private lemma b311_24 : block 311 24 = true := by decide +kernel
private lemma b311_25 : block 311 25 = true := by decide +kernel
private lemma b311_26 : block 311 26 = true := by decide +kernel
private lemma b311_27 : block 311 27 = true := by decide +kernel
private lemma b311_28 : block 311 28 = true := by decide +kernel
private lemma b311_29 : block 311 29 = true := by decide +kernel
private lemma b311_30 : block 311 30 = true := by decide +kernel
private lemma b311_31 : block 311 31 = true := by decide +kernel
private lemma b311_32 : block 311 32 = true := by decide +kernel
private lemma b311_33 : block 311 33 = true := by decide +kernel
private lemma b311_34 : block 311 34 = true := by decide +kernel
private lemma b311_35 : block 311 35 = true := by decide +kernel
private lemma b311_36 : block 311 36 = true := by decide +kernel
private lemma b311_37 : block 311 37 = true := by decide +kernel
private lemma b311_38 : block 311 38 = true := by decide +kernel
private lemma b311_39 : block 311 39 = true := by decide +kernel
private lemma b311_40 : block 311 40 = true := by decide +kernel
private lemma b311_41 : block 311 41 = true := by decide +kernel
private lemma b311_42 : block 311 42 = true := by decide +kernel
private lemma b311_43 : block 311 43 = true := by decide +kernel
private lemma b311_44 : block 311 44 = true := by decide +kernel
private lemma b311_45 : block 311 45 = true := by decide +kernel
private lemma b311_46 : block 311 46 = true := by decide +kernel
private lemma b311_47 : block 311 47 = true := by decide +kernel
private lemma b311_48 : block 311 48 = true := by decide +kernel
private lemma b311_49 : block 311 49 = true := by decide +kernel
private lemma b311_50 : block 311 50 = true := by decide +kernel
private lemma b311_51 : block 311 51 = true := by decide +kernel
private lemma b311_52 : block 311 52 = true := by decide +kernel
private lemma b311_53 : block 311 53 = true := by decide +kernel
private lemma b311_54 : block 311 54 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row311 (i : ℕ) (hi : i ≤ 54) : block 311 i = true := by
  interval_cases i
  · exact b311_0
  · exact b311_1
  · exact b311_2
  · exact b311_3
  · exact b311_4
  · exact b311_5
  · exact b311_6
  · exact b311_7
  · exact b311_8
  · exact b311_9
  · exact b311_10
  · exact b311_11
  · exact b311_12
  · exact b311_13
  · exact b311_14
  · exact b311_15
  · exact b311_16
  · exact b311_17
  · exact b311_18
  · exact b311_19
  · exact b311_20
  · exact b311_21
  · exact b311_22
  · exact b311_23
  · exact b311_24
  · exact b311_25
  · exact b311_26
  · exact b311_27
  · exact b311_28
  · exact b311_29
  · exact b311_30
  · exact b311_31
  · exact b311_32
  · exact b311_33
  · exact b311_34
  · exact b311_35
  · exact b311_36
  · exact b311_37
  · exact b311_38
  · exact b311_39
  · exact b311_40
  · exact b311_41
  · exact b311_42
  · exact b311_43
  · exact b311_44
  · exact b311_45
  · exact b311_46
  · exact b311_47
  · exact b311_48
  · exact b311_49
  · exact b311_50
  · exact b311_51
  · exact b311_52
  · exact b311_53
  · exact b311_54
private lemma b313_0 : block 313 0 = true := by decide +kernel
private lemma b313_1 : block 313 1 = true := by decide +kernel
private lemma b313_2 : block 313 2 = true := by decide +kernel
private lemma b313_3 : block 313 3 = true := by decide +kernel
private lemma b313_4 : block 313 4 = true := by decide +kernel
private lemma b313_5 : block 313 5 = true := by decide +kernel
private lemma b313_6 : block 313 6 = true := by decide +kernel
private lemma b313_7 : block 313 7 = true := by decide +kernel
private lemma b313_8 : block 313 8 = true := by decide +kernel
private lemma b313_9 : block 313 9 = true := by decide +kernel
private lemma b313_10 : block 313 10 = true := by decide +kernel
private lemma b313_11 : block 313 11 = true := by decide +kernel
private lemma b313_12 : block 313 12 = true := by decide +kernel
private lemma b313_13 : block 313 13 = true := by decide +kernel
private lemma b313_14 : block 313 14 = true := by decide +kernel
private lemma b313_15 : block 313 15 = true := by decide +kernel
private lemma b313_16 : block 313 16 = true := by decide +kernel
private lemma b313_17 : block 313 17 = true := by decide +kernel
private lemma b313_18 : block 313 18 = true := by decide +kernel
private lemma b313_19 : block 313 19 = true := by decide +kernel
private lemma b313_20 : block 313 20 = true := by decide +kernel
private lemma b313_21 : block 313 21 = true := by decide +kernel
private lemma b313_22 : block 313 22 = true := by decide +kernel
private lemma b313_23 : block 313 23 = true := by decide +kernel
private lemma b313_24 : block 313 24 = true := by decide +kernel
private lemma b313_25 : block 313 25 = true := by decide +kernel
private lemma b313_26 : block 313 26 = true := by decide +kernel
private lemma b313_27 : block 313 27 = true := by decide +kernel
private lemma b313_28 : block 313 28 = true := by decide +kernel
private lemma b313_29 : block 313 29 = true := by decide +kernel
private lemma b313_30 : block 313 30 = true := by decide +kernel
private lemma b313_31 : block 313 31 = true := by decide +kernel
private lemma b313_32 : block 313 32 = true := by decide +kernel
private lemma b313_33 : block 313 33 = true := by decide +kernel
private lemma b313_34 : block 313 34 = true := by decide +kernel
private lemma b313_35 : block 313 35 = true := by decide +kernel
private lemma b313_36 : block 313 36 = true := by decide +kernel
private lemma b313_37 : block 313 37 = true := by decide +kernel
private lemma b313_38 : block 313 38 = true := by decide +kernel
private lemma b313_39 : block 313 39 = true := by decide +kernel
private lemma b313_40 : block 313 40 = true := by decide +kernel
private lemma b313_41 : block 313 41 = true := by decide +kernel
private lemma b313_42 : block 313 42 = true := by decide +kernel
private lemma b313_43 : block 313 43 = true := by decide +kernel
private lemma b313_44 : block 313 44 = true := by decide +kernel
private lemma b313_45 : block 313 45 = true := by decide +kernel
private lemma b313_46 : block 313 46 = true := by decide +kernel
private lemma b313_47 : block 313 47 = true := by decide +kernel
private lemma b313_48 : block 313 48 = true := by decide +kernel
private lemma b313_49 : block 313 49 = true := by decide +kernel
private lemma b313_50 : block 313 50 = true := by decide +kernel
private lemma b313_51 : block 313 51 = true := by decide +kernel
private lemma b313_52 : block 313 52 = true := by decide +kernel
private lemma b313_53 : block 313 53 = true := by decide +kernel
private lemma b313_54 : block 313 54 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
private lemma row313 (i : ℕ) (hi : i ≤ 54) : block 313 i = true := by
  interval_cases i
  · exact b313_0
  · exact b313_1
  · exact b313_2
  · exact b313_3
  · exact b313_4
  · exact b313_5
  · exact b313_6
  · exact b313_7
  · exact b313_8
  · exact b313_9
  · exact b313_10
  · exact b313_11
  · exact b313_12
  · exact b313_13
  · exact b313_14
  · exact b313_15
  · exact b313_16
  · exact b313_17
  · exact b313_18
  · exact b313_19
  · exact b313_20
  · exact b313_21
  · exact b313_22
  · exact b313_23
  · exact b313_24
  · exact b313_25
  · exact b313_26
  · exact b313_27
  · exact b313_28
  · exact b313_29
  · exact b313_30
  · exact b313_31
  · exact b313_32
  · exact b313_33
  · exact b313_34
  · exact b313_35
  · exact b313_36
  · exact b313_37
  · exact b313_38
  · exact b313_39
  · exact b313_40
  · exact b313_41
  · exact b313_42
  · exact b313_43
  · exact b313_44
  · exact b313_45
  · exact b313_46
  · exact b313_47
  · exact b313_48
  · exact b313_49
  · exact b313_50
  · exact b313_51
  · exact b313_52
  · exact b313_53
  · exact b313_54

set_option maxHeartbeats 6500000 in
private lemma grid {n i : ℕ} (hn : n ∈ indices) (hi : i ≤ (n*(n+1))/1792) :
    block n i = true := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row17 i hi
  · exact row19 i hi
  · exact row23 i hi
  · exact row29 i hi
  · exact row31 i hi
  · exact row37 i hi
  · exact row41 i hi
  · exact row43 i hi
  · exact row47 i hi
  · exact row53 i hi
  · exact row59 i hi
  · exact row61 i hi
  · exact row67 i hi
  · exact row71 i hi
  · exact row73 i hi
  · exact row79 i hi
  · exact row83 i hi
  · exact row89 i hi
  · exact row97 i hi
  · exact row101 i hi
  · exact row103 i hi
  · exact row107 i hi
  · exact row109 i hi
  · exact row113 i hi
  · exact row127 i hi
  · exact row131 i hi
  · exact row137 i hi
  · exact row139 i hi
  · exact row149 i hi
  · exact row151 i hi
  · exact row157 i hi
  · exact row163 i hi
  · exact row167 i hi
  · exact row173 i hi
  · exact row179 i hi
  · exact row181 i hi
  · exact row191 i hi
  · exact row193 i hi
  · exact row197 i hi
  · exact row199 i hi
  · exact row211 i hi
  · exact row223 i hi
  · exact row227 i hi
  · exact row229 i hi
  · exact row233 i hi
  · exact row239 i hi
  · exact row241 i hi
  · exact row251 i hi
  · exact row257 i hi
  · exact row263 i hi
  · exact row269 i hi
  · exact row271 i hi
  · exact row277 i hi
  · exact row281 i hi
  · exact row283 i hi
  · exact row293 i hi
  · exact row307 i hi
  · exact row311 i hi
  · exact row313 i hi

end SchroderBM

open SchroderBM

theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hn hn' hnp p hp hl hh hr hs
  exact block_sound hn hn' hp hl hh hr hs (grid (picked hn hn' hnp) (by omega))


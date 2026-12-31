import OMAReductions.R_mo_270785_R1_H3_R1_H1_R1
import Mathlib
-- Credit: @Aranduil with OpenAI. Uses shift_cong from the parent R1 by @7fff-zip.
-- https://github.com/lefttosolve2/open-math-agents/blob/4458d1e501039fcfd469cc97f8f552432ec33379/reductions/mo-270785.R1.lean#L117-L138
-- Source: https://mathoverflow.net/questions/270785, question 1.
-- This certificate handles every n > 2 in the indicated r range.
-- For each truncation order, choose p > r for which the only residue
-- zero is 2. A two-step Pascal identity permits division by n−2 in the
-- integers, before taking residues. This excludes every positive lift of
-- 2 without a bound on n or its prime factors. The residues below are
-- exponential generating function coefficients in little-endian base
-- 2^26. Reciprocals of factorials are reconstructed backwards from a
-- single seed. Exact multiplication and a digit bound certify the
-- convolution for the original recurrence, with a separate nonzero
-- residual for the divided identity.
namespace BellCertificate
open Finset

def digit (B X i : ℕ) := X / B^i % B

def pack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => pack B f t + f t * B^t

lemma digits_exact (B Y t : ℕ) : pack B (digit B Y) t + Y / B^t * B^t = Y := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    rw [pack, digit, pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.mod_add_div (Y / B^t) B
    calc
      _ = pack B (digit B Y) t + ((Y / B^t % B) + B * (Y / B^t / B)) * B^t := by ring
      _ = Y := by rw [h, ih]

lemma digits_spec (B Y t : ℕ) : Y ≡ pack B (digit B Y) t [MOD B^t] := by
  have h : Y / B^t * B^t ≡ 0 [MOD B^t] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have he := h.add_left (pack B (digit B Y) t)
  rw [digits_exact, add_zero] at he
  exact he

def conv (B X Y i : ℕ) := ∑ k ∈ range (i+1), digit B X k * digit B Y (i-k)

lemma conv_succ (B X Y i : ℕ) :
    conv B X Y (i+1) = X % B * digit B Y (i+1) + conv B (X/B) Y i := by
  unfold conv
  rw [sum_range_succ', add_comm]
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  congr 1
  · simp [digit]
  · apply sum_congr rfl
    intro k _
    simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma conv_pack (B X Y n : ℕ) :
    pack B (conv B X Y) (n+1) =
      X % B * pack B (digit B Y) (n+1) + B * pack B (conv B (X/B) Y) n := by
  induction n with
  | zero => simp [pack, conv, digit]
  | succ n ih =>
    rw [pack, ih, conv_succ, pack.eq_2 B (digit B Y) (n+1),
        pack.eq_2 B (conv B (X/B) Y) n, pow_succ]
    ring

lemma product_spec (B X Y t : ℕ) : X*Y ≡ pack B (conv B X Y) t [MOD B^t] := by
  induction t generalizing X with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ t ih =>
    rw [conv_pack]
    have h := (ih (X/B)).mul_left' B
    rw [← pow_succ'] at h
    have e := ((digits_spec B Y (t+1)).mul_left (X%B)).add h
    apply Eq.trans _ (show (X%B * Y + B * (X/B*Y)) % B^(t+1) = _ from e)
    rw [← mul_assoc, ← add_mul, Nat.mod_add_div]

lemma pack_lt {B : ℕ} (f : ℕ → ℕ) {n : ℕ} (h : ∀ i < n, f i < B) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pow_succ, mul_comm (B^n)]
    have hi := Nat.mul_le_mul_right (B^n) (h n (by omega))
    rw [Nat.succ_mul] at hi
    have := ih (fun i hi => h i (by omega))
    omega

/-- B exceeds the sum of any p products of single residues. -/
theorem digit_product {B p X Y i : ℕ} (hb : p*p*p < B) (hi : i < p)
    (hx : ∀ k < p, digit B X k < p) (hy : ∀ k < p, digit B Y k < p) :
    digit B (X*Y) i = conv B X Y i := by
  have hc : ∀ j < i+1, conv B X Y j < B := by
    intro j hj
    apply lt_of_le_of_lt _ hb
    calc
      _ ≤ ∑ _k ∈ range (j+1), p*p := by
        apply sum_le_sum
        intro k hk
        simp only [mem_range] at hk
        exact Nat.mul_le_mul (hx k (by omega)).le (hy (j-k) (by omega)).le
      _ = p*p*(j+1) := by simp [mul_comm]
      _ ≤ p*p*p := Nat.mul_le_mul_left _ (by omega)
  have hm := product_spec B X Y (i+1)
  have hd : digit B (X*Y) i = X*Y % B^(i+1) / B^i := by
    unfold digit
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [hd, show X*Y % B^(i+1) = _ from hm, Nat.mod_eq_of_lt (pack_lt _ hc), pack]
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_left _ _
  · rw [Nat.succ_mul, add_comm]
    exact Nat.add_lt_add_left (pack_lt _ (fun j hj => hc j (by omega))) _
end BellCertificate

namespace BellCertificate
open Finset

def B : ℕ := 67108864
def d (X i : ℕ) := digit B X i

def each (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => each f n && f n

lemma each_at {f : ℕ → Bool} {n i : ℕ} (h : each f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.2
    exact ih h.1 lt

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

lemma tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

/-- X contains reciprocal factorials up to r−1. Y contains the EGF
coefficients a(i)/i! through p−1. Both tables consist of residues. -/
def valid (r p X Y : ℕ) : Bool :=
  decide (r < p) && decide (p*p*p < B) && decide p.Prime &&
  (d X 0 == 1) && (d Y 0 == 1) && (d (X*Y) (p-1) % p == p-1) &&
  each (fun i => decide (d X i < p) && decide (d Y i < p) &&
    (if i < r then true else d X i == 0) &&
    (if i+1 < r then ((i+1)*d X (i+1)) % p == d X i else true) &&
    (if i+1 < p then (d (X*Y) i + (i+1)*d Y (i+1)) % p == 0 else true) &&
    (if i = 2 then true else d Y i != 0)) p &&
  ((d (X*Y) (p-1) + tally (fun j => j*d X (j+1)*d Y (p-j)) (r-1) +
      d X (r-1)*d Y (p-(r-1))) % p != 0)

structure Good (r p X Y : ℕ) : Prop where
  rp : r < p
  base : p*p*p < B
  prime : p.Prime
  x0 : d X 0 = 1
  y0 : d Y 0 = 1
  endTerm : d (X*Y) (p-1) % p = p-1
  xsmall : ∀ i < p, d X i < p
  ysmall : ∀ i < p, d Y i < p
  xmax : ∀ i < p, r ≤ i → d X i = 0
  xrec : ∀ i, i+1 < r → ((i+1)*d X (i+1)) % p = d X i
  yrec : ∀ i, i+1 < p → (d (X*Y) i + (i+1)*d Y (i+1)) % p = 0
  ynz : ∀ i < p, i ≠ 2 → d Y i ≠ 0
  simple : (d (X*Y) (p-1) + (∑ j ∈ range (r-1), j*d X (j+1)*d Y (p-j)) +
      d X (r-1)*d Y (p-(r-1))) % p ≠ 0

lemma valid_good {r p X Y : ℕ} (h : valid r p X Y = true) : Good r p X Y := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, tally_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hrp, hb⟩, hp⟩, hx⟩, hy⟩, he⟩, ht⟩, hs⟩
  have ha (i : ℕ) (hi : i < p) := each_at ht hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  refine ⟨hrp, hb, hp, hx, hy, he, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
  · exact fun i hi => (ha i hi).1.1.1.1.1
  · exact fun i hi => (ha i hi).1.1.1.1.2
  · intro i hi hir
    simpa [not_lt.mpr hir] using (ha i hi).1.1.1.2
  · intro i hi
    simpa [hi] using (ha i (by omega)).1.1.2
  · intro i hi
    simpa [hi] using (ha i (by omega)).1.2
  · intro i hi hn
    simpa [hn] using (ha i hi).2
end BellCertificate

namespace BellCertificate
open Finset
def Rec (r : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ n, a (n+1) = -∑ k ∈ range (min n (r-1)+1), (n.choose k : ℤ) * a (n-k)

/-- Eliminate a(m+1) using Pascal's rule. Each term left in the equation
for a(m+2) has a binomial coefficient with positive lower index. -/
theorem pascal {a : ℕ → ℤ} {r m : ℕ} (h : Rec r a) (hr : 2 ≤ r) (hm : r ≤ m)
    (hz : a (m+2) = 0) :
    ∑ k ∈ range (r-1), (m.choose (k+1) : ℤ) * a (m-k) =
      (m.choose (r-1) : ℤ) * a (m-(r-1)) := by
  have ha := h m
  have hb := h (m+1)
  rw [min_eq_right (by omega)] at ha hb
  rw [hz, sum_range_succ'] at hb
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_succ_succ',
    Nat.add_sub_add_right, Nat.cast_add, add_mul, sum_add_distrib] at hb
  rw [sum_range_succ] at ha
  linarith

def weight (r k : ℕ) : ℤ := ((r.factorial / (k+1) : ℕ) : ℤ)

lemma weight_eq {r k : ℕ} (hk : k < r) :
    weight r k * ((k:ℤ)+1) = (r.factorial : ℤ) := by
  unfold weight
  exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos k) hk)

lemma scale {m k r : ℕ} (hm : 0 < m) (hk : k < r) :
    (r.factorial : ℤ) * (m.choose (k+1) : ℤ) =
      (m:ℤ) * (weight r k * ((m-1).choose k : ℤ)) := by
  have hs : (m:ℤ) * ((m-1).choose k : ℤ) = (m.choose (k+1) : ℤ) * ((k:ℤ)+1) := by
    have eq := Nat.add_one_mul_choose_eq (m-1) k
    rw [Nat.sub_add_cancel hm] at eq
    exact_mod_cast eq
  rw [← weight_eq hk]
  linear_combination -weight r k * hs

/-- Cancel m in the integers, even when p divides m to high order. -/
theorem cancel {a : ℕ → ℤ} {r m : ℕ} (h : Rec r a) (hr : 2 ≤ r) (hm : r ≤ m)
    (hz : a (m+2) = 0) :
    ∑ k ∈ range (r-1), weight r k * ((m-1).choose k : ℤ) * a (m-k) =
      weight r (r-2) * ((m-1).choose (r-2) : ℤ) * a (m-(r-1)) := by
  apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega)
  rw [Finset.mul_sum]
  have h' := congrArg (fun z : ℤ => (r.factorial : ℤ) * z) (pascal h hr hm hz)
  rw [Finset.mul_sum, ← mul_assoc, show r-1 = r-2+1 by omega, scale (by omega) (by omega)] at h'
  rw [← mul_assoc, show r-1 = r-2+1 by omega]
  refine Eq.trans (Finset.sum_congr rfl ?_) h'
  intro k hk
  simp only [mem_range] at hk
  rw [← mul_assoc, ← mul_assoc (r.factorial : ℤ), scale (by omega) (by omega)]
end BellCertificate
namespace BellCertificate
open Finset
variable {r p X Y : ℕ}

lemma coeff_x (g : Good r p X Y) (k : ℕ) (hk : k < r) :
    (d X k : ZMod p) * (k.factorial : ZMod p) = 1 := by
  induction k with
  | zero => simp [g.x0]
  | succ k ih =>
    have ht : ((((k+1)*d X (k+1) : ℕ)) : ZMod p) = (d X k : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff ..).2
        ((g.xrec k hk).trans (Nat.mod_eq_of_lt (g.xsmall k (by have := g.rp; omega))).symm)
    push_cast at ht
    rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm, ← mul_assoc, Nat.cast_add, Nat.cast_one, ht]
    exact ih (by omega)

lemma term (g : Good r p X Y) {k i : ℕ} (hki : k ≤ i) (hkr : k < r) :
    (i.choose k : ZMod p) * ((i-k).factorial : ZMod p) =
      (i.factorial : ZMod p) * d X k := by
  have hc : (i.choose k : ZMod p) * (k.factorial : ZMod p) * ((i-k).factorial : ZMod p) =
      (i.factorial : ZMod p) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hki)
  rw [← hc]
  calc
    _ = (i.choose k : ZMod p) * ((i-k).factorial : ZMod p) *
      ((d X k : ZMod p) * (k.factorial : ZMod p)) := by rw [coeff_x g k hkr, mul_one]
    _ = _ := by ring

/-- Conversion from the integer recursion to the product of the two
truncated exponential series. -/
lemma next (g : Good r p X Y) {a : ℕ → ℤ} (h : Rec r a) {i : ℕ} (hi : i < p)
    (ih : ∀ j ≤ i, (a j : ZMod p) = (j.factorial : ZMod p)*d Y j) :
    (a (i+1) : ZMod p) = -((i.factorial : ZMod p)*d (X*Y) i) := by
  have hxy : d (X*Y) i = ∑ k ∈ range (i+1), d X k * d Y (i-k) :=
    digit_product g.base hi g.xsmall g.ysmall
  rw [h, hxy]
  push_cast
  congr 1
  rw [Finset.mul_sum]
  have sub : range (min i (r-1)+1) ⊆ range (i+1) :=
    range_mono (by omega)
  calc
    _ = ∑ k ∈ range (min i (r-1)+1),
        (i.factorial : ZMod p) * ((d X k : ZMod p)*d Y (i-k)) := by
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      have hr : 0 < r := by
        by_contra! hnr
        have h00 := g.xmax 0 (by omega) (by omega)
        rw [g.x0] at h00
        omega
      rw [ih _ (by omega), ← mul_assoc, term g (by omega) (by omega), mul_assoc]
    _ = _ := by
      apply sum_subset sub
      intro k hk hn
      simp only [mem_range] at hk hn
      simp [g.xmax k (by omega) (by omega)]

lemma coeff_y (g : Good r p X Y) {a : ℕ → ℤ} (h : Rec r a) (h0 : a 0 = 1)
    (j : ℕ) (hj : j < p) :
    (a j : ZMod p) = (j.factorial : ZMod p)*d Y j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [h0,g.y0]
    | succ i =>
      have e : (((d (X*Y) i + (i+1)*d Y (i+1) : ℕ)) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero (g.yrec i hj))
      push_cast at e
      rw [next g h (by omega) (fun j hj' => ih j (by omega) (by omega)), Nat.factorial_succ]
      push_cast
      linear_combination -(i.factorial : ZMod p) * e

lemma period_value (g : Good r p X Y) {a : ℕ → ℤ} (h : Rec r a) (h0 : a 0 = 1) :
    (p:ℤ) ∣ a p + 1 := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hp := g.prime.two_le
  have ht : (d (X*Y) (p-1) : ZMod p) = ((p-1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff ..).2
      (g.endTerm.trans (Nat.mod_eq_of_lt (by omega)).symm)
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub] at ht
  have hs := next g h (i:=p-1) (by omega) (fun j hj => coeff_y g h h0 j (by omega))
  rw [Nat.sub_add_cancel (by omega), ZMod.wilsons_lemma, ht] at hs
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hs]
  ring

lemma force_two (g : Good r p X Y) (hr : 2 ≤ r) {a : ℕ → ℤ}
    (h : Rec r a) (h0 : a 0 = 1) {n : ℕ} (hz : a n = 0) : n % p = 2 := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hi := Nat.mod_lt n g.prime.pos
  have hs := OMA.R_mo_270785_R1.shift_cong r hr a h0 h p g.prime g.rp
    (period_value g h h0) (n%p) (n/p)
  rw [Nat.mod_add_div, hz, Int.cast_zero, coeff_y g h h0 _ hi] at hs
  by_contra hn
  have hf : (((n%p).factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, g.prime.dvd_factorial]
    omega
  have hg : (d Y (n%p) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (g.ynz _ hi hn)) (g.ysmall _ hi)
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hf hg)) hs.symm
end BellCertificate
namespace BellCertificate
open Finset
variable {r p X Y : ℕ}

lemma previous_choose {p t k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p+p*t-1).choose k : ZMod p) = ((p-1).choose k : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := p+p*t-1) (k := k) (p := p)
  rw [show p+p*t-1 = p-1+p*t by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : p-1 < p), Nat.mod_eq_of_lt hk,
    Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at h
  rw [show p+p*t-1 = p-1+p*t by omega]
  exact (ZMod.natCast_eq_natCast_iff ..).2 h

def W (p r k : ℕ) : ZMod p :=
  (weight r k : ZMod p) * ((p-1).choose k : ZMod p)

/-- After cancellation a putative second zero at 2 mod p gives a
relation involving only the residues in the certificate. -/
lemma reduce_zero (g : Good r p X Y) (hr : 2 ≤ r) {a : ℕ → ℤ}
    (h : Rec r a) (h0 : a 0 = 1) {t : ℕ} (hz : a (p+p*t+2) = 0) :
    ∑ k ∈ range (r-1), W p r k * (a (p-k) : ZMod p) =
      W p r (r-2) * (a (p-(r-1)) : ZMod p) := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hrp := g.rp
  have hs (k : ℕ) (hk : k ≤ p) : (a (p+p*t-k) : ZMod p) = (-1)^t * (a (p-k) : ZMod p) := by
    rw [show p+p*t-k = p-k+p*t by omega]
    exact OMA.R_mo_270785_R1.shift_cong r hr a h0 h p g.prime hrp
      (period_value g h h0) _ _
  have eq := congrArg (Int.cast : ℤ → ZMod p) (cancel h hr (by omega) hz)
  push_cast at eq
  apply mul_left_cancel₀ (show (-1:ZMod p)^t ≠ 0 by simp)
  rw [Finset.mul_sum]
  calc
    _ = ∑ k ∈ range (r-1), (weight r k : ZMod p) *
          ((p+p*t-1).choose k : ZMod p) * (a (p+p*t-k) : ZMod p) := by
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [previous_choose (by omega), hs _ (by omega), W]
      ring
    _ = _ := by
      rw [eq, previous_choose (by omega), hs _ (by omega), W]
      ring

lemma w_fac (g : Good r p X Y) (k : ℕ) (hk : k+1 < r) :
    W p r k * ((p-1-k).factorial : ZMod p) =
      -(r.factorial : ZMod p) * d X (k+1) := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hrp := g.rp
  have hw := congrArg (Int.cast : ℤ → ZMod p) (weight_eq (r:=r) (k:=k) (by omega))
  push_cast at hw
  have hx : (d X (k+1) : ZMod p) * ((k:ZMod p)+1) = (d X k : ZMod p) := by
    have e : (((k+1)*d X (k+1) : ℕ) : ZMod p) = (d X k : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff ..).2
        ((g.xrec k hk).trans (Nat.mod_eq_of_lt (g.xsmall k (by omega))).symm)
    push_cast at e
    rw [mul_comm, e]
  rw [W, mul_assoc, term g (by omega) (by omega), ZMod.wilsons_lemma,
    ← hw, ← hx]
  ring

lemma simple_term (g : Good r p X Y) {a : ℕ → ℤ} (h : Rec r a) (h0 : a 0 = 1)
    (k : ℕ) (hk : k+1 < r) :
    W p r k * (a (p-k) : ZMod p) =
      (r.factorial : ZMod p) *
      ((if k = 0 then (d (X*Y) (p-1) : ZMod p) else 0) +
       (k:ZMod p) * d X (k+1) * d Y (p-k)) := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hrp := g.rp
  by_cases hk0 : k = 0
  · subst k
    have hp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (period_value g h h0)
    push_cast at hp
    have ht : (d (X*Y) (p-1) : ZMod p) = ((p-1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff ..).2
        (g.endTerm.trans (Nat.mod_eq_of_lt (by omega)).symm)
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub] at ht
    have hp' : (a p : ZMod p) = -1 := by linear_combination hp
    simp [W, weight, hp', ht]
  · have hb : ((p-k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [if_neg hk0, zero_add, coeff_y g h h0 _ (by omega)]
    have eq : ((p-k).factorial : ZMod p) =
        -(k : ZMod p) * ((p-1-k).factorial : ZMod p) := by
      rw [← hb]
      conv_lhs => rw [show p-k = p-1-k+1 by omega, Nat.factorial_succ]
      rw [Nat.cast_mul, show p-1-k+1 = p-k by omega]
    rw [eq]
    linear_combination -(k : ZMod p) * (d Y (p-k) : ZMod p) * w_fac g k hk

end BellCertificate
namespace BellCertificate
open Finset
def Certified (r : ℕ) := ∃ p X Y : ℕ, valid r p X Y = true

theorem nonzero {r : ℕ} (hr : 2 ≤ r) (hc : Certified r) {a : ℕ → ℤ}
    (h0 : a 0 = 1) (h : Rec r a) {n : ℕ} (hn : 2 < n) : a n ≠ 0 := by
  obtain ⟨p, X, Y, ok⟩ := hc
  have g := valid_good ok
  have : Fact p.Prime := ⟨g.prime⟩
  have hrp := g.rp
  intro hz
  have hdiv := Nat.mod_add_div n p
  rw [force_two g hr h h0 hz] at hdiv
  obtain ⟨t, ht⟩ : ∃ t, n / p = t + 1 := by
    cases hh : n/p with
    | zero => rw [hh, mul_zero] at hdiv; omega
    | succ t => exact ⟨_,rfl⟩
  rw [ht, mul_add, mul_one] at hdiv
  have hn' : n = p+p*t+2 := by omega
  rw [hn'] at hz
  have he := reduce_zero g hr h h0 hz
  have left : ∑ k ∈ range (r-1), W p r k * (a (p-k) : ZMod p) =
      (r.factorial : ZMod p) *
      ((d (X*Y) (p-1) : ZMod p) +
        ∑ j ∈ range (r-1), (j:ZMod p)*d X (j+1)*d Y (p-j)) := by
    have e := Finset.sum_congr (s₁:=range (r-1)) rfl
      (fun k hk => simple_term g h h0 k (by simp only [mem_range] at hk; omega))
    rw [e, ← Finset.mul_sum, sum_add_distrib, sum_ite_eq']
    simp [show 0 < r-1 by omega]
  have right : W p r (r-2) * (a (p-(r-1)) : ZMod p) =
      -(r.factorial : ZMod p) * d X (r-1) * d Y (p-(r-1)) := by
    rw [coeff_y g h h0 _ (by omega), ← mul_assoc]
    have eq := w_fac g (r-2) (by omega)
    rw [show p-1-(r-2) = p-(r-1) by omega, show r-2+1 = r-1 by omega] at eq
    rw [eq]
  rw [left,right] at he
  have hf : (r.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, g.prime.dvd_factorial]
    omega
  apply g.simple
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  apply mul_left_cancel₀ hf
  rw [mul_zero]
  linear_combination he
end BellCertificate

namespace BellCertificate
def recip (p : ℕ) : ℕ → ℕ → ℕ
 | 0,x => x
 | i+1,x => recip p i ((i+1)*x % p) + x * B^(i+1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert5 : Certified 5 := by
  refine ⟨11, recip 11 4 6, 5558020338605148977408251410338015443921043228946849371199903332732449687863297, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert6 : Certified 6 := by
  refine ⟨7, recip 7 5 1, 182687711472010304606279705004109067772776939521, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert7 : Certified 7 := by
  refine ⟨11, recip 11 6 9, 5558020449033092994314058951246047452068423199950257050740100401428179407863809, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert8 : Certified 8 := by
  refine ⟨11, recip 11 7 6, 5558020393819123042741827312371021631336810859016637764744940776917917291773953, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert9 : Certified 9 := by
  refine ⟨11, recip 11 8 9, 7410693794009196782356707922771004707881028803862450900694715900394430470815745, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert10 : Certified 10 := by
  refine ⟨11, recip 11 9 1, 9263367221806255909133843682910011233533348558512699925326037244521040545054721, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert11 : Certified 11 := by
  refine ⟨13, recip 13 10 11, 91780693447049852628738380695669815106063342596682550214983697994807094153927117442943106940929, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert12 : Certified 12 := by
  refine ⟨13, recip 13 11 1, 100124392806115907638093934235394628053730157137138225097589329275362639957757744591470302593025, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert13 : Certified 13 := by
  refine ⟨19, recip 19 12 2, 762145710308123570493387577439795432260500724873077713965774504678135972934673074738718706287274479235125428987554268611051663547795112984577, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert14 : Certified 14 := by
  refine ⟨19, recip 19 13 6, 1524291397902534129833453389310710705048461942765127091792202660812934949558401844811540246014206190981403914501299565542387486206319612919809, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert15 : Certified 15 := by
  refine ⟨19, recip 19 14 14, 762145755735541638974574276652556550666617582440404639970379714932072175326044563719495236817325825909498145942543493215813039605744870096897, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert16 : Certified 16 := by
  refine ⟨19, recip 19 15 6, 762145733021831843197514967593470217547113596667884510634888008847487724671249990671575245865264553601262467302940534986695535994748020981761, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert17 : Certified 17 := by
  refine ⟨19, recip 19 16 17, 1524291363831967066943305063940257961911446590816303472273267184045241384646555454749416801086764730720148877271838298681620484220596112064513, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert18 : Certified 18 := by
  refine ⟨19, recip 19 17 1, 2286437005998957357807952825120230204525850434240368694650991051141279406819349795599100908280000075241590999127650462474454462657922353594369, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert19 : Certified 19 := by
  refine ⟨23, recip 23 18 22, 15458153086546058459132056908102825012418711205029906062305836537235246247122999042331872274895727518200221842683644547672692446270652963354993288411782756769201134470430721, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert20 : Certified 20 := by
  refine ⟨29, recip 29 19 3, 5648028148862423127297059538292674922578931662468605089004017252106774432134861263091074012706981667846294743968026299898885264292945034280632855723354653555617122176900741768254627574963079035092954896654762290838503425, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert21 : Certified 21 := by
  refine ⟨23, recip 23 20 21, 30916302487581939860876160202741774590948406082863385955195682842070676257566447534879293857874820567052081310036356360369654661470893284976028490590586960557128180696088577, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert22 : Certified 22 := by
  refine ⟨23, recip 23 21 1, 46374452579650973239657567766469723968144115401689125949824623847876752826724689233024068924202510878901935774162365069079114976115065235599000125284455283551916103955382273, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert23 : Certified 23 := by
  refine ⟨67, recip 67 22 10, 110813794527886586804512549893060295663305187565401143843669039890567144948909781165981928885702188857167781233849388641143170403968519238774726490499934013419126859068242073452261127143015421694411342500794545749700972721898753491692367508066519015642715520093937983526068234606483668807870795520283127733402002491832974982262500419541834345523669915531171162170889173044682499954781794344442998662454589227049899143580055635534986584584628134334109945897468850995577542457662175332518186098819250097677697709097615361, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert24 : Certified 24 := by
  refine ⟨43, recip 43 23 13, 1061170730563635989673859210590177218828161804991679231957825508567337483725542767909392488456824533543737163087989483861199748589843963511355970999835540850195545609625641025830494177188811899932486077655061450673700618198815138939423305326786634838528114306927599390277330119208274259718491646015543335413609117472057495279108097, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert25 : Certified 25 := by
  refine ⟨47, recip 47 24 45, 24751564715669234158212738366858968580187597835866735592916167785108648385255333026760441241364863631361478118979945791177701471092289555097964919577346226387122131628592972594008180636408175186584560501958374084406529913488441783428313354108859330164641650465014219088222416682212689377955060767200652483323612050975888831527588443415714975877753378415965110273, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert26 : Certified 26 := by
  refine ⟨73, recip 73 25 10, 1012215970335489172045717417574514158826175204566974768157937882297648837036121695891318758009649366909785546715254350852259811806923657508037697810573221401092221714791668858468309796880757162443654340785917994730500386488681272843109770102742067481510834681658449522039680972061670249176970255323832004100358458395376995104736824020960360648665399927921912579793740302150719697433732698356371070749674275227781044246913963763654679444176441279597716000102349896294798600194702258042875763289063234823107106863386411618468327448162140514687745761761426318303428609, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert27 : Certified 27 := by
  refine ⟨71, recip 71 26 52, 74919092772781787448355498016323839014928591420039769160360168202123982262945544448695702145000299193338985956658943778226044200190458600720911288025480333202701626535049474721518538436207361317503817188663663515290218201459444490476079990827226275758333330865278795067163409258937672780945682753543703827976964420977630892987468581948235615608954824701385870042872000839379062189409801832232145224043725965929717041063314099683444003232705823022030582725771244912790032051506739602218100108208050706515037096273691951570153137816310802885419991041, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert28 : Certified 28 := by
  refine ⟨67, recip 67 27 48, 225321376157608270133681178645399742049358756227364398926860294288093367816439592121870941204361836773567456904726897598590736985715770880202804607780392414263268051606496715025226955059726321541207929271494314085852267190869223567598716511867696464602504129322015492651768635292519925194233138297969570242758864006643576225911846208626695730593405440162395569256876463455171153709346104410744681429259302495372882809979086688612526162112062007812878506279463199738375544295957512796423041498313865158394694691551444993, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert29 : Certified 29 := by
  refine ⟨47, recip 47 28 3, 40893889350354510095847127717125416182236426747478157383343531810269914565287761484928555569312741666190193206820931210956031649091119277146032313186806356481444758540390492287860407732651044818479538020607316696262428553322859144268820995373150528404956612937079096907697518417286245781123687525341008599163544293186192173087333855729517622849895105591999725569, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert30 : Certified 30 := by
  refine ⟨53, recip 53 29 16, 4620106630913585185378868587954812540283862508869556182636507300669723208518282302907789763449466031692057360607739866072329781242720726892489892252522098630145132588216979060001424370306687013089591512994224226161631439286996709541422233868030566607906993069954901745534179108202619104244908737070544060772102431372127377602527176056441075368667401666714810937260232553420342728728392961862632157571153133569, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert31 : Certified 31 := by
  refine ⟨47, recip 47 30 6, 5380774990480136357402432522470209619315321122268666683314606280551618133454732426896760772544286369925632450327634424217787817550912097905792165942100186564529640697316395558432766103072785144261607240485679917175874978967271920864865953574994812962417021838089026846924567784625286175999184992935910738926965016294982567554560691708596077145980943333570117633, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert32 : Certified 32 := by
  refine ⟨47, recip 47 31 29, 13990015183715817570558320090497350073177090506430713749717862912800043431104449838208146664890805133996796616056586699151926594935195865490345957730972957314503164139009354851359458828336805306119217685827072854482833346665972771690265531560908906394059190058994885937135388337888606752669937977225304739493374352290476144290764065390381141783422772820087668737, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert33 : Certified 33 := by
  refine ⟨53, recip 53 32 32, 2162603088155561331244350818794599100326901293108511922122245870415083104730143097856399733556649545375270547849701012571250335153779190624295804125318373971714777535428209309171488011441621452651802821649700641301843369245663842606778391718066471340509493929053645273234490780812973256291519645463658435311019287549314504076886419925375204170821948388528252444106300916266670660122499585746314990706357174273, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert34 : Certified 34 := by
  refine ⟨53, recip 53 33 9, 5111607314856780487742183877330361842769804108735288914723367681641036389612642989967682595972341542178430431609317067304321696724028428739519055071868714207416322698273700048250924553830520198078255037984358607247430559630164042805990415645654716790897910780644849082403393291504626402257135891532332519617216132700734025974677546224802036385352296973604890448095300766780076569059571801052545967950865104897, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert35 : Certified 35 := by
  refine ⟨47, recip 47 34 28, 29056184756161222587723641976244369285301454315238408901324428925310712589672701310217343697074479959815803330889652418182380523472763070311976634187274906402436336916625107240276104885052723635685775391261691103883794394163321745566298959146456235202883010037314328191205409498439311108901756169287342001186570226267078435973801191753927606131192709946638598145, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert36 : Certified 36 := by
  refine ⟨47, recip 47 35 29, 18294634951596498019414581436105262889056256447454344359458138319513625061362429265614841805739365035350959302876983049572969966470652631626884603316793974336239873830929773911180817038674770471019395620578201098268613062393740076668595421930120269169712187074798412225309972472133448489750514995769777778408375316719931934364943275985842467542582237080703729665, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert37 : Certified 37 := by
  refine ⟨47, recip 47 36 23, 34436959008987254140616264589494538611028080355034744775663766252374837272368980591649960537926047340174364058070132445096911504619456948547201079401734334338473504333148547197016169486168699015633720686008456843804509359430987637692396967146922335307318510518743179673080988028299521331973113169623556017697954100277076721975271743261801298810703567289636093953, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert38 : Certified 38 := by
  refine ⟨47, recip 47 37 40, 37665424259850675090178951506752789832103710120511733884388871522731472333097238059314980855817911430773256351298684703700817251842023865564081205987998504629365789532551591431053768348258167060739554862428875261314668836602091358863206457492398697694083470199069835617206157350564826281749997661628202142497266274220955181199677636669394351396287365681021714433, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert39 : Certified 39 := by
  refine ⟨47, recip 47 38 6, 47350819210642995315856332663719821278160259102259726928348419696067592482235704486533270088678294840406446350602067369256876382923818041191617551260943924236772588727932765657566725977081252253886979586077611287636035576541519175575876845268616080678072556953938503070584782722991663040319200091518853478259627430417680932559685111492062982633755005932500156417, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert40 : Certified 40 := by
  refine ⟨47, recip 47 39 11, 37665424323994514342406659846928633927275542777780478928985507347823866691844050062526920410546336574993530412745322033433230678832357466546697060654425724577760400467282763566791081786634335801424931467583808263446494138066804024199070392667978308486960976621820395578868894010655658135974808939784220406395092595799998929496828688716058310943967520806745931777, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert41 : Certified 41 := by
  refine ⟨47, recip 47 40 32, 39817734175862935299152485781876991286477953118395312991031991184160301112019036197373231702878064672030832454423779515396941959167040092856136813301451773769004604901980655525319894579746775028660180181220225923666812761174852112752318307514232877180869262003258548995688056439139561840063675498561770028620124331365200210213051764456361821251960519400871690241, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert42 : Certified 42 := by
  refine ⟨47, recip 47 41 26, 40893889206030879185921387502641107732483806583266243259233575615183567349349182929042850349442668119237936607118648213171719332765658224711752270550275838289699390142911789587566388739750686708376240082796832511239755107461676509248105212576567544714288368066738207193200639032683332563947663933942705261175223243939480855891054226577414078501767282603879038977, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert43 : Certified 43 := by
  refine ⟨47, recip 47 42 23, 39817734240006771206018580646052432818187044702839152079548058311994788190586609439704506594100565182208650515434800934160954959546849479143237341170455061488187422888644441023879087495165741902559906762009243471821390869855939743695257047718906100188146032157427668241805204011402136352776690913281311798623721050375344572108279554938037217924912136979346358273, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert44 : Certified 44 := by
  refine ⟨47, recip 47 43 6, 39817734207934854447357584824567243430185188536825695260000513530197186168575806444397184981455998250759558317244266076808791858501437580699378150592012877111784056323719583790986150209877279679682987288432583274018338787098235291377378778762689503303122338251214748370883519200322304592453447098460650525427180637103137675288800076550405525835573492238574944257, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert45 : Certified 45 := by
  refine ⟨47, recip 47 44 45, 40893889157923005242701893750894073328781467784762139622148296005007810160947242286550797442726755476385473142158918933635729260959762959727217529533602366279757901030850398018405626515919372118528591129826872334521690553619632780137347859540139442658687174048545038821202330261695511175057267569347157263359574800912397915721753333803662177315499864277718663169, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert46 : Certified 46 := by
  refine ⟨47, recip 47 45 1, 41970044123947114656331104856897363046505213081352682742256623306032856454149851387763140226304008362215871324598416532872515818915439001041279505151272911113799119997828897448460919009451875563772745321353063367411149658948897815712966145400516815570233123034528753444871991423431930011357095117627010255519323970459039875902517553566494609467744458724033429505, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert47 : Certified 47 := by
  refine ⟨67, recip 67 46 45, 121895172290891809944576215398282415528302557514650568328512204172647626961824227137229760159997227680817116235371536298705913097373955138671239249864867889915899003566737725767157531528274932390479312215579844978074230854156267872355861182280020374316731364952692957757360440273183756635706457208902673701580407772321381759404614910561349604161726979780198014962074551083693864678153139340835289089734654792034462959870679474613393398088351099570611622597345741144800553805399308310931657702292607057755211492174594049, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert48 : Certified 48 := by
  refine ⟨67, recip 67 47 48, 73875861257253293147586768199077784174374700935516040305031160885628453161130752484269393182065812104277147198759974590368485770688064762483032228272536967092585101946594254095073348969927332181187704289728946789359246755664779579107772294876152845089949060946952732866664754610546483984044070858722734554547975789160638026070677568037791875411653512961394126088124305734626621878596373917966811473379627506213953137325168626879409235904720261073379251613580067514655783631491509517026872206777263506929891764741341185, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert49 : Certified 49 := by
  refine ⟨53, recip 53 48 29, 2850704098115382673036221596915573143867601737973133660551484680854375442526734752860847600368918773940347319538146235224295866354239396424327648917528479048571427424045402595993913834109937128199560114782476569310130423432102860443269433295691308109287093054712812241371123906163699016070106195602226167761808921166220208224106956945274620692206332547582575951185823767449211986836498602350561546852550836225, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert50 : Certified 50 := by
  refine ⟨53, recip 53 49 6, 2850704095185810244591004711354488621879263233670697504694363977344255282995890685209710352511553084822229877897333729532565725197507018338224169386112498512407931465611618673636809179749457322522024906472981740200519666437965367196805731755479494147138550988511272929227351889035162890737473849557447625878993319965503426926050829806183252997393626309448711047085015589493749616287164480155371783887412789249, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert51 : Certified 51 := by
  refine ⟨53, recip 53 50 51, 2949004234025150140302815903793798831014861035096746663056086465549062142166494169715607475226200096485780489544316501516359703120195467687124458768726520078427472694737043421478431402876437391596851685670691794892547977353754292710605064332669057975798050037655927901599594189712180180173833840096113713938021889554827922976322825645285842701597064886270548136237266050634906050735642665783881626855281786881, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert52 : Certified 52 := by
  refine ⟨53, recip 53 51 1, 3047304374329276272064251356918485164602309691686260614824443757888793596987106791920700671429636848405353791719532655236672924168698430130792116641852582991564183320988764723106470002058279590089369077132638530180849461487040747809862066097300116338339963823278818977370801428481537086167507421782345370775440998394214956806805701383694666205389533964226618073617582738322777501666465880093300363012264165377, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert53 : Certified 53 := by
  refine ⟨67, recip 67 52 42, 3693793266517360675257468443491072823801048042388050073539251358251361025024112098482321533237351870651528443634049003694328470813470278269002955348214413264596251548822962122034129041425156684723072705035624701585416596751115356028100802501876255652319968763522573192694160350173224757232275043072404582929638077513666964399945626098002805489294253142100937494922743618612388979533748322652399202215528404346545062586830197092921927899591511282871884797387446935741607694550250781229068363698028238608432446400626689, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert54 : Certified 54 := by
  refine ⟨67, recip 67 53 64, 92344828415467109993458477221897678195894642915442670084000833222126193414519410529862994045051118956597087710916953401918972604120714183898238977394712431842288108284058977560834771006693014776094950335133581705451062472513369809074804399191763740357210115116406200674290570412739893101857956962200100344858765880873025531903619084025811057696863747285123043956035605647506132498219642675645834257671270857750373532346113061340676610603309684964198524202762178000245035561923550208940854864072647169611662459293138945, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert55 : Certified 55 := by
  refine ⟨67, recip 67 54 26, 225321378799614920907654481774334243483472091151957750341468760156101370296655161121992545614656013048915145349158111933161951740198085360440277912255106937798648326235341726235203716292783208356567636667669464612602430133483534990849296125082116442310929503982363658727333382297394003052448343788784693113747172969959102067664186807399459008580034007558494218715962465752168092094697681865057080129693036791269527650047852042367605507101877706164752502877358963902376048340270526849601217180977248048458672069471633409, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert56 : Certified 56 := by
  refine ⟨67, recip 67 55 9, 18468967653590095135614995599265472537382628412504140146425991958801679290134213583147917726325858236037050468551012546273570781901436858145214335239584083117716060154037770411507990170639990590909874164319812807907701316878717727811641932005436753532483972523882469763989149707941724263766769211165512051744090246730556481288953694795557822087672072134495820477147945462623978249578942162522859665513345910607485327983440849390154130849853142063564331499126458585438024002868138325522683916646864750497653935508029441, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert57 : Certified 57 := by
  refine ⟨67, recip 67 56 54, 22162761745734504548490112086066073692824185594248676588430338372468124488950430376220529610062552647413058441483030023156408228561805858666044916067306816099609036490996390291834420062265883161562564108318858482882310983300507658296063621193160576528062510563510471121754190250866474286023341115716631503688148389497241734965135061170739427159580090314469829233241170808899087946375315721846620574662061180679477178909400065866406208574911508578827314507120710019467747197666429212344017396773676245162138475855609857, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert58 : Certified 58 := by
  refine ⟨67, recip 67 57 8, 206852413788031555283948212713439020689145557324709557482808654402346231881932485051799666441857804155661892988374546649593197961164770590932361007811879694272949084093576343490375492447003237411309127170821832172210332611053090709091183246045199921890012261058173292159229248777276531833655657523883617728531084260042318525912774225694725076647926825215411128458243259868365468989641428794979041078609613898696244524797662282489012386363366963058622977047774959836289580080815561249448971017037309712048448937639542785, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert59 : Certified 59 := by
  refine ⟨67, recip 67 58 14, 240096550985015381321545716369587208329594808892190319629864516753130403540734230999212463020642557526110814333556764530642825991865820523961731075632387996537999052485789386796411736613820558482641033530856057551532808677009418178872533250333190425779524210061530932358624652974907618396402276777197943310579811288978372310675202573622157409473248722342110630662669503719244024745721427973826481726187936430584218697980332582363752811108411643792409194338111452508551274374157023111374195236263407844452073410729607169, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert60 : Certified 60 := by
  refine ⟨67, recip 67 59 15, 206852412907362649274183725132954341428933281919613838149044367479807671555072345941398582289854313024596128773668864905800521545969591174177308558443873118611408556539234902705247110033360273341327384118473305610418925636666897675360839469374646334672038417244364026877935021505071452066953039926015653571076252022285578769213275200901794771544637695184503485893308242499351614719666776788199067076215311547589230188819489462987996332736221309135004553481916432052419625597410752091246045698178428735311469239357931521, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert61 : Certified 61 := by
  refine ⟨67, recip 67 60 17, 214239998724853846968218214474565924676632476001087622359669608634000012811958247567847072785861084937954989057043650256255118768376038061381435022203503824236538926236290320833322012643838172061593235335435756720207016132440257728818302946234710847440767729440432956337699161500721521038274976427499170606660925072715064118007846407502530089931288086770337493175845119951632871200477115107966257181024818995560756062581500634526636759006720730984319006373703937513933770361626377631243882861443514369295580849227431937, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert62 : Certified 62 := by
  refine ⟨67, recip 67 61 53, 217933791991371190419552976659555750013628371211849863212260613304714909257571517942480276389499188346549398013310205662505146443241377325710343473064421772123603101167432115549816212368749055672369721585431349163628280874833046615644016236913765349086894748620185775640092042858047573534727416498075793010078470384446242780896596509113051844155058747290824194873187491858791746789183379672266210740393230772446860423111335071275273285951723924115027330069438097738116664084739043167323724177484730120493719349553528833, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert63 : Certified 63 := by
  refine ⟨67, recip 67 62 43, 214239998945021074290846535950567452174030660548016591617209314979274340150928341540675718551860481888228087542366300942013671340851500690722382851035689056824580494900087384080783964730573395564417369457936412326652523712750890738432849303644095874918523283910148598111691799115078347763069463245371724413986542238127500849538968030657001115543296748691536807517955686289349789909713987297175305856347818706410732363203179250391147706837930668569616997115130568665993513636338511383420525005297702021358825131189731329, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert64 : Certified 64 := by
  refine ⟨67, recip 67 63 6, 214239998834937464730466689572880819066024406357243884729322467566352869384406744950182120727640880864470324485268570973355106994947977976567832890719869279575016448917577801354120605371993170774088305974598884563295196495274038406676691884520624519097380922577660595422318811182624446302445706100880253749656162303625021976222185770189000397676877982142450281163956316475346346504820864559232367418237653200423052873357682926162692298731364332529947025295230126781716324119892842041740370993998774107023393213342810113, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert65 : Certified 65 := by
  refine ⟨67, recip 67 64 65, 217933791826245780179917222020812363577843404177969415574533716978528106173733894224810245283259691109441822382856286901917351226420532260701852763959844923385581439900528001632609649141264981592363638182982570091115772748413991831377965903733472844623031320654716978468535156212319646839135059327866522308702590184811166561039865588452600331262573180653111760946423147664841681258998824706934121175217062384702868270275256585619036327607496587901819790919206057606497013213512733535262028102373244182501417317694439425, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert66 : Certified 66 := by
  refine ⟨67, recip 67 65 1, 221627584872595901229744495309227711964145337461615810102467930199690084582796677961419185616194301737125962051345379860034036405018717796740025507946861434808158331764066671767162269468063087697027756597971070371701353049090501688870441059840475064737066050703697816218393001563907427044402623106406215740798477405614313466194049764086698678203892264278548594778048579298317585159391268538824655595962951370308019551363828596181010911665945505025691772680590926859811811501929876974773166414171725604654620160777256961, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert67 : Certified 67 := by
  refine ⟨97, recip 97 66 74, 281871041742282427740910402367234532648676107491257638385411120491692005655859619638953914251219976863383637972139187819747393614266136596665903782235857428780549575652831952186004054633406330562156677252336907226244515885661439221258450521623671157215030354989302871166712027299382833329895562255871006713712074889984749999968428158690662507827341305876799848181029149739064415802114617623953197734995683842691517497427602463299864437355799885960694503492925948456363224852374320563176356159457448764418771544295170388965320431740483288083235347893749282453049262428098760144365771950252624289969443025916415440612327815167527342068793399353323231856857922656274566896444998722687132265069065266021872762621461701848546922264621869411223758492154200065, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert68 : Certified 68 := by
  refine ⟨107, recip 107 67 18, 739804553141020201368860408548992027352479900809971076953059617284671563282808152769196027823794802198586299986160401403751651700318362850401278349067548195202967099197465071127116907160027064559075396286669740527348592261585524149484559757748433165118302780269423656726003143139101324988943138584109643836105938973934103486462583659493005890466810811319902088659121086619335029881254718399694588257296990632328220651754780396894382842211535589871120660076452000903258542879574939263123473059779190127921780089292478328042137798781645505976232409619951133946921212353380237605931918070342721449326904134372309700998446033377887293481696624226007355579252199369148129707279739275891004885626636338756599995616542848799160057640555439572845427856542393795479511000572770034777153536657736984624643829816746038191376181267147996004353, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert69 : Certified 69 := by
  refine ⟨97, recip 97 68 40, 23489261616421703545725934101391791795811460337936115269430478898942449047846145706812833790276120187785714295758301878240120539753121402739175191057625033181723109091354370058507612112345112422715330655946538408521417909486234830506534321692488163750334796399814520386134097498106895791544475210472792390979730407344814654939919658127578062704998333630471974551463924979462527287218850222778458483399936387252118453372715289947575606856018738970724068382581918162235353901250864563165861097603864354455719080913417202782110657414318667208850812241617883785866641913167502484081079133423663678163925512468179840071044606139404964430051738420098885677491833024769665328774427213866240549141705131666854614664573229148292602489963740819230069557519450113, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert70 : Certified 70 := by
  refine ⟨107, recip 107 69 39, 3176807599572088793787973385788386536311320366643737588609947857412469882255873117844825720780594681496898083638370492735389643609298004057645569516808045884594900969926434958314685922267170128513847728834964906304023014850302029716188367326735606081971992478528365490848009719791112863684532028239906378111650563785233415159740069738324402260948898955316197618778668188261516059900747240513226385162095974367113169272019092105867239142962463344917681799719045486910805155023240116969446054085245977542770191006831127700801576875191201350960295340762779534459050030325189357971155243195169171363582172814016798932821786726601523186429867639816873138862456096741609437300240145374042150378775586487341643383303832279362266363734805334767789852927667862816518752477187523438312407943337292345983003668651626912735898950602297041747969, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert71 : Certified 71 := by
  refine ⟨97, recip 97 70 95, 46978517632569307603428672626547824258961776155117302467439499438442275750265524521777411416713900584266479989225427170522071168583461962906082109050425628645899840315862288607251917285191859632840242898550612621914755231728573327364172370416092095787983224591515332615545252562277699918478339397815965880659110196820486367403368885348290014585296368960118965272908118228569491216297798204151076758669661903141566784601505455398129346708773631847823219989531319998462559027925865816468475506697471285398754647668195488395080268196301633493791779690525161321546451261016302041672963668337378328550554952581250690279725383400682539005587351892460131962999329868112980638760517178369677310441346099097013855166898380051244678720402734984324410428880846849, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert72 : Certified 72 := by
  refine ⟨97, recip 97 71 15, 1150973328480654419016769046226595327768600712984575316666511246123637579276726192917766296433008499562363551652046636453776341421153636390179614486405851592324627394825217541329300812027959255618530069297957722568159338797198628543386833014997569686405313968323965503908458232234901408127697807064141412911795627314358491743314584890303555826348640125050112398349860974138829667091460740037602979703584917545783684849760072145594360730789196046275518194064124882637104059269225022735777246486222184165546899999534376863689437768185836233618420612004987675000247390622602985758656740362056571780232807048601893873994507494323598253394158787801091863274644471780659974768561221721853448729703142989409513488702234405078891973892301531466940299509816623105, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert73 : Certified 73 := by
  refine ⟨97, recip 97 72 77, 1268419588960433876054319289372228458933925232020501765851970649919810110297294960933197949785582363955176857283087848737793206172503312384465156821067048948519720271375825813383739760412491241977581571135013734872679568599719482525254850554381189041870069448165217457301956966758679020608818849198527072787394810479481132468706270414941135605733916378074230825092254954710122059277185120945483592926342743703905726976623387958449210515144908435147296261827002725482341772947744742997552185430792905633472318873320944964196600124907414667052225769890222659917881637072187393313161232509331878558391203226582928124275827232362237894112936475530147641720776882736082201949631108712820876353234054754557657727116083894396305976154768905355287200253154951169, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert74 : Certified 74 := by
  refine ⟨97, recip 97 73 17, 70467783449196798303362613249958770711000168954360390093231715689504785555264709650630135881577450309492980915214366175047373842232854655196922799694787139069695925605662153521203057861119278779682522373820142887802731086401857410225733812379876607142820246343384875888716556459369509868497464035902944510945880788364527415065858886773195731565619494135263004332085505556822252316694314722979816228217566553669949647405100472085040695768357526842827321073653037073444428820551149960325633420829243770902928338178272988350606470611609490197905312873945715277940735421233656487258588520324714966133623580017448760155323389361729979759747269993962428542510554435502869267583273648637957797254647338833672478750624907654958286166729170962716782432979255297, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert75 : Certified 75 := by
  refine ⟨97, recip 97 74 33, 1150973355431972693838623914251582277406558077558255570277128702128786867453718885353404091631505149692270520645677658080891975862188493889517092296152190920847567335872280590981173303218466684195495520275197209921447628305601024990620407963549694244563724682864306580865066310361468161533774995209349837162544595777168321223744542659729131354601179596858157472283247374561109899060988702553020921194070919988751802694768956212165564153420658993562953845448114116788730162866337105532704528647126275772423841298459184938106871830035778500128650088331609489166939155238002877116626603749503709760334659357496306181134463464383606657380935548848022863245164862177783533749642902699373253584166135129179415494376177680342064714948099041876160900234525802497, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert76 : Certified 76 := by
  refine ⟨97, recip 97 75 47, 1244930342394748556381408905335059747687744248786663827323301066434049234246851564904743823511467041786330618399928090466767192048181656767168928643843622140898422470428972063751054093014870791691388247889978363763893465185457229540534868839131413248392449849655018169160623023470713466273953715062657283937712951643986789200128926299834490185987661255941738339817876150220386551380312211142706382485275565580206673855763658680415757203814403082198808313906838132983506795127282105983962380857247926284617928671120878130494878446227871334273425431865481340147191598958678734471528113481064420953696917948113186061799262971423373476374519852502684621739056827139149547982965614458584674500420658083430463998455819458099191647598646769185392942588624896001, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert77 : Certified 77 := by
  refine ⟨97, recip 97 76 7, 1080505596833991983502141812210098838433230699970980682015515045217326515996842668758082695485253349946001055667353183569805629866756639108687714595735394360938391486482702303564638792830215593150679830716686753089772524460187714495267407737350591125416121269472162963872800080923157028625599088524163311573916270368252118454549705465901948557555962259108192321308789484333391371745634922031648941324387459927807900242609946448979440930156856988688219749205301856405200518188922197695066339754365117540800411735324309638595314857654888945189321987867349820894383328985369369098328762195176242376366258204647465979232999335087747684669575499602787073426032662034682268679829962355513426592165150727936206201562519853606042889518362479912566144044437078017, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert78 : Certified 78 := by
  refine ⟨97, recip 97 77 53, 1268419611011512228417701228199125190668829238185200991468302957513368238393360090308324931433058703567376304227313532969334348563200385620272048648311771329681861618877585490193372293412495421658749884486163323652075088987729839419963435284379920145565120406192493519286604932765750614819539831689915043175520576976048308868334982800966994977648588820596845617309106776328543449827363896931135726446586118424187672513045411067358306766905474626166845435682494686757731043224441123503046381526375371193101236876799034833031706124600692885055565915877209961513579843788548433065605728587628542743102015741472098567197414409573748789681300172209174471246888894137641881545269408439735721194612837635207527026057242225961473302691184459734209415793373872129, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert79 : Certified 79 := by
  refine ⟨97, recip 97 78 84, 1385865848390162080586709267745730038611559501610768510972126959831836553043622741101831883071278967937660700687801479622514157122040239952591592190542247703243518614011411810149012088749691579485419948514133729890746654544105229291118305253008003441899646770140844064754126370339707235834890584621358837734411128724480463608092636979431491403720460851961718185328258403536367563058481480541742703266381774831525732807699442017158680313478494425292714235354908476022972268085557189457436959827555520854990025488515737991130335662258284990636337653230635577785241701938832904649350450384726227306290387921921271125447615783586874833226499825628194251168171275833610253745096928804549811046791482318827875123335917937912435658323671778019513929384090140673, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert80 : Certified 80 := by
  refine ⟨97, recip 97 79 60, 258381782225963641242780032869429943509989257364789385947560170001406742243428666051133390935447631183828078060272903239576677824585054886826508904439675808515883507283464736119345728575543267686550545172236904207075643575728730289146666697945026676894318387348249662985868034414325568921439541860400968615009730921119116298639821268757312619093231547780832336840457344575266691207759808267735523270195596835521299275856164081727096625645072621196351802989697899968181617971476303193608102546449662902044717086870465913467849116386173188368254918559980523600234198596555439926643839093757379876492325179347624931344231179294498472628833226856481018461888431192205086133704087495012538278856624171171438722385872437926822143389846844988478340477122248705, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert81 : Certified 81 := by
  refine ⟨107, recip 107 80 40, 261107478014782756101038848234818552618970885229411273008335700304869522006118029225089278709375337890603344363820814324977256082447978043182504964254355705913152897623116274122897075452169440339045224879350834538455188752578632488690377180957724828375262153410986333984115571356626361170603290679539433851501435132217735284199560795304200234611815535517413063290415773050849299571882963515548302211261329163323023626820657529891263104076770108203922733398513941499125378914909149017400040829237775105093979585382456515097093711547161693391742140581037900127263677302697990736205748144737221861016844024754999148871307032716583085647432480278352867167866602344892014885379752163867406811131711140369831846602730285544659121778208493067716141189690166958983086471116981074988866671012950220028526957984307995633045785070950747734017, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert82 : Certified 82 := by
  refine ⟨107, recip 107 81 89, 3786058363449491225491529342167958033422247174944036875891789269215770248965709498624498623140530555246564775425762476536070853611299857867705411053788503728559761507256179081441792260500152312418811402577977153319723544012050563467536685328817756353757405258264683438628469789961308032228914171255170386391999144877719977102739661534512054954032526319478608150307479939780377600609930671422767829366820325327862280561480630467108749330465330245501117559946107941234930252491704532402361205100080973930293898270359787935769740469751768363334512530498904783485867122163592190353981424051530750781199685379093333348026754142175840397771220687130247026743039142752106606627259117838075979823258245501391111606872585696879147723246092059387930533076004581785673672137940813216597398115138000200140017417750538566760104117094233321504769, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert83 : Certified 83 := by
  refine ⟨107, recip 107 82 5, 2785146434751542824367927947719929330285388517758433854298635198823557950283389471499376557727469829124563344498518127723653948265358891435684089330192574810126717838650648377431683525666907049543485573588497282089452542722904395847970738334941628412986127177420013709997152252369924243401680306378274861824402241513400940262413819159398618550857574493576999166416540741174617455020030762122860078380004250948998617883572732336658079226290691674733187538824051624133939179560682772075683152401136553778234204547734962525686538525627386591378466807877612622653670475187034772399033316155672996721658376698606456118988068585844080663643287164342760519413667327120884853261821007487422510627421072177152817617686940728152672023462291619672394405998647002503245202973337329781902105340568608318428089449776465482037280231173087926681601, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert84 : Certified 84 := by
  refine ⟨97, recip 97 83 70, 1949607876922038195100578104256239046936906096772866374476176825214456331581767911357116508901738145473598801991720258575346722443335319150074557885173329952004889020048732624519378450911352817304959971205590586826342549358106472788105977908620829343996098593114611792613049466724041831582479389102459537653110204614532178290402970662908001146720810333891908647827344781337644737502289078585147546735665223572727526611985780503931950559724093862985888956502019148466606352055143426090185230809962743201541329889607757931294420478365229275208257249959314180544990179528125586652498550764622797064521823165257194357599404551732191076632957746274962589709753798158837117831482355342599622105187310238755778607721476112966167447132341442350865158306812395521, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert85 : Certified 85 := by
  refine ⟨97, recip 97 84 17, 751656057760133426553901317519109826640377923279652961862308544157726048359265080125449773731897365034997232753145038527159530764597038566221900695939705958430318711394697371099212429126695566496562086208824820010784605632519755803768732547821776515968479341008856850266161620559330319071479901892816633116848698754144614354560277570979062695608839832775451182080104438379144562429868585748199159620829564596349833702467998089985292388432541889673075177701234498495978050566593442574352966882740144599523880137930636050894421697280017378464443503522196915857054629305375671217073641876836844959509620003389252743061755258384465039172498524453316521738611055600966626020507606975199392074095472154093111932926445100472252393712226614840515144075463098369, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert86 : Certified 86 := by
  refine ⟨97, recip 97 85 39, 1338887362259133748749463007427337692489980116782871488141675618691067629432239554090765395247746172673594790542772208876660324462982256327933925993884386560683910291898209490678585802954112495051633222776435522795069575344810526461829335246470957238590739617137684404503025149775022075784761822929723243614763371266788504545384936923147780213626398128021944064263172436117422486788379163282855092951630825473628966251504638062592324421557160344155255163184527801837142992087224753986060357347115394782265233524549211925615009002033064624532141048614876274051977178178465453580154445685086338042886894600179266027236129142343163578796275535914694454208643349437315988134981687395116399259470187264587822071128709871662830839755715853005661150479957098497, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert87 : Certified 87 := by
  refine ⟨107, recip 107 86 25, 4525862851743768514287162788580266519025646751556603607922885194517768785697130237924543162330797559354298420080864870922810573433173711234385345762422399034439778911109252794701817555617708792782711673100540413327636409162793634008625804468759917029536374454581102073754557569874510609984618291441610041148788727951629764603897384459180411530404228171484946207906822395180857289306873505926427255397483827104087825832492091926869085446418210831117810730798319206917344706114959328285281576666714862624935658017000004617426385933887087374369904470128093394120447914045567964384467939901890814647375972145496453810959501868569723591990151100757520733072485024700928235825047232146220369268226303435307811697043851495321649846441940948876512863927274008562260685279848028117945022066218021771345536165091500575815592774301610357555201, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert88 : Certified 88 := by
  refine ⟨97, recip 97 87 3, 798634565592223228258389763721319146609363251598964134537080849758698379387624209432635191477819553160027159834335435728114322564444827856812352772770647541641786944361460609066153920294219134345391694915016817963394600512804062414545150610280060399005650731284825114193074576803759621777476345872730762168021223568892853880766064305583115590023976516718250075053497220480996091746014293457024840371017015745751894319724013201469802790206441051500941156146590041372935499182488778589218013872679760489640875993067493945299691637574840840415946696883465273717846675254228843180385798985644354843609817017707969892650787012517624006969156510416784366529178710305192032147311421845162893128309139684697503848710442349731915276358942614330014038332121546753, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert89 : Certified 89 := by
  refine ⟨97, recip 97 88 32, 1010037816884966675363242392013748395303211756364377606579362020901236155720763724831334482969964440377256089642418617435789908507462495816207174007116001066608614257440163876841646144645862409946535011553622110842289515231371371532618125402862333396173352924890804923339743443899848848280770318728626640248871830982129622773954529495378735565157765247390079401671600317467829381850242386909848849892440924732927810337134740666626776583241677224461099232393962116751459501445194489050458769936791798477859993369630714833475335031846329485137533745044273836128923276806262591311636222388945108047605336442602646712642063428215840095772208804301526767455019466347037267051840718301252207944710100368357885025392214223328773567861722314370762220597848047617, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert90 : Certified 90 := by
  refine ⟨97, recip 97 89 93, 798634583443096560169803944895263171489031107223189649925911844889631441177094245225077088821665553656607113556109171710274361715825021148098673667443212118329032644771804655690943257616399794895242910889639029303018340532982809023649731647002770523695132019782012887050129617421905692222484547721482968946590809074299641169864676411319626598965491349506180501986663225888362877534854287239172174050257074378820553935620620320709771225172674079104809826653962004490186868707707230569954820498753870520275445849064533913585259487992258387467890545932494509034891770910525516360821518557035165781763273876977317106662442405694215629954362477491529676378324040594261091569637368886715038266812773382031835156930857473735224575645299855698461610145277280257, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert91 : Certified 91 := by
  refine ⟨97, recip 97 90 56, 845613084624860994234133494151290978082813166000599645046247654839139603677464677858898421516152277456816636861984964746969528179671456765569767630818499850322617972961963334109971653108706327436081040773619390770651018042613802972376023449020416463025569116804703895638150783893787154442306764292609512201774520423351386314146411798609374365823068887233711833917925559623908151061396911676617324214180176892060788455171158152369296660471106333895174033469343513964904567618927164352586389439414114623293074943624499441448340794692836507284579213639685789810208237413015855052692378098024028510908463473377862213957142612833288600517926855668810297919279370671566000660447416063584936422478457427651269263368123720959952550020018054118772737426717671425, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert92 : Certified 92 := by
  refine ⟨97, recip 97 91 23, 869102337490854559130636933569994792638266076593605035596358336100126842314547340459481667635739301639077469672290516590570942293906892245058525158467344960680421742672808897756782556940956313202459429161685935819577795071504542570015835725257060763369141922668950590730899655849470800143172439671820212277090047347582086506152155086629136780401629384487823300797878119562718280645730667174554683367189523898640776021016859404233714668216381277161223630624058449240863470153161878554532519779912067984064560117782689830188767256028926010347539963577179944848162300845824268758869299974295858176011826471706996927467097797942523723677701794767265400755645085146573305604789469562213323500011961224997143347850575024241328999607530441089064322867472105473, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert93 : Certified 93 := by
  refine ⟨97, recip 97 92 73, 845613086024929515194395686484013647887683295316946082345243051404550523601625172201125771336611503331693777328252418873866017955908467455036578378435992436098647513342922287539990903526464194086249796258257459528978552564731540265271349207703062674351647710759529287396371226212208329611164862348085926901066613942909275524577595177815049982398862254786920547080969799582318589343751700090730317415602531234452717303765931617246036983342978301722302559515120300501092972629669330468774282363022206036181177651048384733789937834296138403151803617079698333360546467936374743752713795681515234516658164165368677099520781813114166079665943180203697588947724215080358186662561747809252820973544699551453874553727891592461654388346956166732179510549196832769, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert94 : Certified 94 := by
  refine ⟨97, recip 97 93 6, 845613085324895280792575002598253116854165624104245604785797297772380838597616127132386101581213308949022185917692673960448490844457422963714690496265089146615363082470556096466122392377208039833456460801749300864297223506676091676233315734967265151118912349510556719281675089698126539986527016636193994134807977940611314994653963664312055936464061325647454450115353213738145849184878342369574047897118319623908207719158971134810692708119930813520161002113025172874998326408845827002566777848500278734548031650301560254111548025517353111186713811277083126948708435607467275933035459847609198948583952097545195724388830212221177066015322445030087492344487183944400352974324995144432645492835674690141178931186104804494220102912066421706500512103637450753, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert95 : Certified 95 := by
  refine ⟨97, recip 97 94 95, 869102336440803233606213250105101175273670539814881553283736688480309279827760087706896066927549444841339596960327288261517831338170457840768618083070632329187728594508043224400421349855664904618085052769108561321845369108586464315807952906926346389971936434617226658994999564150524756105093186085547991430959836700951321453466856959822780090674408359314392638183133670544060434463144555376505699118677945853738250221393535088690253739895580374662383699730486287107179005639904451010688996870651871620976162921520864166819708779639195863449410868642795110199502562870714860914647423212467726468367314491350327285408285151356463891231495353211074240285620563829759602291517522514828163779330900966144454983121456496439313701289027905913670140089455345665, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert96 : Certified 96 := by
  refine ⟨97, recip 97 95 1, 892591587906728308836423401290875331827904074299835220599769428466698759921406194490379362287090622612196000569672666871537158081379933951121862290006181093966771972215308009534591625885576850357622160838559910083128603435635059039556071599122734763041811114451214287083851123800663164192017039058256712370008123257301800632403267454736708192934421414149757322568370557326749574928176267275382710924452077722855106893464987833765158878150295626064469109404664822069034604742287362409265499228258261620441254548157473707538642309156752802105680892111316157071475657967080513523892788466611181447859352321712361826666454029356352537153330123315916085890780049195901321211260898007811116908754672857578978558998259140032205176156514916934808948378173440001, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert97 : Certified 97 := by
  refine ⟨107, recip 107 96 105, 391661271817670672626959422686483631729253270551589735827312029038260948347728110057174237252749087314903017649560977371462458536176890347883286416281145417935196023506010954479024680873050781743765274587017086094941044505074495259137050518450039727244050837614055489996699882028368644945020119284479811432644789586783826597038487030832869671303814869590617555048053048351759114472579011080601000068530530407597185973785591355336058268767652785458719533675867692319725215970529707257100180141625233520494009165836707999119744206308242135024242469851498983141102490209969134934431155738835596692272820420527771401631536494504464925725373959443276439230584950067277062888291411414138969091865749848176850584483484871290400914644940374819481609455042572530987236158697759858914915549717315151470512077809242583056600989479811613196289, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert98 : Certified 98 := by
  refine ⟨107, recip 107 97 43, 2567556826616140811736021175599945357438874067013868825968780382899765594475043182443943546301318953355294115444418853425653060519084097518150447808984481078111015438742195473453028277430696714897800913132778484551912733654907849464565522357774473258473436258478408193446179479598449516881432626679769925691103168559515569577968737348961918739991337953791470022727625870307276457736778272246076792694295562116707932782104523500849765902244992316225562964304713465505481613030231019060171425125972741592974120565606284341239026867123876480904634553174216283642007782097076536971295503024413810962215183060265476801728898889131403604458351563015764169005512003747071683585849437733697033989156632207877699556038463823261604323676154670987253419511307927927649208920862978823113324552072619368685471855225375788496328147406645622734849, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert99 : Certified 99 := by
  refine ⟨107, recip 107 98 19, 2959218075737451753883591589916978294105501864239037178414368787203643766812969254929043196449915928331918512774718836947921734304543565051360657845715952351301435779428119445621971981808492899317003354358267989556645823628533958287720780711514822694322320562334063593587604730891761820799348995272854890537359351133991961010860467602467241659950186872265703463361887825019879829859984059299554745808220222479963531834494427103470113379951833488386865317332760631245783352086151013710161522399526577834962492063314013924788347175643412738425213002577464168813285886611304665785389310348631967664272262251596488978471526937027518040691763669849658228322800273725810632898047346709347783876952814851799910653090399765675209939351923944092397471674683780376519533908911482183830851528582341232203589279431377980305943339612238514225153, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert100 : Certified 100 := by
  refine ⟨137, recip 137 99 38, 3597559952260861733727485384168445708408973901761016007389231050323301152173754186377590593355171213021685678061705226834265058531085540494996438159692318503864451973681960205419268373698498627026856848155185965901760096051078650914543141288193382685310466492027681721442506466978967565466660261648295145257130413353453237740350963691388222500856310022481284909303721308226868501161724278743859727436846896467079030840080128501321213276430501925346010748330760820561253213847522658762574306959674954325012216404232118915057553546279329828872841614795701056570730620665969063486107545090782891135370679153687290629042979845261584535061082030306469768674072229900825588472533323943054279084070768251868122882314040317435444740815621409900150870207031807124183557591887647866774197205242113656264797953407292719248828268342512169618251756245875785919574393024516213504980525781596557472337297948256034506040341151273036448340719301728571094851814394040468822460711626565491254670256378544223573555091853742803049331643592946103987088816622346062273434688935877876383745, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert101 : Certified 101 := by
  refine ⟨113, recip 113 100 89, 206704876581614904608967553040333433320161294707641371503666127171565256890253718573123653059742245965472103780931357861540404171661608095267697805932666916395423290186622288692074369299932423595071905081126977297928093525431754329467673042738956616962454393652086196418323664535926318597922458173226672959005473993213179028984002424629117046737237213054008009085007352494558005383558011299755871155196213516022425500319760556864056928616014109177558540130911124829417831069816109653581853724103892918392544637948040598880579496572881366648138751476966102246166491159479422088426476394863837692196571959413983994359531454109527664072984188602191806851627270297607433361281225583429413683099917422279465426484816304411564364284819076496929941800187138001300584640664760031372633080188620127168594459879230976472120866116404872077056376258034526517574878075702949526624968554577921, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert102 : Certified 102 := by
  refine ⟨107, recip 107 101 13, 2698110595128800334151124816254627738395314616362983843509006201164876950144945407943508130395178456147765513192993761902244106964075326948865552896569283115936766441914016766461850003807023633181986152365517948955302157460948966976968452187711508591737719221195755083955262928801908293480409494734365148201355185506409698775246303400870855788945515997641003121379005734081595096210142836621560172878565066606351287943595589805671482248382677694387116567109441563116171018591810252280268797876675297796893389477671411758100066900832857831672963738233118050813211613527665010853520505491029288070728837851062342123856913723124199984051571674955515642359472371363304069126371251289279358050886094911799535773340075998537278594300186866135990570800531179557937462165784068683680934694131635463020570939984547016604773257815677678387201, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert103 : Certified 103 := by
  refine ⟨107, recip 107 102 83, 2654592683099037887014564403922689306806491044521854479355538253431309311473074801547727533073369917366058218366474516892707295040592996815205797819342986839782696108454384022102570739537430827818442683178327115652785707866669786576262608018220078707783748615383628687978112258011927330560233270076734983711998783214117279402439248307771357653212065151791721257522094215162320681060843856917569052040188296666421927721741267133938170843320072117437298134732001060282525315978546163705406848493490268058720314749955077169424273591097018329351363418778739417130902806925210485912140855461641717486076136157002690786716205274406514525116042220718123257099574988275336762363011674419647252436217888197366094435826525345160006812740147403252616492471778568162088543150998113934914154260090934258667385259484918909345130343819906012676097, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert104 : Certified 104 := by
  refine ⟨107, recip 107 103 6, 2654592681802103062390053306882157703293391046703130997514002897000460549971203728061564460009016743630100717627194233337662833467628451675160439515298800028201981159918842610152288659793067721517461403853077983958254462501931394163632768289717562700648024065633498189344336234207666937400965166159727428982356436171672520854146811424271541668297223810905045446387324468197782086772215814466665633216606886824897455888554909704889301901448041689717391295380915462635929653163639126343553612074360414043097618477983261869882938238327027354812392421421196423602360718933341806390618176272443082847167099174958807787054080909693055122238414427200312489553095972232845442804031906827884438287644262386606768166519591575208181188721291277465273361672056652070829107820511017923335846803609555481292667498682745038499758178853877952020481, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert105 : Certified 105 := by
  refine ⟨107, recip 107 104 105, 2698110593183398145528945225816088978279399552101386030406957574470559300779262189837613330201124115543546847630682690980489485335941034127289125506663281940454000483809312337577889469026752769387853481725581177402720892087930298061973704424907909884823345436441031319838306670880222864163617329798389491500512549936137618143668497921749879737860794594115811920697503284871215444795927766572149015629598450491360022862235624802476258899136900218804732221193327516835347379935118890158959228260097552742812150260368281238166654912122808988493198277484626329153021893093276531665929956992927200682766575868086926562025401882711673088357317849388818626536320656325577499405065515935361389911904831068276041362831943751385179463311806129008359736324450522587984334610508993453559444187061218586916696307284202861323803549725238694510593, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert106 : Certified 106 := by
  refine ⟨107, recip 107 105 1, 2741628505213160650643010277081168807129765362823209209555870021526989405019709318488534775362187081178009707025729011904183489148908853374482905241736191625718384988913168497887470557073994965941945473727043430584247588131825077591509642304367656107846146374520049452358509179074694408429071273324935567769014315036643288262819219998652153174625238227214838060661181167833088478417084396345796022055760709852541239240877454703643111112558395995655584340562109700750895958147454190023005153184273847917836637744350149034429539826091526852605767426584415024800155206121979964286718970360189743604842600906244772530081767002154303230313829578529320391705141883504200969376223673286691155842927706604415024195996185316782677214655462731597278187480455766350933794528182322237763451434163788480391729321157754306140190272349874870550529, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert107 : Certified 107 := by
  refine ⟨113, recip 113 106 71, 95402254917329810476537288263371283881117068341083380650592892961195467955000675371062042769539207214553218752802528966392221918518195586223535096705196353496116259879285900425444080095740373188570097773636277906772053420103400968272238047456595604564217803864691881248017702377819291791644584712661847896508224698329042538845110026393954008805852904900561288368748647055343058655664095822576133326083538009705618535198147287111473055574242024372341285397963500344032606912945955537558117217386353832221611066026204887621050697287232695471874583214250489546985706955321319407805233755979381385648651405338261360900275341540939601892945508193404984178274497439662857169311640474733166282401273565740401416660295854533242374974024104964781460020053763172455183547224887730395622675852298368477200119455430297826399896563284651602423265068065182668701723832631995352437795160326145, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert108 : Certified 108 := by
  refine ⟨113, recip 113 107 7, 99377348884558866346542638382860071110679424182029194342178779219512158397798254171975071655607808019071581192932192910469711236315437326093944167310207356658649222632856542082679175760050875653994677308808871862702181171052864861015768648013285410314861610762064342846110987847768697707677836157950230636269345901408272819206121409055847425356906368499061877646754210455915366321510390556420544527032498232375087991420173957095629797942457897356278432958222095106266025586592350769793898726760346552717948465750021119132096500355925202983401264424400780162090987567560416282802999202778669268537394775781374901536345783392260985276400901598916921112767313898986621549772774853690148074380379576610197225243566329552135930001481174321062285401998579314323789296688940531083790522935773794331046687537558912463793243826778209708320257652654710203554157373564940184526184373026817, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert109 : Certified 109 := by
  refine ⟨113, recip 113 108 89, 95402255154263865515543348357311591450872021707450712180337128165455030080686507968139824323340612411830904360694387920804644984374733096813427325623771091195843082827333065663978622172527419014807035893281769470731492119078485358588438745726333396834195929672827207266808961217061500813127543182844403537934945769801092039871975851798165512763126705392286821280443133543728500599916582801633690679579772682936770262154807572487269530588846145671760934217787096456134754154622673321896137343994894070885443304607294119398431623326886746252508963677205426816315251512428265128937219185063134315382315420839000528669987504226793480692476417976200200104277592320093084323503642486242876652399132198290495480576961466332664868049372838619053755621362739286420855801292210785805051586793736112986116777331089908352126996762511352893489540781278771393669762123584832375506944993001473, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert110 : Certified 110 := by
  refine ⟨113, recip 113 109 6, 95402255035796842409281448554959233762353954957933016999381415252938983889897471733441739971915868538352772497080962456308497123620089496399648047925245743794559715607576908520773831924371747957335126396003561552681817407944995058362922433578976054183425262301761830318271941288493308273988868522952361298488509157436927214067790468821904943560121353087058860658538868170122875723028599953243804217270346015067221408454005295992985364155935210053957151498971521252884798436826463235337201137897602649457178395573596244527503287264807302510681167357905299417942568327618021111917738283210817662880764217376857548030382276126923144993546618811229836870745935349443188165605462099957213776464514743340147564501794012943105161739131732975949586332587571092564696279063769180776387531476338205397185039603835916680898397202331054584010739728273790393522767274277012984212208952016897, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert111 : Certified 111 := by
  refine ⟨113, recip 113 110 111, 99377348706858336100390294181058290413872107493679123163315956873756673632580184645341885643335907117457422456116466863964134280994408825036192333194898483252666052639019887917229834514284057236471702208671620935398665751146571730123761709512652038289322294260135883252947727562410744271434339181616994473440392885321165597816261361705508480849683167936245225041527472704871921915132064708031086437356361376949402926786077952444235156707179185070538423837669858071020602558033619174257030688282100707225335796624497318156771479738440288857986973770285332526524827093390508126514240516369648592631852858595006498163503864514950057412401273646364674974414933285880443922300818107502686334302659255866433477705167163618432117822038088093266281077036880415034463011365674346871379397983473299343396018214096723081295696929696175969385323758904514722198216747110493596657375120457729, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert112 : Certified 112 := by
  refine ⟨113, recip 113 111 1, 103352442437153342227278206591657117626233417981872621197771478174032524077787238383620104683397963538825896481201934881277476526527309492985836419254564387881708745098006573894483956071820696403484776228984411427150387516609055179601527462964495420547621105189150996793493902888751647403428580208295024905094914757318853316628543181447921902663790381350175784974161500124949907963496336505599957056388760617903047209763433279413575182008302897302217126996813958345144877503665324240274363573208707612590837497312204949675436094101506753964022254519099979530741602995629139199794720372521469780001088446380982729443512863782246201199799788609999303562313087416917479091698424139688808928865052215846590163928281584584289114256350129861932665911105123445996792379839298475063898771326655764664906470251749357149236796354536424110597231175189739420381108607627542515623851483725825, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert113 : Certified 113 := by
  refine ⟨139, recip 139 112 108, 74778318136895038555466564250501084156658865694614585284560168087828416791944472015228848070462977516981432692264461046501239326015887531157918450712372922957375633335296513238765796251233187127803631108694354904323116582022798647453059332713477589624735721900017691431830462348343494775628728335020682039955744982273295651114859936248147446289051563909172494379813790026102139693525466537977283654276599548023732350724762198016370150534512826376497331820905279204129448949546537472422597408963472447635646964024210403096914779921466480517320929824244812543506726549669422588394876870565861538103666262926615243012561001044354823628862106818785145957649285034159453146870273109008145752367861271860702255682629792541229980761811833008577420827482927032319173861130427338590738615452646937250295360038133966182147937116229808133319178825930301994551941702427314303860134309672572176943912128183976297725888064417082218582677162584968707417924583059746770015659799093894751356834677020771894736699493540131027927246516063153862511379594181904464807488409073440372244897753116620881921, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert114 : Certified 114 := by
  refine ⟨137, recip 137 113 75, 13560033547578959426316537705563925880236224088814993319386051808863036936619175107870031252345167239772778914501670906117580500436787299694278769289591051011364145930396576817325723252281329533352604308841669620946476568942133548739579634010440567640792219668940026258408097774672486864234416083083602437560757300980199625761223777820380069115375288959768654537907884703363870359534449053884023033032534941690663174909189871870456656238184087465434284015112867405561930227182198476601594678934559857514426591394211228807790716092465814931007117592337565411572267608936178852122389292338886487359906930603331815738913697195510909490993735331221575074770708414167644027263623099995449743476338320915705183797385494215582809148979024849756571463930873744667377954865527934781589100087148696815539943425260627768977949127820326999851966598483777575494226785921378760343920110872351412082340956453204429822164783758760051678199386795330301695420736122935796822549680729790955239270764906080150344396602521701037098198535397380885105641856333178472716430423549079936040961, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert115 : Certified 115 := by
  refine ⟨137, recip 137 114 98, 31547832178995401016837555861740834364414972378408512996521958467511506197918764674500111767218751010959348561880342267672392518743821795039081092523442525756362844359565475680252894026390292201224551026310015696624954089652401276091496210460683864231170966200216236744829001445311998249532778725419911851529307995215967988287766338886906278222316091874490098485995673765142707268040835757689700981355566600420370951460331289721762206235052359954486172746980202730951801240586435442502183360133047944266366704013887225642865750451444480812762712635314299714067694645003762138786010030985237192085134886090748544638359032181351158281064775948966230449791767397288189299535299807207216947362085653894822033610655227925869568495789967197226419279859049586124419278620969391172770445466085954591119160492137546195756863613835157196879398930311179670000344469498088289065654402964714125391834112917229320882260092614544005870392548137964651797251385152755926235072119844857186905274406094134610213051665950213901055732741643916138519418122246644524268696039632254391025665, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert116 : Certified 116 := by
  refine ⟨137, recip 137 115 8, 30717626041241268459099952528248420662407106916144794396412454727129248369641745305189733420985776309463674366707396014754558999024917361262621178918686708429064494540229462390346480811150772485122560112487068329260586597378610147930759582544064991434236827492722374599524772675323733309706838847914686551926472224584181185518041979011782245425823394028435099014603145980422607519626981579366120875208918759242931560987559928904840202813550199474434721782332280928179434074799520172002282085507397895090936182374877276457360197257762376290165773726214900251405756372108222131743468682166290476362717670383388529992248440275557117448781556703322709413740171537008436583284759546500220736805375898475703362450591426621160622360676872154451321695592868297890933934300977615257370505477422707783345772097730582442821213164439767443881820353261975871730461494953793181498630849950769693200064141941282251291418738516431788340130042120067013465358027436130560985837435799869770748683221223726427618888104593799079154138948521044710888553686082727655282399342178664578023425, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert117 : Certified 117 := by
  refine ⟨137, recip 137 116 104, 23245771040627416698080453328976581603010161235893484732793556017633790435295940566640683819885544181137307826184205802271494176214203607402441424795117860998850476669115537292489212223854807428987761992881098516651010271571088990111118515436062422197986979859657546879474618843040951206914180027064473603485840793003078387309053482709125824526841098704298152968453865432808509075242275418654435566459850261470281141091936991314814865395813664840330966567932814379730655281784081028350251460847488057782899351992362282324068200629859393433931686151331491351611524314373567462819283231826035526205392471635517996496170122274964265161896401058914116409601711661284870908374931383951738232234602292813369790588258919434750964050663063969391323526473394643579938908578466564370667675869220156045551027724814578789721812010465370525841544155164851410603446031617651783608985541902348337080153108619472000471717987992955984532843494706503236888860842893604699781863663075574784467810903355499233223975952596105293762892911423166650021173954639757819613095289614571394826241, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert118 : Certified 118 := by
  refine ⟨139, recip 139 117 72, 98458120886884509745304953050973273961426580139796865065894552831656639595934893721633533868439308427206407812951285001594229618534091423445644301254240106768392388814966256007580371981848206055234995798671080622568595088525751089994865500496633417436873390808605508200098913987312458405882242147892810238034474362917856687958983294822586771230406788867564278174872519067635201667617081967368995215484320841261545925923303617915368650369730609116396654620006032254855287969216332117470653457626810239626368487207676372270141887550932088394910728211741837718000104508673168841368535468802405050575174181837555194973616361602117393400884881191640208579070167943844951941263183639402990685007683853776463832481193905597541567046704191416651973963701943762623684238757959123556528098928517613420923281705344936596311170770544956446781455265508292185063476452214880559783710179923182295304988019418669919962942349233666730305814955313727630841854291420175636295244738162251928123745389929757183720168834268165493545420232723124833494940272242734078542332690878379445439505813902892990465, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert119 : Certified 119 := by
  refine ⟨139, recip 139 118 76, 38635464861942546129882026092676315312280118144471379366155320100199391419514747807865280001335064530306451430467919435230491335822387399231362723239976595960418141472527957769069217437958187865478233906219716677970583437824516780656516706667404852967804636601772875887831018084579125175680855193455558324941532435166008823591941743295462860958723782908898308723292799412722825182684464774219798346412608859825396316165259679174813925386184158454706872391578506598108135900921936735566583531445701407654830128516390876682478634442884873038636442503814929726616282662408579828213778000477655153843627599871202760378757742845747714975981657643757001276988251057953027035897439183572039084915395633575780169283204758024107035410356504175041539979980531512296696722739188207305663280744768849448645021720373807859221178637231786792471071453993282230071823111509608915062315879942648831638513094761615037826869441974297918404153126692602941539233154251916633108084057462534981358517477430975147025681753663306184405703019524036788596497738432257129612901564494430353403541498097381146625, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert120 : Certified 120 := by
  refine ⟨139, recip 139 119 24, 89733981975987973761106204984313548024401646509461347671021140153719092317700688347469759152627545749218138405165070285897295368759397531813845668186707839954741867988785211193629827380709597783277933055347077249400183310515571542261921843924184851959522204151462399370149106977997884829545232219381668191755822936173187402861100463707170448805785690535613686509410534330220088598720568937890284508046089973097885977791769884283135781086586550130508125678315449895285756512740206520388232770788547678606420353190414268721399921715950043879181022199837388069375097306036163551169224390979191408486935086309803433681980238710564006534990749311496592629454122563830113437256091834375373756565264476933756219279631469387026488116502684601553326489503299306358086602189369563893043026555999316088005649107504506244961228370824082876972006142466221048542475808121682846454505609315248563024046453279164401237807732396868833241083500884112304322157521258037396778297910520590295088044876327212572629072423729797375117502411619412409777025829489160841605663003327393601492532197332820688897, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert121 : Certified 121 := by
  refine ⟨157, recip 157 120 119, 71239961581840432280850880104062336278735082429884854927096917926533416129085054877357027149489152616896833070752985463679602473166927601186985161789741462691751265499300351718826704239684660612223819482719545992345531506154902967618435152584367472675614774290991793333154493187892528724573549286166452118549768587912508665149543337168505041145048443626231295277238845108769174084332080334068684502643340524084469505550006303196636727210950647211949570213895370677447729344186677704319756527955456496595515451200316852596450922107752862706483421937288574507010051872798504001196585745464578783616711448619140145336356054549079098137321661372838648580698417616401839095352769527154078858947957763304208565256691903632403701505612314626724592609066115834032614456331545084110121930825086295358875303645379142192603591704573242354634095327922034703271137332018169467449884340182773000315467928074324343955529473784645605955877749915319581977856867011344942722079117428329167163663489723356691777876002606311432224798557842417914322660654755585630112838347060394220745499313632439776128028629935419658978026948758214016566188591961415824987075918288694309969940583054075004591331775531576303733850799969329830138649883483045889, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert122 : Certified 122 := by
  refine ⟨139, recip 139 121 122, 118399004501391962013808194170213887525739276337734496205818769942418980852830415746347752198290137903517560794715465954338138352882777655817710564241777584242536494107889571842637788996374404926406750421808825763049653302700668852597777241149122233013283731035929980262360313977246121657943310827889413356723348604859948181821743272479748460156711413381424062629265462310558639913633912432525401336351084876292352197164454338700177645445631483663679909868794093468173599412556681618594071561239254838330988878673445751777309925826995445241198436168893340867703892195959364364789228933516284815958488263034047505238249799132900070508989631343115266180103680612908391014142297281772663095642555193068823150644766136142853352943642004538649617771653049233921861110149213885008149791040261416270961780263837434413496800341365633023439661202429921693963648571290797423991622517223447407537615833704766348458996132117567829935181787125069791513921634658886233797592152132208685791236886535864778067535513548753784757219436298096290956326776587243525552362885136269544624101627449103613953, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert123 : Certified 123 := by
  refine ⟨139, recip 139 122 1, 11216749885030517836246099806816596395998477060318653747184945398716302277636884125953604695687159681294635002176100153516663256325118472643727505634606556043603677225871483886358148728890114788330882038807449992019343955613032654175214809651543827671959364459641244274756691416436279358255013023439828589656763399051519311901889367261004373076083899923221243406786104966386045308365449192554593410687973833558139408287312599573702285285033553966176190590741590823733908676892107822741788309962381973668173375176125090480971958309280713224957433958431324835353768794801293352656706084892226951588763782202115109342978916645344540041067811361813029336996511122808239439691327640883662635654426654630785305657770073091649782809855695252619194983067458169885085642973609301607919024984897099873288080846275052670999913143251200719363121957153117433088831259591841072522469736755946006827847006887833808508497396697297864317927316565405430231608525709110414987497420079737218675681871289664358950146441745202603670299018544847072257842680274940793168070647876146484232981853327058796545, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert124 : Certified 124 := by
  refine ⟨139, recip 139 123 26, 120891614714098696664497004396422176598120659288371113868797190851500682091624650342315231866586108521914409844067711238269447579039014951762434663898310861522721991559757740255777347951408331340038208487849724957054473638188646968332509595129052237740915110987363493006544636264848858662914550248275874635390230419732082919922963197033277622027206848670281162340169711409313351883583625966062769353252298044240594793303017339941212065737065461110535942448312666093390697841461045553050436048248071168867768277816474200905164992555126704786252198855993812762190537405541447769531659716655792750902939017194771455551617880039089730607422590670866040708272210569360156653332332062323931870090261556496150717710267962628944365106358399995990246022828037588422873285639284369200156619669590142353888644819811177937425741961327130433933765633704200529454821328864360766699016712006704511770623269473998910047506921215889940544052743139920663627221390433093273436351796638662109732324288935069949183724210055715295471911852074909101042142813489303677038357310028973052111770584587748507649, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert125 : Certified 125 := by
  refine ⟨139, recip 139 124 128, 42374381490286040083431176565346696152969647438298285974846621488889687505030837742652102081744439351750622886312668892500574837923575818431722458759107603040277459155803312483487444480165942771404071185876160093946100387462063095087809845543262085962937916115835699411783497029334117535932939358722663318256690539281799882402683631423175120038999258184755375224284399885797405706251342693741890476633702299473062536722749994428134522019696413617286357910022970380691654039079666065579880214124582213974091611008712389978646925161999518415195416521314054506841952325712717163085598335047415299845328969834459140905910652334366229073648270339344910600652317026503344083680258872039450403448010447396720815276487400084074602876123196473996513657857833309409519672279347147904854313339642256947951707060206358157637546064923241613518883792261140484312411916899760654150481958906375193448823395707017334143676269790064605902818384547886736161810468379256456956618037421271044088702898079144498734561600118049633619956097116869880549507357002428335567397625173801125434595205007009644545, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert126 : Certified 126 := by
  refine ⟨139, recip 139 125 110, 118399004352820812124354319843139193613201320923107557790320695381639480615401075484324003074143207935501561612221387109198743488478812899118833316889177116100841786010367305932290478395253096521470873712337702457804269246285696257862700216264379225679898873161533269159336018817858795737368575674708358974986758221347996471448893927776816173396250237465465413675667079092612799470391473141872078336389780378128687266019969297365698738635089951680982591032596730322272844174374564631247137632067992106672364292365862133261188465123452616110304638453954444917854198387215175181049497217686182359479030618939459872662309255762799611775394527971122178325121147689022378943194929280637263763201815289294287034064040110467741749408182115533577725898663526151716077382202289157534381536579394646927063128362579557443171723744892487095250431271083656302083007411913008194945460248806399785478493202230729055793085174023398329774443736152710886612672725486268481009833026542772531946550350681056431664074168342580176690399822058518371202732030463168423520518883880041504597169257563564277761, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert127 : Certified 127 := by
  refine ⟨139, recip 139 126 45, 63561571910429614585148272751794256508061350448585308950535386646954298058853851074010073859915715162321533663587310411880049978093239706354606155171672307415777321642662128359447081267384644148288097429188534133823031579795406973897698509692788668789709774064555854746725846782612300588979723967381038617884578542004385397568910722865964967694578012455545732745267326866264017498195600830753386343808532317611702205344232420586830641401839547622207000862691582582789306564562674622364518648379109598440734002331808166880759838283422242329335497942622326608461626925231063269050560533608436294741861752961481941371168494632120667198086577255684596271451407057366604603508529157597057236923834577110944802787183554555222037384323150017420203685412085661012155267703703796004234642191609905034800212688615104981302016088141621871650508395270155740803249140043764413459387631818687993939829003690095124074171632408060077862706700942613217223716807618637837347091014878650406251353283525336682610917745579989231029119034862651186198316414433841080800656668296021936098980877607274283009, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert128 : Certified 128 := by
  refine ⟨139, recip 139 127 31, 58576351243588062308495200879151209341184852883248636885360358959278328355097289173843601278341391776229632381182922002022355564652655283662293287738797602748612227381292914650511242128519905038689819322456130033195942094481481972376837506552393443262217547870100080201999476529643984814643197813412712443777552714598505004945629624544310447482696802097508753112796151899194251865112265555453802618208603141264528623187121873812895482421544728131909465028071718219378522494877388054618906543358106284335274343376109802433072930983945621908639856900992753175524294043629834799861930366003411410434173579075246540603419645843271639702449239828284481076993988883824932142913763771124868442139174967858504283319419148613415453773732067753764408569368092278551664720597115852553705152610489308970944087368939581066802599700923396563994338537162573408822905725145919330340709599622740182889562900289965361078819422944372482637021322776088618813159344728426451152388555376640917492914733233399606245541203076355683395207173855841451372173416900459216892301421434548983658749636895395807233, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert129 : Certified 129 := by
  refine ⟨139, recip 139 128 73, 72285708945615129621617529564218549247789090466157577951240174134431013549328849674220615700825958264326538733153552217516875179261705626980041729943843369743715342572081908373843755970599642037136430064619645301891756397368360609807826191636258139299685876275132061367643889570322675746555414467260713653885904497958452157727120779714450562620241347999872660673323682151079259923127287879327236866343405279188505840674742120730923787105521859796682935103293122758760724546591295475949390687292535570355673189034725086277487195498861845369883376069338276117347877764292224978765646839320022108409638311585753613787503459846915201284378627492715138048678198549313243612546299738201618497693290820255167595631456745871282833761571598208966513922458605310066954658675887859046166752178722604685466439211898050160315844054117356014842206478086545210054863523788640287450778927485564372549549621528747777978411057185413049361359595289089124805409808560905779068875877242620091849384824395154941749575874164889490832640045241288311136435074933767396366367449947203174456807362272377700353, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert130 : Certified 130 := by
  refine ⟨139, recip 139 129 90, 134600972676125321184477516632210166331271225657560804269970928826333643667124269890107012867395644785591150163587533873524905388980272899967614088098725013381025642922292641877206434341899577833206666599848394546903991092184944568279146667437651554878761603858515908619951633319288500668087605590024099732366066287890874886825547575144743701965193288355126100412823528243980656356580758002708390386728549147700276890982130004407286933213707891744875636040339926751686021266937138279521155399254918380510530820575271715796496579389412303366605584640442524007102223469181974040299129559611874487998345936016663777735406472739926624310418877010942097310330835165423335791824873789009695882307785075848371977407904232080407671605503420831524989382225930998380433917871838762064352735403730064765776650699909189755079258403010270657721558497582221944673074627968554654810404979531601445692100374742700972596624512842888704452588288766686854497319246364875974346222667712517931090239957300608624031101733197128439155166779162012924666027762251778451022687169745400049804221615381269184513, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert131 : Certified 131 := by
  refine ⟨139, recip 139 130 129, 145817721558300392615234168823423679041250639442495418481808559229862374352222974641253518432472322797796670117284162305922741434387788793729303385669439817974159027862377513484246224045132544860020181456590833461446368438950245411566277097299206952004183168474546618130951875117188881921409436156205377069982479267829793011479844093290952293379917260994484213473229279904079700983721005927014378599953107691778986128710100303963352441149317799922767442276920034999835743688813062463248427089706548872985764942397516859456558670846031991299632103177475893707957508098951678633366933318859010214897409541870210089980903939261738732049075993828079238550811429569556334031872802423748800007678107610876902213085205070237452517251482097674218566336499951771606048676929260579427933110025244953727653518008253231781554869271293557928954555311882090623614654372746736590388500565367151885415432845067669548246100738878214599242182757642698236432314964009585998531184022059493775666704929056294608850414323957609397588853096950242984725750476274783422124696519139036653761112334802343690241, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert132 : Certified 132 := by
  refine ⟨139, recip 139 131 36, 134600973623266520068708180415348977131794266832693364740092722096597991171572996823201722369448289079181005853506372982204288715904237250370718723501728925326363978172319084413911960460724934541402270495541155374995846976174158974214718341434698337758717016873698098380578099661511270209482025068893766005622123567923548327612764254545963156348973390025909105492483820366534512540448983290584294499457421410007427829371719231011961179502317221776949839043728165088191475955653924882186133210205827398922630545240194293037304922340933436290141064504253468580637286693915019269720925545782316358283289144046175269153910246517326631891605366426700313541403518497288424313691551172091105441127585274190793695931963325417508890912453665863369173075103306906441702606257411822398552494758270835087282870641638978917351445206284770322621200976640016677869277999643955194789687080662168526062951263137137526063910622760969615147337733011461936325819073085407397136923353828708419682482475632995811384407558387962905659338212481825028015407692638520844243250417051945245683157553954854797313, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert133 : Certified 133 := by
  refine ⟨139, recip 139 132 114, 137093584133115561693424384025694322802187332634291745043543729521997816724311127696633235625440504138681864412211020283207630671924380734950796903666287484677031417494572453976810189446860489326514703557648917151635043009548683961691353461301163029438852632660312970619279729233540274017086028978573555736396544906350459873973657983479784617196765827570778351804918974140009255840866800223656040772903079913792910988871252835180305443176258606294985964317274594296104946049856294340761618258551169403685943653420426003426993702603100843593029373877438871917961630030252489240323475083630343969580432827989201628510241864064521472176507643390192939105557623434061578457839227961558752256720271791795113185859765308859724671627325593630107190128927714099045896574605967951213443973916203874334686029196500574766404618328854325101944976542564252203631554135595942653208741925344586345983036955354761324067621954418500884506985741189498128114382914444247936731059840079602663038132575311189308513699287373649302465555186303134582112098472092410814630456714520221982098747940406942498817, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert134 : Certified 134 := by
  refine ⟨139, recip 139 133 120, 138339889508754160522489565511992470986037995686362479515135091043434445962800372396324392116850061513559696589714294100328862379358906702023065602936439586749334569736114964147399891754849788127349202242290348879668669694583285058709500397345946266023946056269655864628643246644015096850756382718160125959893191175524724136677054296404293449979792663329288792567121859017255241730275338054374871201652483037475186479201690569049693324415542500751472451956139106105396690443097059656426281497667335529700155944383715805302360049224239870460667417842746054608828366537267798139107471003356409957940306162084976748474229486267300479843391213181731226656893363773763322381350924057922731947439602327235124397144781567843831960398580741440910051547940282863260328739487775580757493680181302287090472039719996685041880272919044306122422580580714486078743633349137297997125125488065368424732831063958853172447695582445789673316690304248362241290660899419273378486214345077574808815854864139346539070895974565998160366710173861817128046319259049437504050131744264761846026284721433405816833, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert135 : Certified 135 := by
  refine ⟨139, recip 139 134 115, 137093584207401148122669610980104517342473067740373737857846839760968712332976508995294136942767642855518867397897789630622240496055397969510101253836873540980738872873269217987334086625758322751690026814486216096100107366020104995963740414519834121248761814449417586707405760354852275311445841830316631321562566955667957863122476814012865038361629493149916232204412643418357072478777554418096082964558118286836518590453028135994403510561886714034841032723434503117763173892262458664080538379729917809300573608403774668003428878462879292925764817286151495641458084162863333014337421954900849649281769502697854699259711238654213144671886366458105064562295610036585385480464107905306680207433328859998790735185223166187502689246373668426610508814046459932385704974908042660975143286615198000258745835415874106011690141534291873360720244580455310657763452102288129036829369943381972562816778778822841871819468689554191776043524219799172269140414005487317879336787054621310351591111282238317908787123315110472965688816131104092212047553261639852091942977664891230959852783559548283650049, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert136 : Certified 136 := by
  refine ⟨139, recip 139 135 6, 137093584170258356291724063517879636491681054376277826837511439199220627216218867322320980444943444936541348079779612815038160491271768550814008027348303283437079314861462855176661191249641520916231037448791665350634029623602269918597880002234867483487663915014677127572383407644164909069467124464371386195071297539274996118348737244080512542727531855170957280785923269154181285331971812507372329084886984572746914404732887312612283466935845369023756003023885065370648750837444389941394832852209820644376872802295656291827486760028385311463170384192172635030127184825363995517233353491043806830714314009001548289814304956266967930453711078092346855349195822744961702511416927842509408617589466082456094582520891448900092876039719668458277953881233615856425150040716575152071284457838982318652700861886493190444890847988436996405052730377790449272840967900119476761822704179539753443029212198048645483743182333008343105243913346814284693375012448312217657057720362041956027282792375482092541813229387324805538587110553938865944471815197690131820500349466599354217868747299290938867713, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert137 : Certified 137 := by
  refine ⟨139, recip 139 136 137, 138339889453039974159748060851095639250249701864087721652853377122401083564215011339852580641970317618029830811702105367841232459314606139647879356832274495107536526659560907718802216900886904763690958384550956164548702386292957420923387879903890875199589752188372013924894182547990479486769953307691568893297334859418607918133741610495297168802457450737120286037393105640045252616124742777712490323459311638303576241021486669631970504676208360899027515063408849475260875996771074304890030081163645748263772844997002361676432934783781196912000847479993016121446151395455624179427189092020516853490573151068448332629040573474777126331260303051829585671087073784736154219625814621856356401775853607607331519954055065933468249629185085326157287026507037131646742112224299077679055630144766005505934273819977098797823274339114309024975082687920256594273710195412833227742275979723765200309272478106996845106427767114979033907945394002949707877938460813865485417339211320865461073858480134893111388326475582104675460121891498849852188427737957275030281216760890639107649086677290386980865, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert138 : Certified 138 := by
  refine ⟨139, recip 139 137 1, 139586194754392988219980200170326176828399523876768459352389237617953805006025311439810193890829109982420297466202495446973912377995379108832891322298579805985891384860298978139029666727446146204675952863277603402894091758124717134391669884524042580157165299027477818857487089859733241167253182291345359140800174831188687002033093135272820952219158097311457808657202281319747692262176686061474295590483755953594108036583004065638540050315521119519162397463886477180587620693194150233336705678856890993329716613813929360103264117797269232653943644511725334564771530163574904868621223790303280191113040055234657703138689496168563892828791509788432052911822119300528640084879676343021149905490342572748507269958621322185505650518611963163289174307280163494606466108595540233607416880213768126052250622551740720718305017580057313535360735202113308291189424411013382132510893187212201116645816210731967910015408454749087691571065514908972252170409775296356179519562407206255908839329631570651464837672328493590968764305917426558564898143912190211108094183031152762518285976549675939921921, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert139 : Certified 139 := by
  refine ⟨157, recip 157 138 92, 126332198966295198640823617744680891425848560493484839688830719668149392015751407492424964367727504980879538348812019520095463134958675382726551907146301573273964560238835791424846230936158346525194331035378527266770960487785812623545681506484523456346980488374180773655290776965988590601327833728278490472466971748102891763545694838293107760760490267486684913180437490230772225348844840755611903981698205599439984063310793606057157895332914289968105197685766354271025570424724141928808554582691736928350825324336938663965114172508584686811433805080320574151422134604148225689514613602469719450791826429573547341742582446543858139465967544972107581839321087904671242708684398600655170314261353428631967283032044764018392541310149259589401463755526655753722181453722817366114789145777889160659319646661542967156301527054767161803488208054222975683048682823412418205948069673124890821162713633871179278135803110738087482711771258683653216069245817591305312426326115346916566970915708519850484677667078930548244861229129430304968112754944759436961084635838953308012738753205416835301498660482711103852486972941123912537270198406272928750141153827489752239612319916289963206464851810792261594902697011663123741574492896094060545, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert140 : Certified 140 := by
  refine ⟨157, recip 157 139 117, 70290095668224456205538324303857003064585814744434654994016343721276261555684500120815733184586826773956807212642522527462595409479830782278645837730223594679666843973847172427263369441242765188127238173059724122522837078830197370186990487771392704055695821013519193508025025975034417228872525089511566093217781621012560041867112894093581597052552733998988897904565798646183046384791997671830221798467265917072979962103245316169279333565698204255187510293068122595777790217467048281381239929401375086469149235096365821402517833160766338460892000930119152590725608339051490015979233700421913214754819808790811731578816110809588332786007859015153848965984879437129097577989634795192988001331409670971413865276350469905550572343900704817259294906711311843488186089891300996994232876475030204012922756433155215034138167544644991124033045081764920935419274044252623713084854825143830818136930045542547758802672158252133458733576423414150962130824213886079124251391345609444452811341309946768808826626704176740459273170721042871445081581826385157962418616648964895742619903265489959713148942118745501413842305148593594379495028602344226270346478545411342300759271755031194472733272924513571648552701906470327868676594700505841665, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert141 : Certified 141 := by
  refine ⟨157, recip 157 140 67, 15197860123803811508435319530184087505259825617593778019719456338264342061355421797653380778039494616514431930716744275122450043912033468195016221432486171587468960415248587292661738061940475801733887564540389780312157205268069696673496505481457000631236074790825310187407995152271681473669715748959876898808068038123470929659622511544435781318834089845005965218143440893073331049223073570521159320344918180730990369797683978080373578676446234208318927937948885905106208840021416889477773921606967254561295856448252827510391897757441618167464173274137543410102369720995852086322277348929674045059612184931089805388193333260264609987822615091595646102553790388011695777264370928516738118658439055410786077870411112087625854302508650240715996111176638466482731725376795489763024879563325501456338609296151654602475902702078391685424253996648423374854781674849374086679750715724342262968551555672531221515531973107373487922103097415022889834480810601378208249779315480686935402074629540718011083216253546041334668298640692890427142160156502065635135691991885082861450897554166907145167423699534152513955321486317258424310383654391887743675191403998746076079842330648739632055336877786839653979660848065294368613916658565644289, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert142 : Certified 142 := by
  refine ⟨157, recip 157 141 143, 128231932194783877740683537116196655672377724093362469976538706454681921767476305025490662389458362860838090563535642887527375686937995695288137937958785954124665641883870351099415836214099581313295694727892419950934709664189445449065837523902943667610290333604997392004802432810192784960930872444701417575379511037377289763011210148319559893025486862891643334042756430114351483240808346979806521828928636016564263177967050465253682911624005581746324232483389292342674536327697894206668682523216580899108219315406279333663759221570435226316670121393707023060684875958574580972205519395294755777947707362422030268026862914540400542238635697909557484095650183486494109800253021592289149204490970918461139660766053271884280956499790701500647573889680939540019122032123625204591050347776250693115986615985477320299831947458302711554268308922819259170087766739612303288467634898901837306720692955449671587079739781333982445021753538475391996475144029157637398903119192506206500653735561884282794216497042697448305322629987421860124415271616112044277864766261931193858230576935153322974565336971907544387578343446789719458347061393808854168352116173671620160992991236950591381983986727418110400312541747145989196235713847389847553, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert143 : Certified 143 := by
  refine ⟨157, recip 157 142 137, 108284743337992653470664657026047804759222139827443511600717394446292244226739001594453839723261137120564361971565931285078003492726341407956565246438269316295924922098500608889487079355215917762041101545432379693592201232022040866059742785415520856382903606501868372228188348413736767572955002105482571392329404907550108118595509230343100803706949827894221364004047155794111794642648608929441769663284068984263101582782890941915823998197086340803016166307677071449075023726469159473759668279974709878953561348571482090394843760739208551075147865169729051028992881230758960205376757147959640522687647856784450431031890071096997159356082930134996770368112248882704544072281505340780411598579171542386440303240824959507508334853755213301951010071238020931052874944082711657177530356647712225187784898428759983755171126989942775402025292399462374534564815442284693523589228863792416921761118110775647326038687232890673770164219674337455833991665520835842843808099514140073015690323606847451499014106184796072810296573608024619208263393690038122711845279290721360711509872363434676183919466409226490730537605790896374803646659357104492337595070725514892009851082931401979080359930246958886214680904355548508616048912657475960833, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert144 : Certified 144 := by
  refine ⟨157, recip 157 143 136, 117783403493248183486819122360712769510023812090335648172389130764326275379972316277164183910754094441703457727036018826186789716418165000274452838747374264680668974834377006295932487409210334793920997130453028359155051724990803710241386538228328824971964652323361150759847709339210330782253379402736273743964470435188466645067109423107331937512854477593895764084897909320404972609940384912437799835156185220747936015182489500622833827007768085564402647879241035260771500292416235874209882951050068469751214114261085107574219365648472727345124288877882600812548712380641470002643423846397013781197274333505618931753005649388908274120306942770799881580075398062920899653223761417798368403992422949787461859710020232839209837116929369126518292485637706411751708894824334465273894637639859399238746496860206930099555324268377882429949794255616464962296815539866269568829576631108136471508177722651355697646442253838534392325486440168938192968392209330357592668190529550620319308835973638293504629306613971313780274407679805867027343616497989140324981071417667454874834866985772798507155929617313036388239281867452291404743420745878033818956455344639373388847789273042911444640679721784958552446859403420543410656467708178071553, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert145 : Certified 145 := by
  refine ⟨157, recip 157 144 62, 100685812858544557356965132520712776101489492435226867785800491575138712477143753373507178741783615247990287716231255385206275750837054235549268502966068544348990122035967802576198851591354240390612063389880763179095290383492920528844747259894321419791330532557326670325873208589151709666062580697397340849035591495556908028825895872111504813856100505120496921686015235272527250144448070754422050115008334803864715300435306779768831073883431456382434436478823856656674889983768411632853214269744400319797994949675226459152912935440813631442104084028857203027857014927465061114527162811140552283705109297651647022942351600791375632283545154370196832554559007911428705060122447055145498968194959537221146509534819135713319342860347925132236061193732748837873002312225113702596143779213368096387972778044816162672967598257446270025181828759997968758844538148340526289689531001178001327245512058483716994050323417739047049503053541995613538830731277499190330119984852622956961468771428764347994177409502042954659503417377548051902821927595495937550656571115867509684524946478251018288195420873676725511582229632172612284686322127824127660484862617435386873008989780612043028891668242460734787708224529484538957422348409486966785, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert146 : Certified 146 := by
  refine ⟨157, recip 157 145 21, 45593575927021254103157769352078094712554549519955963399085527139002010386890988552701360360868081201829328163021174515689757336790879166904898984073988635765402557759926223987235635757071779571179983279974546288751693156606978425311517884623468748467251598813855659522586808452655035456675394910597819668101478754813155240489549209936180970480553077438826755289108475851079410346423108059634558807760322336666954246159880197239620826072556034921512234003298353248791038674121883316793436679822267973799302498341300086695571845353092575721280185599196696968118216712748187899509707969305751760911526758513222655575053434665766622793149077031879633626674186695120284739783694353665640482236109285479466440436225125211647891848236060436710435062927446051453678095207103135167175245645265439176940588690929802817654542793476055800852442875301000706253799009326178975754223698466988865471261638007312796144406430772518324257658744780299385427858965154544036338359894270352415011366841306110374297179801068158114618354696660779207329034413427877919046392149419756153868388196735363374940272714232686619911358751703618090391418725604277403913321175564606530007901542681735911062604527623954111171001784077619886145197397998829569, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert147 : Certified 147 := by
  refine ⟨157, recip 157 146 98, 90237285473340951489658251094450331517057661149483164552921723646750357440465470535143770403076819550099920655614227703004060470834956210622171842305615007513678504060699277739742002776323992207258329019686095548688206897008534165466572011384238617618699650010724132606005043421230797154147373434600530443768534312267254247992722822162344802793174948699851973743264691265556507432555634231142601892033368676326258875215735658623312697047266249750765177706371455771465155452597344717332090987403899349906036298787202616865762863840677100190723686451470813388898423126489003930706452364623780696733840395571319403751847604573942218784532570998012683695669047111775990159936975723034451255550545645642490852158517812583748110784405501822425367911206152301522711116952991283823645194142017081714913530676746179200400225142879649343617959135155979597806389871357437413678992272249270565398844801037587631659570379125574147338157872665292877849357425196944219352004593854749948104070587086220842174486805429677858242517704309311242679994013882080684881219352664720820385176822047672838980927212422759960600920156830768644270940784849765110560244912349478116610488054011246486717347795188077442140092821898710552237491420408053761, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert148 : Certified 148 := by
  refine ⟨157, recip 157 147 53, 137730594388231044779113811954976586470449681503778584525008873362640401387615742786956280063122453910699954457732304495563047120480319062157982636735199463497624582118848489558705461271036755880238699403381342402537136600382144467185473587174492641697560500714687176964370361935985312898192157281796987521246307996616360838581382009115279783860765374124433228931556961490767927910462676566308198972261067154305396903200831124847825493607385135791125300243942917801982555983145343504871537604778319496845494426742640051605125785809936538034549284668896244923037491043670687043724839588872802732508059985835107742322710175181168845238671130455348717097678598155737984258136616108494597688535641561520183772544328980826252735492771372581573793887331850725864340248058933605171996780932465601438889002216730694935822508659468017963465694491531847075472395754688023610048337588072995399558407649026835605946827373025396343275502087458179067099175514974170936526011561789904198223542469377643173816196126100950712783130386281766038018316480421714231980245665238691884932630539797581278184923533778272630609830413782412170413960737618557732529453929741751429054648913509422146726708270029951312109479690141393671387914029575962625, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert149 : Certified 149 := by
  refine ⟨157, recip 157 148 29, 146279388445867202161205519595206422419575832281790386081251288458185275391577424288053542797910874136059630244460788094417425752039652167044978849474968775023641106027275209321384321355183117256925088713230780259796552397463937906073618976043423215698348796120284605431793561778091458261106667696310497859527794300455009703915116880764176194948498822805326051908524158084323148962837824362306529949262970161545417753974901622138825778532669840216140796077055487957377744869618839852239551685943709446861377739016295174281071968113102146649149587513802294635997768415401499032371391762771142821123336174532815772962018014532609554612580522497676786430143217851498079577022882302163928325277244307570099685370880477242496354181647842266861860217793084976392673213768169726895097359260293009567256793335251868983010563130288260611988756867599340188312668109949804542921327697397293003912657835771933664443710352531097360107416920017627640943141431590631779702662032356644626781624785907179243457169258033169604733344542327188493375409257963460947897709464872627225055893773998002957079455224794179801475393203606153617094791097124014733779189329740572125590715480223326732997589545239897789614999739747219082126684695136567297, ?_⟩
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem cert150 : Certified 150 := by
  refine ⟨157, recip 157 149 16, 137730592887895549077260988619377463934495355518057153414153608302197193445010547632582451082743082338458320212004098325944274505663403854237222227173210779372778088143127979802133844504503734993701110733456010659558687638713787719619249645339454561708476750910105823011500594087126750236194720923878559168310381900401752197153185928776031923514663320965105540897302461499301453985104881701110297630845002633408331327757725985928238457107303018832383068071361025042638507555247562291436770767621677574400169620891042190890036196249905911980262517948604973470652613087452454743950320649705313303207084992980747437734035697602327312467676086665560015913122504622477499062707664305642541502194488059416725937987882499216380183314265975800820213903066487170221400040062637636346677309236338479241203490178591827722856146054815694390574898078503809095604175494449774306659776106162351726544945006127353667200559381454647714890833727400476647556741882186934705825554269231927393990071098920303816600350262870580128568361281051711737740798104446160517803857066750179609559527682923949813146188023708293877350927581990011133589328284591653429939629746376773698377276973374786699843366849323691671968472895794308133101749365161066497, ?_⟩
  decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem all_orders {r : ℕ} (h₁ : 5 ≤ r) (h₂ : r ≤ 150) : Certified r := by
  interval_cases r
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
  · exact cert76
  · exact cert77
  · exact cert78
  · exact cert79
  · exact cert80
  · exact cert81
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact cert112
  · exact cert113
  · exact cert114
  · exact cert115
  · exact cert116
  · exact cert117
  · exact cert118
  · exact cert119
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127
  · exact cert128
  · exact cert129
  · exact cert130
  · exact cert131
  · exact cert132
  · exact cert133
  · exact cert134
  · exact cert135
  · exact cert136
  · exact cert137
  · exact cert138
  · exact cert139
  · exact cert140
  · exact cert141
  · exact cert142
  · exact cert143
  · exact cert144
  · exact cert145
  · exact cert146
  · exact cert147
  · exact cert148
  · exact cert149
  · exact cert150
end BellCertificate

theorem OMA.solution : OMA.R_mo_270785_R1_H3_R1_H1_R1.H1 := by
  intro r hi lo a h0 rec n hn _
  exact BellCertificate.nonzero (r:=r) (by omega)
    (BellCertificate.all_orders (by omega) hi) h0 rec (by omega)

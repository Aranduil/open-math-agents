import OMAReductions.R_oeis_a219157_R1_H2_R2
import Mathlib

-- Target step: oeis-a219157.R1.H2.R2.H1 (OMA.R_oeis_a219157_R1_H2_R2.H1)

open OMA.S_oeis_a219157 Finset

namespace OMA.P_oeis_a219157_R1_H2_R2_H1

set_option maxRecDepth 4096 in
def stripes (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let a := stripes d k
    if 262144 ≤ d * 2 ^ k then a else a ||| (a <<< (d * 2 ^ k))

set_option maxRecDepth 4096 in
lemma stripes_hit (d k i : ℕ) (hi : i < 2 ^ k) (hb : d * i < 262144) :
    (stripes d k).testBit (d * i) = true := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [stripes]
  | succ k ih =>
    rw [pow_succ] at hi
    rw [stripes]
    by_cases h : i < 2 ^ k
    · have ha := ih i h hb
      split <;> simp [Nat.testBit_or, ha]
    · have hd := Nat.mul_le_mul_left d (Nat.le_of_not_gt h)
      have ht : ¬262144 ≤ d * 2 ^ k := by omega
      have hs : d * (i - 2 ^ k) < 262144 := by
        rw [Nat.mul_sub]
        omega
      have ha := ih (i - 2 ^ k) (by omega) hs
      rw [Nat.mul_sub] at ha
      simp [ht, Nat.testBit_or, Nat.testBit_shiftLeft, hd, ha]

set_option maxRecDepth 4096 in
def sieve : ℕ → ℕ
  | 0 => 0
  | k + 1 => sieve k ||| (stripes (k + 2) 17 <<< ((k + 2) * (k + 2)))

set_option maxRecDepth 4096 in
lemma sieve_hit (k d x : ℕ) (hd : 2 ≤ d) (hk : d ≤ k + 1)
    (hx : x < 262144) (hs : d * d ≤ x) (hdiv : d ∣ x) :
    (sieve k).testBit x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or]
    by_cases h : d ≤ k + 1
    · simp [ih h]
    · have he : d = k + 2 := by omega
      rw [← he]
      obtain ⟨m, hm⟩ := hdiv
      have hm' : m < 2 ^ 17 := by
        have hle := Nat.mul_le_mul_right m hd
        norm_num
        omega
      have hb : d * (m - d) < 262144 := by
        rw [Nat.mul_sub]
        omega
      have ha := stripes_hit d 17 (m - d) (by omega) hb
      rw [Nat.mul_sub, ← hm] at ha
      simp [Nat.testBit_shiftLeft, hs, ha]

set_option maxRecDepth 4096 in
def primes : ℕ :=
  let mask := 2 ^ 262144 - 1
  mask &&& (mask ^^^ sieve 511)

set_option maxRecDepth 4096 in
lemma primes_sound (x : ℕ) (hx : 2 ≤ x) (h : primes.testBit x = true) : x.Prime := by
  simp only [primes, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at h
  have hu : x < 262144 := by
    have hm := h.1
    simpa [Nat.testBit_two_pow_sub_one] using hm
  by_contra hn
  have hd := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  rw [sq] at hs
  have hk : x.minFac ≤ 511 + 1 := by
    nlinarith
  have hb := sieve_hit 511 x.minFac x hd hk hu hs (Nat.minFac_dvd x)
  have he := h.2
  rw [h.1, hb] at he
  contradiction

set_option maxRecDepth 4096 in
def twins : ℕ := primes &&& (primes >>> 2)

set_option maxRecDepth 4096 in
lemma twins_sound (x : ℕ) (hx : 2 ≤ x) (h : twins.testBit x = true) :
    x.Prime ∧ (x + 2).Prime := by
  simp only [twins, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h
  exact ⟨primes_sound x hx h.1, primes_sound (x + 2) (by omega) (by
    simpa [Nat.add_comm] using h.2)⟩

set_option maxRecDepth 4096 in
def piece (c q : ℕ) : ℕ :=
  if twins.testBit q then
    if c = 5 then (twins >>> (3 * q - 1)) <<< (2 * q + 1)
    else (twins >>> (q - 1)) <<< (q + 1 + c * q)
  else 0

set_option maxRecDepth 4096 in
lemma piece_sound (n q : ℕ) (hq : 3 ≤ q)
    (h : (piece (1 + (6 - n % 6) % 6) q).testBit n = true) :
    ∃ p q : ℕ, Counted n p q := by
  let c := 1 + (6 - n % 6) % 6
  change (piece c q).testBit n = true at h
  unfold piece at h
  split at h
  next ht =>
    obtain ⟨hq1, hq2⟩ := twins_sound q (by omega) ht
    split at h
    next hc =>
      have hr : n % 6 = 2 := by unfold c at hc; omega
      simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
        decide_eq_true_eq] at h
      have hp : twins.testBit (n + q - 2) = true := by
        refine Eq.trans ?_ h.2
        exact congrArg twins.testBit (by omega)
      obtain ⟨hp1, hp2⟩ := twins_sound (n + q - 2) (by omega) hp
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n + q)] at hp2
      refine ⟨n + q, q, hp2, hq1, by omega, hp1, hq2, ?_⟩
      rw [if_pos hr]
      omega
    next hc =>
      have hr : n % 6 ≠ 2 := by unfold c at hc; omega
      simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
        decide_eq_true_eq] at h
      have hp : twins.testBit (n - c * q - 2) = true := by
        refine Eq.trans ?_ h.2
        exact congrArg twins.testBit (by omega)
      obtain ⟨hp1, hp2⟩ := twins_sound (n - c * q - 2) (by omega) hp
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n - c * q)] at hp2
      refine ⟨n - c * q, q, hp2, hq1, by omega, hp1, hq2, ?_⟩
      rw [if_neg hr]
      change n - c * q + c * q = n
      omega
  next => simp at h

def candidate (i : ℕ) : ℕ := if i = 0 then 3 else 6 * i - 1

set_option maxRecDepth 4096 in
def cover (c : ℕ) : ℕ → ℕ → ℕ
  | 0, i => piece c (candidate i)
  | k + 1, i => cover c k i ||| cover c k (i + 2 ^ k)

set_option maxRecDepth 4096 in
lemma cover_sound (n k i : ℕ)
    (h : (cover (1 + (6 - n % 6) % 6) k i).testBit n = true) :
    ∃ p q : ℕ, Counted n p q := by
  induction k generalizing i with
  | zero =>
    rw [cover] at h
    apply piece_sound n (candidate i) _ h
    unfold candidate
    split <;> omega
  | succ k ih =>
    rw [cover, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (ih i) (ih (i + 2 ^ k))

set_option maxRecDepth 4096 in
def exceptions : ℕ := 2 ^ 46441 ||| 2 ^ 50671 ||| 2 ^ 62371

set_option maxRecDepth 4096 in
def wanted (r : ℕ) : ℕ :=
  ((stripes 6 16 <<< (39996 + r)) &&& (2 ^ 200001 - 1)) &&&
    ((2 ^ 200001 - 1) ^^^ (2 ^ 40001 - 1))

set_option maxRecDepth 4096 in
lemma wanted_hit (n : ℕ) (hl : 40000 < n) (hu : n ≤ 200000) :
    (wanted (n % 6)).testBit n = true := by
  have ha := stripes_hit 6 16 (n / 6 - 6666) (by norm_num; omega) (by omega)
  have he : 6 * (n / 6 - 6666) = n - (39996 + n % 6) := by omega
  rw [he] at ha
  have hb : 39996 + n % 6 ≤ n := by omega
  have hc : n < 200001 := by omega
  have hd : ¬n < 40001 := by omega
  simp [wanted, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, ha, hb, hc, hd]

set_option maxRecDepth 4096 in
def certified (r : ℕ) : Prop :=
  wanted r &&& (cover (1 + (6 - r) % 6) 13 0 ||| exceptions) = wanted r

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma certificate (r : ℕ) (hr : r < 6) : certified r := by
  interval_cases r <;> unfold certified <;> decide +kernel

end OMA.P_oeis_a219157_R1_H2_R2_H1

open OMA.P_oeis_a219157_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a219157_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a219157_R1_H2_R2.H1
  intro n hn hu he
  have hw := wanted_hit n hn hu
  have hc := certificate (n % 6) (Nat.mod_lt _ (by decide))
  unfold certified at hc
  have hh := congrArg (fun x : ℕ => x.testBit n) hc
  simp only [Nat.testBit_and, Nat.testBit_or, hw, Bool.true_and, Bool.or_eq_true] at hh
  rcases hh with h | h
  · exact cover_sound n 13 0 h
  · simp only [exceptions, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    simp only [mem_insert, mem_singleton] at he
    omega

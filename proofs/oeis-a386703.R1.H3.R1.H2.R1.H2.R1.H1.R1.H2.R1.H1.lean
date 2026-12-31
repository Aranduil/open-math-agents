import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# A large prime of the strict partition count

Sources: https://oeis.org/A386703 and https://mathoverflow.net/questions/498447.
The signed convolution identities, packed row criterion and triangular uniqueness
are from the imported reduction oeis-a386703.R1.H3.R1. The modular Newton
iteration follows the idea in PR 338434. See also PR 403566 for a common
prime on the different interval 69 to 614, and the preceding step through
5096 for splitting a packed table in half.

We need no hypotheses on the valuations or common factors of the two counts.
For every index in this step, a prime greater than 16384 divides q(n) and
avoids all three neighbors p(n)-1, p(n), p(n)+1.

E denotes Euler's pentagonal series. Generate candidate coefficients of
1/E(t) and E(t²)/E(t) by doubling precision to 10193 base-B digits. The
iteration is only a way to write down two integers. We certify them by
checking both products against the signed shifts and checking digit bounds.
The factor 404 for 200 shifts in packed_rows fits the ten guard bits.
-/

namespace PartitionWitness

private def B : ℕ := 2 ^ 368
private def keys : List ℤ := (List.range 100).flatMap fun i => [↑(i+1), -((i:ℤ)+1)]
private def shifts : List (ℕ × ℤ) :=
  keys.map fun k => (pentagonal k, (Int.negOnePow k : ℤ))

private def euler (r : ℕ) : ℤ :=
  1 + (shifts.map fun z =>
    if r*z.1 ≤ 10192 then z.2 * ((B ^ (r*z.1) : ℕ) : ℤ) else 0).sum

private def refineInv : ℕ → ℤ
  | 0 => 1
  | d+1 =>
    let m : ℤ := ↑(B ^ min (2^(d+1)) 10193)
    let v := refineInv d
    v * (2 - (euler 1 % m) * v) % m

private def ordinary : ℕ := (refineInv 14).toNat
private def distinct : ℕ := (euler 2 * refineInv 14 % ((B^10193 : ℕ) : ℤ)).toNat

-- A product tree for the factorial removes all primes below the cutoff.
private def chunk : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | d+1, a => chunk d a * chunk d (a + 2^d)

private lemma divides_chunk {l : ℕ} (d a : ℕ) (lo : a < l) (hi : l ≤ a + 2^d) :
    l ∣ chunk d a := by
  induction d generalizing a with
  | zero =>
    rw [chunk]
    rw [pow_zero] at hi
    exact dvd_of_eq (by omega)
  | succ d ih =>
    rw [chunk]
    rw [pow_succ] at hi
    by_cases h : l ≤ a + 2^d
    · exact dvd_mul_of_dvd_left (ih a lo h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

private def W (x : ℕ) : ℕ := chunk 14 0 * x * (x-1) * (x+1)

-- A support test. If every prime divisor of y occurs in W x, raising
-- the gcd to 256 covers every multiplicity that fits below 2^256.
private lemma witness (x y : ℕ) (hy : 0 < y) (hsize : y < 2^256)
    (h : (Nat.gcd y (W x))^256 % y ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ 16384 < l ∧ l ∣ y ∧ ¬ l ∣ x ∧ ¬ l ∣ x-1 ∧ ¬ l ∣ x+1 := by
  let g := Nat.gcd y (W x)
  have hg : g ^ 256 ≠ 0 := pow_ne_zero _ (Nat.gcd_pos_of_pos_left _ hy).ne'
  have hn : ¬ y ∣ g^256 := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  rw [← Nat.factorization_prime_le_iff_dvd hy.ne' hg] at hn
  push Not at hn
  obtain ⟨l, hl, hlt⟩ := hn
  have hd : l ∣ y := (hl.dvd_iff_one_le_factorization hy.ne').mpr (by omega)
  have hmax : y.factorization l < 256 := by
    by_contra! hb
    have hc : l^256 ∣ y := (hl.pow_dvd_iff_le_factorization hy.ne').mpr hb
    exact hsize.not_ge ((Nat.pow_le_pow_left hl.two_le 256).trans (Nat.le_of_dvd hy hc))
  have hbad : ¬ l ∣ W x := by
    intro hb
    have e : l ∣ g := Nat.dvd_gcd hd hb
    have f := (hl.pow_dvd_iff_le_factorization hg).mp (pow_dvd_pow_of_dvd e 256)
    omega
  rw [W, hl.dvd_mul, hl.dvd_mul, hl.dvd_mul] at hbad
  push Not at hbad
  obtain ⟨⟨⟨small, hx⟩, hm⟩, hp⟩ := hbad
  exact ⟨l, hl, lt_of_not_ge (fun he => small (divides_chunk 14 0 hl.pos he)), hd, hx, hm, hp⟩

private def good (n x y : ℕ) : Prop :=
  x ≤ 2^358 ∧ y ≤ 2^252 ∧ (5096 < n → n ≤ 10192 →
    0 < y ∧ (Nat.gcd y (W x))^256 % y ≠ 0)

private def test (n x y : ℕ) : Bool :=
  decide (x ≤ 2^358 ∧ y ≤ 2^252 ∧ (5096 < n → n ≤ 10192 →
    0 < y ∧ (Nat.gcd y (W x))^256 % y ≠ 0))

-- Split both packed sequences in half at each step.
private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, x, y => test a (x % B) (y % B)
  | d+1, a, x, y =>
    let m := B ^ (2^d)
    scan d a (x % m) (y % m) && scan d (a + 2^d) (x / m) (y / m)

private def digit (x i : ℕ) : ℕ := x / B^i % B

private lemma low (x i k : ℕ) (h : i < k) : digit (x % B^k) i = digit x i := by
  unfold digit
  have he : B ^ k = B ^ i * B ^ (k-i) := by
    rw [← pow_add, Nat.add_sub_cancel' h.le]
  rw [he, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))

private lemma high (x i k : ℕ) (h : k ≤ i) : digit (x / B^k) (i-k) = digit x i := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' h]

private lemma sound (d a x y : ℕ) (h : scan d a x y = true)
    (i : ℕ) (hi : i < 2^d) : good (a+i) (digit x i) (digit y i) := by
  induction d generalizing a x y i with
  | zero =>
    rw [pow_zero] at hi
    have h0 : i = 0 := by omega
    rw [h0, Nat.add_zero]
    simp only [digit, pow_zero, Nat.div_one]
    rw [scan, test] at h
    unfold good
    exact of_decide_eq_true h
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases small : i < 2^d
    · have t := ih _ _ _ h.1 i small
      rw [low _ _ _ small, low _ _ _ small] at t
      exact t
    · have t := ih _ _ _ h.2 (i-2^d) (by omega)
      rw [high _ _ _ (le_of_not_gt small), high _ _ _ (le_of_not_gt small),
        add_assoc, Nat.add_sub_cancel' (le_of_not_gt small)] at t
      exact t

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem checked : scan 14 0 ordinary distinct = true := by
  decide +kernel

private lemma checked_at (n : ℕ) (hn : n ≤ 10192) :
    good n (digit ordinary n) (digit distinct n) := by
  have ht := sound 14 0 ordinary distinct checked n (by norm_num; omega)
  rwa [Nat.zero_add] at ht

open OMA.S_oeis_a386703 A386Table

private def row (f : ℕ → ℤ) (n : ℕ) :=
  f n + (shifts.map fun z => if z.1 ≤ n then f (n-z.1) * z.2 else 0).sum

private def unitSeq (n : ℕ) : ℤ := if n = 0 then 1 else 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private lemma first_identity : ∀ n ≤ 10192,
    row (fun i => (digit ordinary i : ℤ)) n = unitSeq n :=
  packed_rows shifts 10192 B ordinary (2^358) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun i hi => (checked_at i hi).1)
    false (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private lemma second_identity : ∀ n ≤ 10192,
    row (fun i => (digit distinct i : ℤ)) n =
      (if n%2=0 then row unitSeq (n/2) else 0) :=
  packed_rows shifts 10192 B distinct (2^252) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun i hi => (checked_at i hi).2.1)
    true (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private lemma tables (n : ℕ) (hn : n ≤ 10192) :
    p n = digit ordinary n ∧ q n = digit distinct n := by
  have sparseEq := sparse_list keys shifts (by decide +kernel) (by decide +kernel) rfl
  have pos : ∀ z ∈ shifts, 0 < z.1 := by decide +kernel
  constructor
  · apply Nat.cast_injective (R := ℤ)
    refine uniqueness shifts pos 10192 (fun i => (p i : ℤ))
      (fun i => (digit ordinary i : ℤ)) ?_ n hn
    intro i hi
    rw [← sparseEq (fun j => (p j : ℤ)) i (by omega), A386Series.p_convolution]
    exact (first_identity i hi).symm
  · apply Nat.cast_injective (R := ℤ)
    refine uniqueness shifts pos 10192 (fun i => (q i : ℤ))
      (fun i => (digit distinct i : ℤ)) ?_ n hn
    intro i hi
    rw [← sparseEq (fun j => (q j : ℤ)) i (by omega), A386Series.q_convolution]
    refine Eq.trans ?_ (second_identity i hi).symm
    by_cases even : i % 2 = 0
    · rw [if_pos even, if_pos even, ← delta_convolution]
      exact sparseEq unitSeq _ (by omega)
    · rw [if_neg even, if_neg even]

/-- A single large prime separates all three exceptional residues simultaneously. -/
theorem large_prime (n : ℕ) (lo : 5096 < n) (hi : n ≤ 10192) :
    ∃ l : ℕ, l.Prime ∧ 16384 < l ∧ l ∣ q n ∧
      ¬ l ∣ p n ∧ ¬ l ∣ p n - 1 ∧ ¬ l ∣ p n + 1 := by
  have h := checked_at n hi
  rw [← (tables n hi).1, ← (tables n hi).2] at h
  obtain ⟨hy, hmod⟩ := h.2.2 lo hi
  exact witness _ _ hy (lt_of_le_of_lt h.2.1 (by decide +kernel)) hmod

end PartitionWitness

open OMA.S_oeis_a386703

theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ _ _ _
  obtain ⟨l, hl, hlarge, hd, hzero, hminus, _⟩ := PartitionWitness.large_prime n lo hi
  refine ⟨l, hl, by omega, hd, ?_⟩
  intro he
  have hp : 1 ≤ p n := Nat.pos_of_ne_zero (fun e => hzero (e.symm ▸ dvd_zero _))
  exact hminus ((Nat.modEq_iff_dvd' hp).mp he.symm)

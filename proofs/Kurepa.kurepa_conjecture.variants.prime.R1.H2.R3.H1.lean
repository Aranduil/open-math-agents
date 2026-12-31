import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R3

/-!
Compute both entries at the dyadic endpoint by splitting into 64-factor blocks.
The polynomial remainder method and segment lemmas are adapted from @lennyRug,
Kurepa.kurepa_conjecture.variants.prime.R1.H2.R2.H1. For this smaller endpoint
the radix needs just over 20 * 64 bits. Only one gcd is required.
-/

namespace OMA.DyadicKurepa
open Kurepa

/-- Product of a+1 through a+n and sum of the n proper prefix products,
including the empty product when n > 0. -/
private def segment (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let r := segment a n; (r.1 * (a + n + 1), r.2 + r.1)

/-- Every prefix reaching the right block contains the entire left block. -/
private def join (u v : ℕ × ℕ) := (u.1 * v.1, u.2 + u.1 * v.2)

private theorem segment_zero (n : ℕ) : segment 0 n = (n.factorial, left_factorial n) := by
  induction n with
  | zero => simp [segment, left_factorial]
  | succ n ih => simp [segment, ih, Nat.factorial_succ, left_factorial, Finset.sum_range_succ,
      Nat.mul_comm]

private theorem segment_add (a m n : ℕ) :
    segment a (m + n) = join (segment a m) (segment (a + m) n) := by
  induction n with
  | zero => simp [segment, join]
  | succ n ih =>
    rw [Nat.add_succ, segment, ih, segment.eq_2 (a + m) n]
    simp only [join, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem segment_congr {a b M : ℕ} (h : a ≡ b [MOD M]) (n : ℕ) :
    (segment a n).1 ≡ (segment b n).1 [MOD M] ∧
    (segment a n).2 ≡ (segment b n).2 [MOD M] := by
  induction n with
  | zero => exact ⟨Nat.ModEq.refl 1, Nat.ModEq.refl 0⟩
  | succ n ih => exact ⟨ih.1.mul ((h.add_right n).add_right 1), ih.2.add ih.1⟩

private theorem segment_bound {a n N : ℕ} (h : a + n ≤ N) :
    (segment a n).1 ≤ N ^ n ∧ (segment a n).2 ≤ (segment a n).1 := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih (by omega)
    rw [segment, pow_succ]
    refine ⟨Nat.mul_le_mul hp h, ?_⟩
    change (segment a n).2 + (segment a n).1 ≤ (segment a n).1 * (a + n + 1)
    by_cases e : n = 0
    · simp [e, segment]
    · have hm := Nat.mul_le_mul_left (segment a n).1 (show 2 ≤ a + n + 1 by omega)
      omega

private def radix : ℕ := 2 ^ 1344
private def packed := segment radix 64

private def tree : ℕ → ℕ → ℕ × ℕ
  | 0, a => (packed.1 % (radix - a), packed.2 % (radix - a))
  | d + 1, a => join (tree d a) (tree d (a + 64 * 2 ^ d))

private theorem tree_eq (d a : ℕ) (h : a + 64 * 2 ^ d ≤ 1048576) :
    tree d a = segment a (64 * 2 ^ d) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, mul_one] at h ⊢
    have hr : 1048576 ^ 64 + 1048576 < radix := by decide +kernel
    obtain ⟨hu, hv⟩ := segment_bound h
    obtain ⟨hc, hd⟩ := segment_congr
      (((Nat.modEq_iff_dvd' (show a ≤ radix by omega)).mpr (dvd_refl _)).symm) 64
    have hb : (segment a 64).1 < radix - a := by omega
    change (packed.1 % (radix - a), packed.2 % (radix - a)) = _
    unfold packed
    rw [show (segment radix 64).1 % (radix - a) = (segment a 64).1 % (radix - a) from hc,
      show (segment radix 64).2 % (radix - a) = (segment a 64).2 % (radix - a) from hd,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (hv.trans_lt hb)]
  | succ d ih =>
    rw [show 64 * 2 ^ (d + 1) = 64 * 2 ^ d + 64 * 2 ^ d by ring] at h ⊢
    rw [tree, ih a (by omega), ih _ (by omega), segment_add]

set_option maxHeartbeats 30000000 in
private theorem endpoint : (tree 14 0).1.gcd (tree 14 0).2 = 2 := by decide +kernel

private theorem decode (n : ℕ) (he : 64 * 2 ^ 14 = n) :
    Nat.gcd n.factorial (left_factorial n) = 2 := by
  have h := endpoint
  rw [tree_eq 14 0 (by decide), he, segment_zero] at h
  exact h

theorem at_twenty : Nat.gcd (1048576).factorial (left_factorial 1048576) = 2 :=
  decode 1048576 (by decide)

end OMA.DyadicKurepa

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R3.H1 :=
  OMA.DyadicKurepa.at_twenty

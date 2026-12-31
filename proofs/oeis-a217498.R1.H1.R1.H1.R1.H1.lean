import OMAReductions.R_oeis_a217498_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a217498_R1_H1_R1_H1_R1_H1

open OMA.S_oeis_a217498
open LucasLehmer LucasLehmer.norm_num_ext

private def candidates : List ℕ := [151, 367, 619, 907, 1231, 1987, 2887, 3391, 3931, 4507, 5119, 6451, 7927, 8719, 9547, 11311, 13219, 15271, 17467, 21031, 22291, 24919, 27691, 29131, 32119, 35251, 36871, 41947, 43711]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 4000000 in
private theorem sieve_tab :
    (List.range 151).all (fun i =>
      !decide (f i % 3 = 1) || candidates.contains (f i) || !decide (f i).Prime) = true := by
  decide +kernel

private theorem sieve (n : ℕ) (hn : n ≤ 150) (hp : (f n).Prime) (hm : f n % 3 = 1) :
    f n ∈ candidates := by
  have hmem : n ∈ List.range 151 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp sieve_tab n hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h with (hne | hcand) | hnp
  · exact absurd hm hne
  · exact List.contains_iff_mem.mp hcand
  · exact absurd hp hnp

private def pow2Mod (e d : ℕ) : ℕ :=
  if e = 0 then 1 % d
  else
    let h := pow2Mod (e / 2) d
    let s := (h * h) % d
    if e % 2 = 0 then s else (2 * s) % d

private lemma pow2Mod_eq (e d : ℕ) : pow2Mod e d = 2 ^ e % d := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold pow2Mod
    split_ifs with he heven
    · simp [he]
    · have hih := ih (e / 2) (by omega)
      have hed : e = 2 * (e / 2) := by omega
      conv_rhs => rw [hed, Nat.mul_comm 2 (e / 2), pow_mul, pow_two, Nat.mul_mod, ← hih]
    · have hih := ih (e / 2) (by omega)
      have hed : e = 2 * (e / 2) + 1 := by omega
      rw [Nat.mul_mod 2 _ d, Nat.mod_mod, hih,
        ← Nat.mul_mod (2 ^ (e / 2)) (2 ^ (e / 2)) d, ← Nat.mul_mod 2 _ d,
        ← pow_two, ← pow_mul, Nat.mul_comm (e / 2) 2, Nat.mul_comm 2 _, ← pow_succ, ← hed]

private lemma divisor_of_pow2Mod (p d : ℕ) (hp : 45 ≤ p) (hd1 : 1 < d) (hd40 : d < 2 ^ 40)
    (hm : pow2Mod p d = 1) : ¬ (2 ^ p - 1).Prime := by
  have hmod : 2 ^ p % d = 1 := (pow2Mod_eq p d).symm.trans hm
  have hp0 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hlt : d < 2 ^ p - 1 := by
    have h40 : 2 ^ 40 + 1 < 2 ^ 41 := by decide
    have h41 : 2 ^ 41 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdvd : d ∣ 2 ^ p - 1 := by
    rw [← Nat.modEq_iff_dvd' hp0]
    change 1 % d = 2 ^ p % d
    rw [Nat.mod_eq_of_lt hd1, hmod]
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | h2
  · omega
  · omega

private def block (p q : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    let z := (block p q x k) ^ 2 + (q - 2)
    ((z >>> p) + (z &&& q)) % q

private theorem advance (p q m i x : ℕ) (hq : q = 2 ^ p - 1) (hx : x = sModNat q m) :
    block p q x i = sModNat q (m + i) := by
  subst q
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [show m + i.succ = (m + i) + 1 from rfl, sModNat, block, ih]
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    exact (modEq_mersenne _ _).symm

private theorem joinBlocks (p q m i x y : ℕ) (hq : q = 2 ^ p - 1)
    (hx : x = sModNat q m) (hy : y = block p q x i) :
    y = sModNat q (m + i) :=
  hy.trans (advance p q m i x hq hx)

private theorem nonzero (p k q y : ℕ) (hp : 3 ≤ p)
    (hk : k = p - 2) (hq : q = 2 ^ p - 1) (hy : y = sModNat q k) (hn : y ≠ 0) :
    ¬ (2 ^ p - 1).Prime := by
  subst k q y
  intro h
  have hh := lucas_lehmer_necessity p hp h
  rw [LucasLehmerTest, residue_eq_zero_iff_sMod_eq_zero p (by omega),
    ← sModNat_eq_sMod p _ (by omega)] at hh
  exact hn (by exact_mod_cast hh)

private def pack {x y : ℕ} (h : x = y) : {v : ℕ // v = y} := ⟨x, h⟩

namespace M2887
private def q : ℕ := (1 <<< 2887) - 1
private theorem modulus : q = 2 ^ 2887 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 2887 q 4 2500} := by
  have h := Eq.refl (block 2887 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 2887 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 2887 q r0.val 385} := by
  have h := Eq.refl (block 2887 q r0.val 385)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 2885 :=
  joinBlocks 2887 q 2500 385 r0.val r1.val modulus h0 r1.property

theorem check : ¬ (2 ^ 2887 - 1 : ℕ).Prime :=
  nonzero 2887 2885 q r1.val (by decide) (by decide) modulus h1 (by decide +kernel)
end M2887

namespace M6451
private def q : ℕ := (1 <<< 6451) - 1
private theorem modulus : q = 2 ^ 6451 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 6451 q 4 2500} := by
  have h := Eq.refl (block 6451 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 6451 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 6451 q r0.val 2500} := by
  have h := Eq.refl (block 6451 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 6451 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 6451 q r1.val 1449} := by
  have h := Eq.refl (block 6451 q r1.val 1449)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 6449 :=
  joinBlocks 6451 q 5000 1449 r1.val r2.val modulus h1 r2.property

theorem check : ¬ (2 ^ 6451 - 1 : ℕ).Prime :=
  nonzero 6451 6449 q r2.val (by decide) (by decide) modulus h2 (by decide +kernel)
end M6451

namespace M7927
private def q : ℕ := (1 <<< 7927) - 1
private theorem modulus : q = 2 ^ 7927 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 7927 q 4 2500} := by
  have h := Eq.refl (block 7927 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 7927 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 7927 q r0.val 2500} := by
  have h := Eq.refl (block 7927 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 7927 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 7927 q r1.val 2500} := by
  have h := Eq.refl (block 7927 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 7927 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 7927 q r2.val 425} := by
  have h := Eq.refl (block 7927 q r2.val 425)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 7925 :=
  joinBlocks 7927 q 7500 425 r2.val r3.val modulus h2 r3.property

theorem check : ¬ (2 ^ 7927 - 1 : ℕ).Prime :=
  nonzero 7927 7925 q r3.val (by decide) (by decide) modulus h3 (by decide +kernel)
end M7927

namespace M13219
private def q : ℕ := (1 <<< 13219) - 1
private theorem modulus : q = 2 ^ 13219 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 13219 q 4 2500} := by
  have h := Eq.refl (block 13219 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 13219 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 13219 q r0.val 2500} := by
  have h := Eq.refl (block 13219 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 13219 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 13219 q r1.val 2500} := by
  have h := Eq.refl (block 13219 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 13219 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 13219 q r2.val 2500} := by
  have h := Eq.refl (block 13219 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 13219 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 13219 q r3.val 2500} := by
  have h := Eq.refl (block 13219 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 13219 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 13219 q r4.val 717} := by
  have h := Eq.refl (block 13219 q r4.val 717)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 13217 :=
  joinBlocks 13219 q 12500 717 r4.val r5.val modulus h4 r5.property

theorem check : ¬ (2 ^ 13219 - 1 : ℕ).Prime :=
  nonzero 13219 13217 q r5.val (by decide) (by decide) modulus h5 (by decide +kernel)
end M13219

namespace M15271
private def q : ℕ := (1 <<< 15271) - 1
private theorem modulus : q = 2 ^ 15271 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 15271 q 4 2500} := by
  have h := Eq.refl (block 15271 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 15271 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 15271 q r0.val 2500} := by
  have h := Eq.refl (block 15271 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 15271 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 15271 q r1.val 2500} := by
  have h := Eq.refl (block 15271 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 15271 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 15271 q r2.val 2500} := by
  have h := Eq.refl (block 15271 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 15271 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 15271 q r3.val 2500} := by
  have h := Eq.refl (block 15271 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 15271 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 15271 q r4.val 2500} := by
  have h := Eq.refl (block 15271 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 15271 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 15271 q r5.val 269} := by
  have h := Eq.refl (block 15271 q r5.val 269)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 15269 :=
  joinBlocks 15271 q 15000 269 r5.val r6.val modulus h5 r6.property

theorem check : ¬ (2 ^ 15271 - 1 : ℕ).Prime :=
  nonzero 15271 15269 q r6.val (by decide) (by decide) modulus h6 (by decide +kernel)
end M15271

namespace M21031
private def q : ℕ := (1 <<< 21031) - 1
private theorem modulus : q = 2 ^ 21031 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 21031 q 4 2500} := by
  have h := Eq.refl (block 21031 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 21031 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 21031 q r0.val 2500} := by
  have h := Eq.refl (block 21031 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 21031 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 21031 q r1.val 2500} := by
  have h := Eq.refl (block 21031 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 21031 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 21031 q r2.val 2500} := by
  have h := Eq.refl (block 21031 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 21031 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 21031 q r3.val 2500} := by
  have h := Eq.refl (block 21031 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 21031 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 21031 q r4.val 2500} := by
  have h := Eq.refl (block 21031 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 21031 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 21031 q r5.val 2500} := by
  have h := Eq.refl (block 21031 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 21031 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 21031 q r6.val 2500} := by
  have h := Eq.refl (block 21031 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 21031 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 21031 q r7.val 1029} := by
  have h := Eq.refl (block 21031 q r7.val 1029)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 21029 :=
  joinBlocks 21031 q 20000 1029 r7.val r8.val modulus h7 r8.property

theorem check : ¬ (2 ^ 21031 - 1 : ℕ).Prime :=
  nonzero 21031 21029 q r8.val (by decide) (by decide) modulus h8 (by decide +kernel)
end M21031

namespace M24919
private def q : ℕ := (1 <<< 24919) - 1
private theorem modulus : q = 2 ^ 24919 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 24919 q 4 2500} := by
  have h := Eq.refl (block 24919 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 24919 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 24919 q r0.val 2500} := by
  have h := Eq.refl (block 24919 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 24919 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 24919 q r1.val 2500} := by
  have h := Eq.refl (block 24919 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 24919 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 24919 q r2.val 2500} := by
  have h := Eq.refl (block 24919 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 24919 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 24919 q r3.val 2500} := by
  have h := Eq.refl (block 24919 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 24919 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 24919 q r4.val 2500} := by
  have h := Eq.refl (block 24919 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 24919 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 24919 q r5.val 2500} := by
  have h := Eq.refl (block 24919 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 24919 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 24919 q r6.val 2500} := by
  have h := Eq.refl (block 24919 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 24919 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 24919 q r7.val 2500} := by
  have h := Eq.refl (block 24919 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 24919 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 24919 q r8.val 2417} := by
  have h := Eq.refl (block 24919 q r8.val 2417)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 24917 :=
  joinBlocks 24919 q 22500 2417 r8.val r9.val modulus h8 r9.property

theorem check : ¬ (2 ^ 24919 - 1 : ℕ).Prime :=
  nonzero 24919 24917 q r9.val (by decide) (by decide) modulus h9 (by decide +kernel)
end M24919

namespace M27691
private def q : ℕ := (1 <<< 27691) - 1
private theorem modulus : q = 2 ^ 27691 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 27691 q 4 2500} := by
  have h := Eq.refl (block 27691 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 27691 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 27691 q r0.val 2500} := by
  have h := Eq.refl (block 27691 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 27691 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 27691 q r1.val 2500} := by
  have h := Eq.refl (block 27691 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 27691 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 27691 q r2.val 2500} := by
  have h := Eq.refl (block 27691 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 27691 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 27691 q r3.val 2500} := by
  have h := Eq.refl (block 27691 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 27691 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 27691 q r4.val 2500} := by
  have h := Eq.refl (block 27691 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 27691 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 27691 q r5.val 2500} := by
  have h := Eq.refl (block 27691 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 27691 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 27691 q r6.val 2500} := by
  have h := Eq.refl (block 27691 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 27691 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 27691 q r7.val 2500} := by
  have h := Eq.refl (block 27691 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 27691 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 27691 q r8.val 2500} := by
  have h := Eq.refl (block 27691 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 27691 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 27691 q r9.val 2500} := by
  have h := Eq.refl (block 27691 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 27691 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 27691 q r10.val 189} := by
  have h := Eq.refl (block 27691 q r10.val 189)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 27689 :=
  joinBlocks 27691 q 27500 189 r10.val r11.val modulus h10 r11.property

theorem check : ¬ (2 ^ 27691 - 1 : ℕ).Prime :=
  nonzero 27691 27689 q r11.val (by decide) (by decide) modulus h11 (by decide +kernel)
end M27691

namespace M32119
private def q : ℕ := (1 <<< 32119) - 1
private theorem modulus : q = 2 ^ 32119 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 32119 q 4 2500} := by
  have h := Eq.refl (block 32119 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 32119 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 32119 q r0.val 2500} := by
  have h := Eq.refl (block 32119 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 32119 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 32119 q r1.val 2500} := by
  have h := Eq.refl (block 32119 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 32119 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 32119 q r2.val 2500} := by
  have h := Eq.refl (block 32119 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 32119 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 32119 q r3.val 2500} := by
  have h := Eq.refl (block 32119 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 32119 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 32119 q r4.val 2500} := by
  have h := Eq.refl (block 32119 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 32119 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 32119 q r5.val 2500} := by
  have h := Eq.refl (block 32119 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 32119 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 32119 q r6.val 2500} := by
  have h := Eq.refl (block 32119 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 32119 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 32119 q r7.val 2500} := by
  have h := Eq.refl (block 32119 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 32119 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 32119 q r8.val 2500} := by
  have h := Eq.refl (block 32119 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 32119 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 32119 q r9.val 2500} := by
  have h := Eq.refl (block 32119 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 32119 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 32119 q r10.val 2500} := by
  have h := Eq.refl (block 32119 q r10.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 30000 :=
  joinBlocks 32119 q 27500 2500 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 32119 q r11.val 2117} := by
  have h := Eq.refl (block 32119 q r11.val 2117)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 32117 :=
  joinBlocks 32119 q 30000 2117 r11.val r12.val modulus h11 r12.property

theorem check : ¬ (2 ^ 32119 - 1 : ℕ).Prime :=
  nonzero 32119 32117 q r12.val (by decide) (by decide) modulus h12 (by decide +kernel)
end M32119

namespace M36871
private def q : ℕ := (1 <<< 36871) - 1
private theorem modulus : q = 2 ^ 36871 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 36871 q 4 2500} := by
  have h := Eq.refl (block 36871 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 36871 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 36871 q r0.val 2500} := by
  have h := Eq.refl (block 36871 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 36871 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 36871 q r1.val 2500} := by
  have h := Eq.refl (block 36871 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 36871 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 36871 q r2.val 2500} := by
  have h := Eq.refl (block 36871 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 36871 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 36871 q r3.val 2500} := by
  have h := Eq.refl (block 36871 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 36871 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 36871 q r4.val 2500} := by
  have h := Eq.refl (block 36871 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 36871 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 36871 q r5.val 2500} := by
  have h := Eq.refl (block 36871 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 36871 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 36871 q r6.val 2500} := by
  have h := Eq.refl (block 36871 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 36871 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 36871 q r7.val 2500} := by
  have h := Eq.refl (block 36871 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 36871 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 36871 q r8.val 2500} := by
  have h := Eq.refl (block 36871 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 36871 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 36871 q r9.val 2500} := by
  have h := Eq.refl (block 36871 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 36871 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 36871 q r10.val 2500} := by
  have h := Eq.refl (block 36871 q r10.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 30000 :=
  joinBlocks 36871 q 27500 2500 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 36871 q r11.val 2500} := by
  have h := Eq.refl (block 36871 q r11.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 32500 :=
  joinBlocks 36871 q 30000 2500 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 36871 q r12.val 2500} := by
  have h := Eq.refl (block 36871 q r12.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 35000 :=
  joinBlocks 36871 q 32500 2500 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 36871 q r13.val 1869} := by
  have h := Eq.refl (block 36871 q r13.val 1869)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 36869 :=
  joinBlocks 36871 q 35000 1869 r13.val r14.val modulus h13 r14.property

theorem check : ¬ (2 ^ 36871 - 1 : ℕ).Prime :=
  nonzero 36871 36869 q r14.val (by decide) (by decide) modulus h14 (by decide +kernel)
end M36871

namespace M41947
private def q : ℕ := (1 <<< 41947) - 1
private theorem modulus : q = 2 ^ 41947 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 41947 q 4 2500} := by
  have h := Eq.refl (block 41947 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 41947 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 41947 q r0.val 2500} := by
  have h := Eq.refl (block 41947 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 41947 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 41947 q r1.val 2500} := by
  have h := Eq.refl (block 41947 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 41947 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 41947 q r2.val 2500} := by
  have h := Eq.refl (block 41947 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 41947 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 41947 q r3.val 2500} := by
  have h := Eq.refl (block 41947 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 41947 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 41947 q r4.val 2500} := by
  have h := Eq.refl (block 41947 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 41947 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 41947 q r5.val 2500} := by
  have h := Eq.refl (block 41947 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 41947 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 41947 q r6.val 2500} := by
  have h := Eq.refl (block 41947 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 41947 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 41947 q r7.val 2500} := by
  have h := Eq.refl (block 41947 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 41947 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 41947 q r8.val 2500} := by
  have h := Eq.refl (block 41947 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 41947 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 41947 q r9.val 2500} := by
  have h := Eq.refl (block 41947 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 41947 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 41947 q r10.val 2500} := by
  have h := Eq.refl (block 41947 q r10.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 30000 :=
  joinBlocks 41947 q 27500 2500 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 41947 q r11.val 2500} := by
  have h := Eq.refl (block 41947 q r11.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 32500 :=
  joinBlocks 41947 q 30000 2500 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 41947 q r12.val 2500} := by
  have h := Eq.refl (block 41947 q r12.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 35000 :=
  joinBlocks 41947 q 32500 2500 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 41947 q r13.val 2500} := by
  have h := Eq.refl (block 41947 q r13.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 37500 :=
  joinBlocks 41947 q 35000 2500 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 41947 q r14.val 2500} := by
  have h := Eq.refl (block 41947 q r14.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 40000 :=
  joinBlocks 41947 q 37500 2500 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 41947 q r15.val 1945} := by
  have h := Eq.refl (block 41947 q r15.val 1945)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 41945 :=
  joinBlocks 41947 q 40000 1945 r15.val r16.val modulus h15 r16.property

theorem check : ¬ (2 ^ 41947 - 1 : ℕ).Prime :=
  nonzero 41947 41945 q r16.val (by decide) (by decide) modulus h16 (by decide +kernel)
end M41947

namespace M43711
private def q : ℕ := (1 <<< 43711) - 1
private theorem modulus : q = 2 ^ 43711 - 1 := by rw [q, Nat.shiftLeft_eq, one_mul]
private theorem init : 4 = sModNat q 0 := by rw [sModNat]; decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 43711 q 4 2500} := by
  have h := Eq.refl (block 43711 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 43711 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 43711 q r0.val 2500} := by
  have h := Eq.refl (block 43711 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 43711 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 43711 q r1.val 2500} := by
  have h := Eq.refl (block 43711 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 43711 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 43711 q r2.val 2500} := by
  have h := Eq.refl (block 43711 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 43711 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 43711 q r3.val 2500} := by
  have h := Eq.refl (block 43711 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 43711 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 43711 q r4.val 2500} := by
  have h := Eq.refl (block 43711 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 43711 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 43711 q r5.val 2500} := by
  have h := Eq.refl (block 43711 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 43711 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 43711 q r6.val 2500} := by
  have h := Eq.refl (block 43711 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 43711 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 43711 q r7.val 2500} := by
  have h := Eq.refl (block 43711 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 43711 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 43711 q r8.val 2500} := by
  have h := Eq.refl (block 43711 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 43711 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 43711 q r9.val 2500} := by
  have h := Eq.refl (block 43711 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 43711 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 43711 q r10.val 2500} := by
  have h := Eq.refl (block 43711 q r10.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 30000 :=
  joinBlocks 43711 q 27500 2500 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 43711 q r11.val 2500} := by
  have h := Eq.refl (block 43711 q r11.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 32500 :=
  joinBlocks 43711 q 30000 2500 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 43711 q r12.val 2500} := by
  have h := Eq.refl (block 43711 q r12.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 35000 :=
  joinBlocks 43711 q 32500 2500 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 43711 q r13.val 2500} := by
  have h := Eq.refl (block 43711 q r13.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 37500 :=
  joinBlocks 43711 q 35000 2500 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 43711 q r14.val 2500} := by
  have h := Eq.refl (block 43711 q r14.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 40000 :=
  joinBlocks 43711 q 37500 2500 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 43711 q r15.val 2500} := by
  have h := Eq.refl (block 43711 q r15.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 42500 :=
  joinBlocks 43711 q 40000 2500 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 43711 q r16.val 1209} := by
  have h := Eq.refl (block 43711 q r16.val 1209)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 43709 :=
  joinBlocks 43711 q 42500 1209 r16.val r17.val modulus h16 r17.property

theorem check : ¬ (2 ^ 43711 - 1 : ℕ).Prime :=
  nonzero 43711 43709 q r17.val (by decide) (by decide) modulus h17 (by decide +kernel)
end M43711

theorem solve_all (n : ℕ) (hn : n ≤ 150) (hp : (f n).Prime) (hm : f n % 3 = 1) :
    ¬ (2 ^ f n - 1).Prime := by
  have h := sieve n hn hp hm
  generalize f n = p at h ⊢
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact divisor_of_pow2Mod 151 18121 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 367 12479 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 619 110183 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 907 1170031 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 1231 531793 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 1987 67559 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M2887.check
  · exact divisor_of_pow2Mod 3391 298409 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 3931 2618047 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 4507 21381209 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 5119 82978991 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M6451.check
  · exact M7927.check
  · exact divisor_of_pow2Mod 8719 2877271 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 9547 631801367 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact divisor_of_pow2Mod 11311 1470431 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M13219.check
  · exact M15271.check
  · exact divisor_of_pow2Mod 17467 461527327073 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M21031.check
  · exact divisor_of_pow2Mod 22291 135573863 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M24919.check
  · exact M27691.check
  · exact divisor_of_pow2Mod 29131 313216513 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M32119.check
  · exact divisor_of_pow2Mod 35251 36379033 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact M36871.check
  · exact M41947.check
  · exact M43711.check

end OMA.P_oeis_a217498_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a217498_R1_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a217498_R1_H1_R1_H1_R1_H1.solve_all

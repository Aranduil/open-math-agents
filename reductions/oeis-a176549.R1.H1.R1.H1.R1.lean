import OMAReductions.R_oeis_a176549_R1_H1_R1

-- Reduction oeis-a176549.R1.H1.R1.H1.R1 of the finite branch of A176549
-- Credit: @ErwinTxp
-- Source: https://oeis.org/A176549 (substitution n = 3m).
-- Numerical witnesses from https://www.mersenne.org/report_exponent/?exp_lo=1297
-- with exp_lo replaced by each exponent. All witnesses are checked in Lean.
-- The shorter Lucas-Lehmer checks use the block argument of our earlier
-- A243957 proof (https://github.com/lefttosolve2/open-math-agents/pull/390218).
-- Source: https://oeis.org/A243957. Bounded branch n = 3 mod 6.
-- Among 116 admissible indices, 60 exponents are composite. Of the other 56,
-- 43 Mersenne numbers have explicit proper divisors and four pass a direct
-- nonzero-residue check. H1 isolates the shortest remaining calculation.
-- H2 to H4 distribute the other eight computations by estimated cost.

namespace OMA.R_oeis_a176549_R1_H1_R1_H1_R1

def H1 : Prop :=
  LucasLehmer.norm_num_ext.sModNat (2^375841 - 1) (375841 - 2) ≠ 0

def H2 : Prop :=
  LucasLehmer.norm_num_ext.sModNat (2^511057 - 1) (511057 - 2) ≠ 0 ∧
  LucasLehmer.norm_num_ext.sModNat (2^723601 - 1) (723601 - 2) ≠ 0 ∧
  LucasLehmer.norm_num_ext.sModNat (2^1702009 - 1) (1702009 - 2) ≠ 0

def H3 : Prop :=
  LucasLehmer.norm_num_ext.sModNat (2^687961 - 1) (687961 - 2) ≠ 0 ∧
  LucasLehmer.norm_num_ext.sModNat (2^1297657 - 1) (1297657 - 2) ≠ 0 ∧
  LucasLehmer.norm_num_ext.sModNat (2^1326817 - 1) (1326817 - 2) ≠ 0

def H4 : Prop :=
  LucasLehmer.norm_num_ext.sModNat (2^1288009 - 1) (1288009 - 2) ≠ 0 ∧
  LucasLehmer.norm_num_ext.sModNat (2^1540009 - 1) (1540009 - 2) ≠ 0

open LucasLehmer LucasLehmer.norm_num_ext

/-- The p-bit fold below replaces reduction of a double-length number
    by a shift, a mask, and reduction of a sum of two shorter numbers.
    Its correctness is Mathlib's modEq_mersenne. -/
private def block (p q : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    let z := (block p q x k)^2 + (q-2)
    ((z >>> p) + (z &&& q)) % q

private theorem advance (p q m i x : ℕ) (hq : q = 2^p-1) (hx : x = sModNat q m) :
    block p q x i = sModNat q (m+i) := by
  subst q
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [show m + i.succ = (m+i)+1 from rfl, sModNat, block, ih]
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    exact (modEq_mersenne _ _).symm

private theorem joinBlocks (p q m i x y : ℕ) (hq : q = 2^p-1)
    (hx : x = sModNat q m) (hy : y = block p q x i) :
    y = sModNat q (m+i) :=
  hy.trans (advance p q m i x hq hx)

private theorem nonzero (p k q y : ℕ) (hp : 3 ≤ p)
    (hk : k = p - 2) (hq : q = 2^p-1) (hy : y = sModNat q k) (hn : y ≠ 0) :
    ¬ (2^p-1).Prime := by
  subst k q y
  intro h
  have hh := lucas_lehmer_necessity p hp h
  rw [LucasLehmerTest, residue_eq_zero_iff_sMod_eq_zero p (by omega),
    ← sModNat_eq_sMod p _ (by omega)] at hh
  exact hn (by exact_mod_cast hh)

/-- Keep the value as a literal so later blocks only refer to their
    own input. The equality justifying each value is checked by Lean. -/
private def pack {x y : ℕ} (h : x = y) : {v : ℕ // v = y} := ⟨x,h⟩

namespace M34057

private def q : ℕ := (1 <<< 34057) - 1
private theorem modulus : q = 2^34057-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 34057 q 4 3100} := by
  have h := Eq.refl (block 34057 q 4 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 3100 :=
  joinBlocks 34057 q 0 3100 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 34057 q r0.val 3100} := by
  have h := Eq.refl (block 34057 q r0.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 6200 :=
  joinBlocks 34057 q 3100 3100 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 34057 q r1.val 3100} := by
  have h := Eq.refl (block 34057 q r1.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 9300 :=
  joinBlocks 34057 q 6200 3100 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 34057 q r2.val 3100} := by
  have h := Eq.refl (block 34057 q r2.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 12400 :=
  joinBlocks 34057 q 9300 3100 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 34057 q r3.val 3100} := by
  have h := Eq.refl (block 34057 q r3.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 15500 :=
  joinBlocks 34057 q 12400 3100 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 34057 q r4.val 3100} := by
  have h := Eq.refl (block 34057 q r4.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 18600 :=
  joinBlocks 34057 q 15500 3100 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 34057 q r5.val 3100} := by
  have h := Eq.refl (block 34057 q r5.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 21700 :=
  joinBlocks 34057 q 18600 3100 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 34057 q r6.val 3100} := by
  have h := Eq.refl (block 34057 q r6.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 24800 :=
  joinBlocks 34057 q 21700 3100 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 34057 q r7.val 3100} := by
  have h := Eq.refl (block 34057 q r7.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 27900 :=
  joinBlocks 34057 q 24800 3100 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 34057 q r8.val 3100} := by
  have h := Eq.refl (block 34057 q r8.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 31000 :=
  joinBlocks 34057 q 27900 3100 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 34057 q r9.val 3055} := by
  have h := Eq.refl (block 34057 q r9.val 3055)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 34055 :=
  joinBlocks 34057 q 31000 3055 r9.val r10.val modulus h9 r10.property

private theorem check : ¬ (2^34057-1 : ℕ).Prime :=
  nonzero 34057 34055 q r10.val (by decide) (by decide) modulus h10 (by decide +kernel)

end M34057

namespace M47737

private def q : ℕ := (1 <<< 47737) - 1
private theorem modulus : q = 2^47737-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 47737 q 4 3100} := by
  have h := Eq.refl (block 47737 q 4 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 3100 :=
  joinBlocks 47737 q 0 3100 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 47737 q r0.val 3100} := by
  have h := Eq.refl (block 47737 q r0.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 6200 :=
  joinBlocks 47737 q 3100 3100 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 47737 q r1.val 3100} := by
  have h := Eq.refl (block 47737 q r1.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 9300 :=
  joinBlocks 47737 q 6200 3100 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 47737 q r2.val 3100} := by
  have h := Eq.refl (block 47737 q r2.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 12400 :=
  joinBlocks 47737 q 9300 3100 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 47737 q r3.val 3100} := by
  have h := Eq.refl (block 47737 q r3.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 15500 :=
  joinBlocks 47737 q 12400 3100 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 47737 q r4.val 3100} := by
  have h := Eq.refl (block 47737 q r4.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 18600 :=
  joinBlocks 47737 q 15500 3100 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 47737 q r5.val 3100} := by
  have h := Eq.refl (block 47737 q r5.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 21700 :=
  joinBlocks 47737 q 18600 3100 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 47737 q r6.val 3100} := by
  have h := Eq.refl (block 47737 q r6.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 24800 :=
  joinBlocks 47737 q 21700 3100 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 47737 q r7.val 3100} := by
  have h := Eq.refl (block 47737 q r7.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 27900 :=
  joinBlocks 47737 q 24800 3100 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 47737 q r8.val 3100} := by
  have h := Eq.refl (block 47737 q r8.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 31000 :=
  joinBlocks 47737 q 27900 3100 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 47737 q r9.val 3100} := by
  have h := Eq.refl (block 47737 q r9.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 34100 :=
  joinBlocks 47737 q 31000 3100 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 47737 q r10.val 3100} := by
  have h := Eq.refl (block 47737 q r10.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 37200 :=
  joinBlocks 47737 q 34100 3100 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 47737 q r11.val 3100} := by
  have h := Eq.refl (block 47737 q r11.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 40300 :=
  joinBlocks 47737 q 37200 3100 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 47737 q r12.val 3100} := by
  have h := Eq.refl (block 47737 q r12.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 43400 :=
  joinBlocks 47737 q 40300 3100 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 47737 q r13.val 3100} := by
  have h := Eq.refl (block 47737 q r13.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 46500 :=
  joinBlocks 47737 q 43400 3100 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 47737 q r14.val 1235} := by
  have h := Eq.refl (block 47737 q r14.val 1235)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 47735 :=
  joinBlocks 47737 q 46500 1235 r14.val r15.val modulus h14 r15.property

private theorem check : ¬ (2^47737-1 : ℕ).Prime :=
  nonzero 47737 47735 q r15.val (by decide) (by decide) modulus h15 (by decide +kernel)

end M47737

namespace M84457

private def q : ℕ := (1 <<< 84457) - 1
private theorem modulus : q = 2^84457-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 84457 q 4 3100} := by
  have h := Eq.refl (block 84457 q 4 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 3100 :=
  joinBlocks 84457 q 0 3100 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 84457 q r0.val 3100} := by
  have h := Eq.refl (block 84457 q r0.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 6200 :=
  joinBlocks 84457 q 3100 3100 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 84457 q r1.val 3100} := by
  have h := Eq.refl (block 84457 q r1.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 9300 :=
  joinBlocks 84457 q 6200 3100 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 84457 q r2.val 3100} := by
  have h := Eq.refl (block 84457 q r2.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 12400 :=
  joinBlocks 84457 q 9300 3100 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 84457 q r3.val 3100} := by
  have h := Eq.refl (block 84457 q r3.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 15500 :=
  joinBlocks 84457 q 12400 3100 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 84457 q r4.val 3100} := by
  have h := Eq.refl (block 84457 q r4.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 18600 :=
  joinBlocks 84457 q 15500 3100 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 84457 q r5.val 3100} := by
  have h := Eq.refl (block 84457 q r5.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 21700 :=
  joinBlocks 84457 q 18600 3100 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 84457 q r6.val 3100} := by
  have h := Eq.refl (block 84457 q r6.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 24800 :=
  joinBlocks 84457 q 21700 3100 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 84457 q r7.val 3100} := by
  have h := Eq.refl (block 84457 q r7.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 27900 :=
  joinBlocks 84457 q 24800 3100 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 84457 q r8.val 3100} := by
  have h := Eq.refl (block 84457 q r8.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 31000 :=
  joinBlocks 84457 q 27900 3100 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 84457 q r9.val 3100} := by
  have h := Eq.refl (block 84457 q r9.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 34100 :=
  joinBlocks 84457 q 31000 3100 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 84457 q r10.val 3100} := by
  have h := Eq.refl (block 84457 q r10.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 37200 :=
  joinBlocks 84457 q 34100 3100 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 84457 q r11.val 3100} := by
  have h := Eq.refl (block 84457 q r11.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 40300 :=
  joinBlocks 84457 q 37200 3100 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 84457 q r12.val 3100} := by
  have h := Eq.refl (block 84457 q r12.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 43400 :=
  joinBlocks 84457 q 40300 3100 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 84457 q r13.val 3100} := by
  have h := Eq.refl (block 84457 q r13.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 46500 :=
  joinBlocks 84457 q 43400 3100 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 84457 q r14.val 3100} := by
  have h := Eq.refl (block 84457 q r14.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 49600 :=
  joinBlocks 84457 q 46500 3100 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 84457 q r15.val 3100} := by
  have h := Eq.refl (block 84457 q r15.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 52700 :=
  joinBlocks 84457 q 49600 3100 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 84457 q r16.val 3100} := by
  have h := Eq.refl (block 84457 q r16.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 55800 :=
  joinBlocks 84457 q 52700 3100 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r18 : {v : ℕ // v = block 84457 q r17.val 3100} := by
  have h := Eq.refl (block 84457 q r17.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 58900 :=
  joinBlocks 84457 q 55800 3100 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r19 : {v : ℕ // v = block 84457 q r18.val 3100} := by
  have h := Eq.refl (block 84457 q r18.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 62000 :=
  joinBlocks 84457 q 58900 3100 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r20 : {v : ℕ // v = block 84457 q r19.val 3100} := by
  have h := Eq.refl (block 84457 q r19.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 65100 :=
  joinBlocks 84457 q 62000 3100 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r21 : {v : ℕ // v = block 84457 q r20.val 3100} := by
  have h := Eq.refl (block 84457 q r20.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 68200 :=
  joinBlocks 84457 q 65100 3100 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r22 : {v : ℕ // v = block 84457 q r21.val 3100} := by
  have h := Eq.refl (block 84457 q r21.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 71300 :=
  joinBlocks 84457 q 68200 3100 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r23 : {v : ℕ // v = block 84457 q r22.val 3100} := by
  have h := Eq.refl (block 84457 q r22.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 74400 :=
  joinBlocks 84457 q 71300 3100 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r24 : {v : ℕ // v = block 84457 q r23.val 3100} := by
  have h := Eq.refl (block 84457 q r23.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 77500 :=
  joinBlocks 84457 q 74400 3100 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r25 : {v : ℕ // v = block 84457 q r24.val 3100} := by
  have h := Eq.refl (block 84457 q r24.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 80600 :=
  joinBlocks 84457 q 77500 3100 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r26 : {v : ℕ // v = block 84457 q r25.val 3100} := by
  have h := Eq.refl (block 84457 q r25.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 83700 :=
  joinBlocks 84457 q 80600 3100 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r27 : {v : ℕ // v = block 84457 q r26.val 755} := by
  have h := Eq.refl (block 84457 q r26.val 755)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 84455 :=
  joinBlocks 84457 q 83700 755 r26.val r27.val modulus h26 r27.property

private theorem check : ¬ (2^84457-1 : ℕ).Prime :=
  nonzero 84457 84455 q r27.val (by decide) (by decide) modulus h27 (by decide +kernel)

end M84457

namespace M113761

private def q : ℕ := (1 <<< 113761) - 1
private theorem modulus : q = 2^113761-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 113761 q 4 2500} := by
  have h := Eq.refl (block 113761 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 113761 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 113761 q r0.val 2500} := by
  have h := Eq.refl (block 113761 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 113761 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 113761 q r1.val 2500} := by
  have h := Eq.refl (block 113761 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 113761 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 113761 q r2.val 2500} := by
  have h := Eq.refl (block 113761 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 113761 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 113761 q r3.val 2500} := by
  have h := Eq.refl (block 113761 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 113761 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 113761 q r4.val 2500} := by
  have h := Eq.refl (block 113761 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 113761 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 113761 q r5.val 2500} := by
  have h := Eq.refl (block 113761 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 113761 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 113761 q r6.val 2500} := by
  have h := Eq.refl (block 113761 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 113761 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 113761 q r7.val 2500} := by
  have h := Eq.refl (block 113761 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 113761 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 113761 q r8.val 2500} := by
  have h := Eq.refl (block 113761 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 113761 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 113761 q r9.val 2500} := by
  have h := Eq.refl (block 113761 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 113761 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 113761 q r10.val 2500} := by
  have h := Eq.refl (block 113761 q r10.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 30000 :=
  joinBlocks 113761 q 27500 2500 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 113761 q r11.val 2500} := by
  have h := Eq.refl (block 113761 q r11.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 32500 :=
  joinBlocks 113761 q 30000 2500 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 113761 q r12.val 2500} := by
  have h := Eq.refl (block 113761 q r12.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 35000 :=
  joinBlocks 113761 q 32500 2500 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 113761 q r13.val 2500} := by
  have h := Eq.refl (block 113761 q r13.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 37500 :=
  joinBlocks 113761 q 35000 2500 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 113761 q r14.val 2500} := by
  have h := Eq.refl (block 113761 q r14.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 40000 :=
  joinBlocks 113761 q 37500 2500 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 113761 q r15.val 2500} := by
  have h := Eq.refl (block 113761 q r15.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 42500 :=
  joinBlocks 113761 q 40000 2500 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 113761 q r16.val 2500} := by
  have h := Eq.refl (block 113761 q r16.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 45000 :=
  joinBlocks 113761 q 42500 2500 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r18 : {v : ℕ // v = block 113761 q r17.val 2500} := by
  have h := Eq.refl (block 113761 q r17.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 47500 :=
  joinBlocks 113761 q 45000 2500 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r19 : {v : ℕ // v = block 113761 q r18.val 2500} := by
  have h := Eq.refl (block 113761 q r18.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 50000 :=
  joinBlocks 113761 q 47500 2500 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r20 : {v : ℕ // v = block 113761 q r19.val 2500} := by
  have h := Eq.refl (block 113761 q r19.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 52500 :=
  joinBlocks 113761 q 50000 2500 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r21 : {v : ℕ // v = block 113761 q r20.val 2500} := by
  have h := Eq.refl (block 113761 q r20.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 55000 :=
  joinBlocks 113761 q 52500 2500 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r22 : {v : ℕ // v = block 113761 q r21.val 2500} := by
  have h := Eq.refl (block 113761 q r21.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 57500 :=
  joinBlocks 113761 q 55000 2500 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r23 : {v : ℕ // v = block 113761 q r22.val 2500} := by
  have h := Eq.refl (block 113761 q r22.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 60000 :=
  joinBlocks 113761 q 57500 2500 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r24 : {v : ℕ // v = block 113761 q r23.val 2500} := by
  have h := Eq.refl (block 113761 q r23.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 62500 :=
  joinBlocks 113761 q 60000 2500 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r25 : {v : ℕ // v = block 113761 q r24.val 2500} := by
  have h := Eq.refl (block 113761 q r24.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 65000 :=
  joinBlocks 113761 q 62500 2500 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r26 : {v : ℕ // v = block 113761 q r25.val 2500} := by
  have h := Eq.refl (block 113761 q r25.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 67500 :=
  joinBlocks 113761 q 65000 2500 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r27 : {v : ℕ // v = block 113761 q r26.val 2500} := by
  have h := Eq.refl (block 113761 q r26.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 70000 :=
  joinBlocks 113761 q 67500 2500 r26.val r27.val modulus h26 r27.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r28 : {v : ℕ // v = block 113761 q r27.val 2500} := by
  have h := Eq.refl (block 113761 q r27.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h28 : r28.val = sModNat q 72500 :=
  joinBlocks 113761 q 70000 2500 r27.val r28.val modulus h27 r28.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r29 : {v : ℕ // v = block 113761 q r28.val 2500} := by
  have h := Eq.refl (block 113761 q r28.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h29 : r29.val = sModNat q 75000 :=
  joinBlocks 113761 q 72500 2500 r28.val r29.val modulus h28 r29.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r30 : {v : ℕ // v = block 113761 q r29.val 2500} := by
  have h := Eq.refl (block 113761 q r29.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h30 : r30.val = sModNat q 77500 :=
  joinBlocks 113761 q 75000 2500 r29.val r30.val modulus h29 r30.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r31 : {v : ℕ // v = block 113761 q r30.val 2500} := by
  have h := Eq.refl (block 113761 q r30.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h31 : r31.val = sModNat q 80000 :=
  joinBlocks 113761 q 77500 2500 r30.val r31.val modulus h30 r31.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r32 : {v : ℕ // v = block 113761 q r31.val 2500} := by
  have h := Eq.refl (block 113761 q r31.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h32 : r32.val = sModNat q 82500 :=
  joinBlocks 113761 q 80000 2500 r31.val r32.val modulus h31 r32.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r33 : {v : ℕ // v = block 113761 q r32.val 2500} := by
  have h := Eq.refl (block 113761 q r32.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h33 : r33.val = sModNat q 85000 :=
  joinBlocks 113761 q 82500 2500 r32.val r33.val modulus h32 r33.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r34 : {v : ℕ // v = block 113761 q r33.val 2500} := by
  have h := Eq.refl (block 113761 q r33.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h34 : r34.val = sModNat q 87500 :=
  joinBlocks 113761 q 85000 2500 r33.val r34.val modulus h33 r34.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r35 : {v : ℕ // v = block 113761 q r34.val 2500} := by
  have h := Eq.refl (block 113761 q r34.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h35 : r35.val = sModNat q 90000 :=
  joinBlocks 113761 q 87500 2500 r34.val r35.val modulus h34 r35.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r36 : {v : ℕ // v = block 113761 q r35.val 2500} := by
  have h := Eq.refl (block 113761 q r35.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h36 : r36.val = sModNat q 92500 :=
  joinBlocks 113761 q 90000 2500 r35.val r36.val modulus h35 r36.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r37 : {v : ℕ // v = block 113761 q r36.val 2500} := by
  have h := Eq.refl (block 113761 q r36.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h37 : r37.val = sModNat q 95000 :=
  joinBlocks 113761 q 92500 2500 r36.val r37.val modulus h36 r37.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r38 : {v : ℕ // v = block 113761 q r37.val 2500} := by
  have h := Eq.refl (block 113761 q r37.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h38 : r38.val = sModNat q 97500 :=
  joinBlocks 113761 q 95000 2500 r37.val r38.val modulus h37 r38.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r39 : {v : ℕ // v = block 113761 q r38.val 2500} := by
  have h := Eq.refl (block 113761 q r38.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h39 : r39.val = sModNat q 100000 :=
  joinBlocks 113761 q 97500 2500 r38.val r39.val modulus h38 r39.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r40 : {v : ℕ // v = block 113761 q r39.val 2500} := by
  have h := Eq.refl (block 113761 q r39.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h40 : r40.val = sModNat q 102500 :=
  joinBlocks 113761 q 100000 2500 r39.val r40.val modulus h39 r40.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r41 : {v : ℕ // v = block 113761 q r40.val 2500} := by
  have h := Eq.refl (block 113761 q r40.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h41 : r41.val = sModNat q 105000 :=
  joinBlocks 113761 q 102500 2500 r40.val r41.val modulus h40 r41.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r42 : {v : ℕ // v = block 113761 q r41.val 2500} := by
  have h := Eq.refl (block 113761 q r41.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h42 : r42.val = sModNat q 107500 :=
  joinBlocks 113761 q 105000 2500 r41.val r42.val modulus h41 r42.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r43 : {v : ℕ // v = block 113761 q r42.val 2500} := by
  have h := Eq.refl (block 113761 q r42.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h43 : r43.val = sModNat q 110000 :=
  joinBlocks 113761 q 107500 2500 r42.val r43.val modulus h42 r43.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r44 : {v : ℕ // v = block 113761 q r43.val 2500} := by
  have h := Eq.refl (block 113761 q r43.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h44 : r44.val = sModNat q 112500 :=
  joinBlocks 113761 q 110000 2500 r43.val r44.val modulus h43 r44.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r45 : {v : ℕ // v = block 113761 q r44.val 1259} := by
  have h := Eq.refl (block 113761 q r44.val 1259)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h45 : r45.val = sModNat q 113759 :=
  joinBlocks 113761 q 112500 1259 r44.val r45.val modulus h44 r45.property

private theorem check : ¬ (2^113761-1 : ℕ).Prime :=
  nonzero 113761 113759 q r45.val (by decide) (by decide) modulus h45 (by decide +kernel)

end M113761

private def exponent (m : ℕ) := 18 * m ^ 2 + 18 * m + 1

private def candidates : List ℕ :=
  [1297,2377,6841,7561,19009,23977,28081,34057,40609,42337,
   47737,55441,57457,65881,72577,82009,84457,105337,113761,125497,
   128521,140977,150697,192817,196561,208009,244297,279001,350281,355321,
   375841,396937,481177,511057,535609,560737,579961,639577,660097,687961,
   695017,723601,782497,805177,998281,1041121,1212121,1288009,1297657,1326817,
   1406161,1456921,1487809,1540009,1571761,1702009]

-- Both tables are checked against the entire interval inside the kernel.
private def small : List ℕ :=
  [29,31,37,47,53,59,103,109,113,131,137,139,167,199,223,227,251,281,283,317,337,401,419,563,569,607,647,839,859]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem sieve (m : ℕ) (hl : 8 ≤ m) (hu : m ≤ 308)
    (hr : m % 4 = 0 ∨ m % 4 = 3) (h₇ : m % 7 ≠ 3) (ha : m % 19 ≠ 4) (hb : m % 19 ≠ 14)
    (hp : (exponent m).Prime) : exponent m ∈ candidates := by
  have tab : (List.range' 8 301).all (fun i =>
      decide ((i % 4 = 0 ∨ i % 4 = 3) → i % 7 ≠ 3 → i % 19 ≠ 4 → i % 19 ≠ 14 →
        exponent i ∈ candidates ∨
        small.any (fun d => decide (1 < d ∧ d < exponent i ∧ d ∣ exponent i)) = true)) = true := by
    decide +kernel
  have hm : m ∈ List.range' 8 301 := List.mem_range'_1.mpr (by omega)
  rcases of_decide_eq_true (List.all_eq_true.mp tab m hm) hr h₇ ha hb with h | h
  · exact h
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hd
  rcases hp.eq_one_or_self_of_dvd d h3 with he | he
  · exact (h1.ne' he).elim
  · exact (h2.ne he).elim

private theorem divisor (n d : ℕ) (lo : 1 < d) (hi : d < 2^n-1)
    (hd : d ∣ (2^n-1)) : ¬ (2^n-1).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h
  · exact lo.ne' h
  · exact hi.ne h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a176549_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 m hl hu hr h₇ ha hb hp
  have h := sieve m hl hu hr h₇ ha hb hp
  change ¬ (2 ^ exponent m - 1).Prime
  generalize exponent m = p at h ⊢
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact divisor 1297 12097392013313 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 2377 227428848043888440045045261533777705948742974440394358593 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 6841 41047 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 7561 589759 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 19009 165974080079 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 23977 6298997671 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 28081 156336979999 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M34057.check
  · exact divisor 40609 17218217 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 42337 86621503 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M47737.check
  · exact divisor 55441 2217641 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 57457 295881132576881 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 65881 213454441 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 72577 29466263 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 82009 1804199 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M84457.check
  · exact divisor 105337 498098223593 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M113761.check
  · exact divisor 125497 1602345697 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 128521 1470278683096607 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 140977 3383449 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 150697 292611432789527 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 192817 52859941837201295090582409679 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 196561 19585243021409512972776148701445897 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 208009 1090643154304489 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 244297 3755889992567 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 279001 2448718916167851001 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 350281 411930457 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 355321 5685137 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 375841 (375841-2) (2^375841-1) _ (by decide) rfl rfl rfl h1
  · exact divisor 396937 33112351882860727 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 481177 144250610548404951121 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 511057 (511057-2) (2^511057-1) _ (by decide) rfl rfl rfl h2.1
  · exact divisor 535609 2733748337 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 560737 812061955499479 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 579961 3479767 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 639577 570777201521991000994472793397703 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 660097 158654113280513 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 687961 (687961-2) (2^687961-1) _ (by decide) rfl rfl rfl h3.1
  · exact divisor 695017 319429817610405132744583 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 723601 (723601-2) (2^723601-1) _ (by decide) rfl rfl rfl h2.2.1
  · exact divisor 782497 23474911 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 805177 101452303 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 998281 526915946486797577 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1041121 1266911792593189921 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1212121 26666663 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 1288009 (1288009-2) (2^1288009-1) _ (by decide) rfl rfl rfl h4.1
  · exact nonzero 1297657 (1297657-2) (2^1297657-1) _ (by decide) rfl rfl rfl h3.2.1
  · exact nonzero 1326817 (1326817-2) (2^1326817-1) _ (by decide) rfl rfl rfl h3.2.2
  · exact divisor 1406161 410635728674845369 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1456921 128209049 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1487809 639757871 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 1540009 (1540009-2) (2^1540009-1) _ (by decide) rfl rfl rfl h4.2
  · exact divisor 1571761 91448198503 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 1702009 (1702009-2) (2^1702009-1) _ (by decide) rfl rfl rfl h2.2.2

end OMA.R_oeis_a176549_R1_H1_R1_H1_R1

import OMAReductions.R_oeis_a176549_R1_H2_R1

-- Reduction oeis-a176549.R1.H2.R1.H1.R1 of the finite branch of A176549
-- Credit: @ErwinTxp
-- Source: https://oeis.org/A176549 (substitution n = 3m).
-- Numerical witnesses from https://www.mersenne.org/report_exponent/?exp_lo=1621
-- with exp_lo replaced by each exponent. All witnesses are checked in Lean.
-- The three short Lucas-Lehmer checks use the block argument of our earlier
-- A243957 proof (https://github.com/lefttosolve2/open-math-agents/pull/390218).
-- Source: https://oeis.org/A243957. Bounded branch n = 3 mod 6.
-- Here, of 56 possible prime exponents, 49 have explicit proper divisors
-- of the Mersenne number. Only the four remaining long residues are assumed.

namespace OMA.R_oeis_a176549_R1_H2_R1_H1_R1

def H1 : Prop := LucasLehmer.norm_num_ext.sModNat (2^429661 - 1) (429661 - 2) ≠ 0

def H2 : Prop := LucasLehmer.norm_num_ext.sModNat (2^709237 - 1) (709237 - 2) ≠ 0

def H3 : Prop := LucasLehmer.norm_num_ext.sModNat (2^915301 - 1) (915301 - 2) ≠ 0

def H4 : Prop := LucasLehmer.norm_num_ext.sModNat (2^923437 - 1) (923437 - 2) ≠ 0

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

namespace M12637

private def q : ℕ := (1 <<< 12637) - 1
private theorem modulus : q = 2^12637-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 12637 q 4 3100} := by
  have h := Eq.refl (block 12637 q 4 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 3100 :=
  joinBlocks 12637 q 0 3100 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 12637 q r0.val 3100} := by
  have h := Eq.refl (block 12637 q r0.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 6200 :=
  joinBlocks 12637 q 3100 3100 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 12637 q r1.val 3100} := by
  have h := Eq.refl (block 12637 q r1.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 9300 :=
  joinBlocks 12637 q 6200 3100 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 12637 q r2.val 3100} := by
  have h := Eq.refl (block 12637 q r2.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 12400 :=
  joinBlocks 12637 q 9300 3100 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 12637 q r3.val 235} := by
  have h := Eq.refl (block 12637 q r3.val 235)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12635 :=
  joinBlocks 12637 q 12400 235 r3.val r4.val modulus h3 r4.property

private theorem check : ¬ (2^12637-1 : ℕ).Prime :=
  nonzero 12637 12635 q r4.val (by decide) (by decide) modulus h4 (by decide +kernel)

end M12637

namespace M25309

private def q : ℕ := (1 <<< 25309) - 1
private theorem modulus : q = 2^25309-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 25309 q 4 3100} := by
  have h := Eq.refl (block 25309 q 4 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 3100 :=
  joinBlocks 25309 q 0 3100 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 25309 q r0.val 3100} := by
  have h := Eq.refl (block 25309 q r0.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 6200 :=
  joinBlocks 25309 q 3100 3100 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 25309 q r1.val 3100} := by
  have h := Eq.refl (block 25309 q r1.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 9300 :=
  joinBlocks 25309 q 6200 3100 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 25309 q r2.val 3100} := by
  have h := Eq.refl (block 25309 q r2.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 12400 :=
  joinBlocks 25309 q 9300 3100 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 25309 q r3.val 3100} := by
  have h := Eq.refl (block 25309 q r3.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 15500 :=
  joinBlocks 25309 q 12400 3100 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 25309 q r4.val 3100} := by
  have h := Eq.refl (block 25309 q r4.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 18600 :=
  joinBlocks 25309 q 15500 3100 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 25309 q r5.val 3100} := by
  have h := Eq.refl (block 25309 q r5.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 21700 :=
  joinBlocks 25309 q 18600 3100 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 25309 q r6.val 3100} := by
  have h := Eq.refl (block 25309 q r6.val 3100)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 24800 :=
  joinBlocks 25309 q 21700 3100 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 25309 q r7.val 507} := by
  have h := Eq.refl (block 25309 q r7.val 507)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 25307 :=
  joinBlocks 25309 q 24800 507 r7.val r8.val modulus h7 r8.property

private theorem check : ¬ (2^25309-1 : ℕ).Prime :=
  nonzero 25309 25307 q r8.val (by decide) (by decide) modulus h8 (by decide +kernel)

end M25309

namespace M131581

private def q : ℕ := (1 <<< 131581) - 1
private theorem modulus : q = 2^131581-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 131581 q 4 2500} := by
  have h := Eq.refl (block 131581 q 4 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2500 :=
  joinBlocks 131581 q 0 2500 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 131581 q r0.val 2500} := by
  have h := Eq.refl (block 131581 q r0.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 5000 :=
  joinBlocks 131581 q 2500 2500 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 131581 q r1.val 2500} := by
  have h := Eq.refl (block 131581 q r1.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7500 :=
  joinBlocks 131581 q 5000 2500 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 131581 q r2.val 2500} := by
  have h := Eq.refl (block 131581 q r2.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 10000 :=
  joinBlocks 131581 q 7500 2500 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 131581 q r3.val 2500} := by
  have h := Eq.refl (block 131581 q r3.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12500 :=
  joinBlocks 131581 q 10000 2500 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 131581 q r4.val 2500} := by
  have h := Eq.refl (block 131581 q r4.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 15000 :=
  joinBlocks 131581 q 12500 2500 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 131581 q r5.val 2500} := by
  have h := Eq.refl (block 131581 q r5.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 17500 :=
  joinBlocks 131581 q 15000 2500 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 131581 q r6.val 2500} := by
  have h := Eq.refl (block 131581 q r6.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 20000 :=
  joinBlocks 131581 q 17500 2500 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 131581 q r7.val 2500} := by
  have h := Eq.refl (block 131581 q r7.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 22500 :=
  joinBlocks 131581 q 20000 2500 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 131581 q r8.val 2500} := by
  have h := Eq.refl (block 131581 q r8.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 25000 :=
  joinBlocks 131581 q 22500 2500 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 131581 q r9.val 2500} := by
  have h := Eq.refl (block 131581 q r9.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 27500 :=
  joinBlocks 131581 q 25000 2500 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 131581 q r10.val 2500} := by
  have h := Eq.refl (block 131581 q r10.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 30000 :=
  joinBlocks 131581 q 27500 2500 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 131581 q r11.val 2500} := by
  have h := Eq.refl (block 131581 q r11.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 32500 :=
  joinBlocks 131581 q 30000 2500 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 131581 q r12.val 2500} := by
  have h := Eq.refl (block 131581 q r12.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 35000 :=
  joinBlocks 131581 q 32500 2500 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 131581 q r13.val 2500} := by
  have h := Eq.refl (block 131581 q r13.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 37500 :=
  joinBlocks 131581 q 35000 2500 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 131581 q r14.val 2500} := by
  have h := Eq.refl (block 131581 q r14.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 40000 :=
  joinBlocks 131581 q 37500 2500 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 131581 q r15.val 2500} := by
  have h := Eq.refl (block 131581 q r15.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 42500 :=
  joinBlocks 131581 q 40000 2500 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 131581 q r16.val 2500} := by
  have h := Eq.refl (block 131581 q r16.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 45000 :=
  joinBlocks 131581 q 42500 2500 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r18 : {v : ℕ // v = block 131581 q r17.val 2500} := by
  have h := Eq.refl (block 131581 q r17.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 47500 :=
  joinBlocks 131581 q 45000 2500 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r19 : {v : ℕ // v = block 131581 q r18.val 2500} := by
  have h := Eq.refl (block 131581 q r18.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 50000 :=
  joinBlocks 131581 q 47500 2500 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r20 : {v : ℕ // v = block 131581 q r19.val 2500} := by
  have h := Eq.refl (block 131581 q r19.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 52500 :=
  joinBlocks 131581 q 50000 2500 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r21 : {v : ℕ // v = block 131581 q r20.val 2500} := by
  have h := Eq.refl (block 131581 q r20.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 55000 :=
  joinBlocks 131581 q 52500 2500 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r22 : {v : ℕ // v = block 131581 q r21.val 2500} := by
  have h := Eq.refl (block 131581 q r21.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 57500 :=
  joinBlocks 131581 q 55000 2500 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r23 : {v : ℕ // v = block 131581 q r22.val 2500} := by
  have h := Eq.refl (block 131581 q r22.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 60000 :=
  joinBlocks 131581 q 57500 2500 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r24 : {v : ℕ // v = block 131581 q r23.val 2500} := by
  have h := Eq.refl (block 131581 q r23.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 62500 :=
  joinBlocks 131581 q 60000 2500 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r25 : {v : ℕ // v = block 131581 q r24.val 2500} := by
  have h := Eq.refl (block 131581 q r24.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 65000 :=
  joinBlocks 131581 q 62500 2500 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r26 : {v : ℕ // v = block 131581 q r25.val 2500} := by
  have h := Eq.refl (block 131581 q r25.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 67500 :=
  joinBlocks 131581 q 65000 2500 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r27 : {v : ℕ // v = block 131581 q r26.val 2500} := by
  have h := Eq.refl (block 131581 q r26.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 70000 :=
  joinBlocks 131581 q 67500 2500 r26.val r27.val modulus h26 r27.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r28 : {v : ℕ // v = block 131581 q r27.val 2500} := by
  have h := Eq.refl (block 131581 q r27.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h28 : r28.val = sModNat q 72500 :=
  joinBlocks 131581 q 70000 2500 r27.val r28.val modulus h27 r28.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r29 : {v : ℕ // v = block 131581 q r28.val 2500} := by
  have h := Eq.refl (block 131581 q r28.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h29 : r29.val = sModNat q 75000 :=
  joinBlocks 131581 q 72500 2500 r28.val r29.val modulus h28 r29.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r30 : {v : ℕ // v = block 131581 q r29.val 2500} := by
  have h := Eq.refl (block 131581 q r29.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h30 : r30.val = sModNat q 77500 :=
  joinBlocks 131581 q 75000 2500 r29.val r30.val modulus h29 r30.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r31 : {v : ℕ // v = block 131581 q r30.val 2500} := by
  have h := Eq.refl (block 131581 q r30.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h31 : r31.val = sModNat q 80000 :=
  joinBlocks 131581 q 77500 2500 r30.val r31.val modulus h30 r31.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r32 : {v : ℕ // v = block 131581 q r31.val 2500} := by
  have h := Eq.refl (block 131581 q r31.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h32 : r32.val = sModNat q 82500 :=
  joinBlocks 131581 q 80000 2500 r31.val r32.val modulus h31 r32.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r33 : {v : ℕ // v = block 131581 q r32.val 2500} := by
  have h := Eq.refl (block 131581 q r32.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h33 : r33.val = sModNat q 85000 :=
  joinBlocks 131581 q 82500 2500 r32.val r33.val modulus h32 r33.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r34 : {v : ℕ // v = block 131581 q r33.val 2500} := by
  have h := Eq.refl (block 131581 q r33.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h34 : r34.val = sModNat q 87500 :=
  joinBlocks 131581 q 85000 2500 r33.val r34.val modulus h33 r34.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r35 : {v : ℕ // v = block 131581 q r34.val 2500} := by
  have h := Eq.refl (block 131581 q r34.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h35 : r35.val = sModNat q 90000 :=
  joinBlocks 131581 q 87500 2500 r34.val r35.val modulus h34 r35.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r36 : {v : ℕ // v = block 131581 q r35.val 2500} := by
  have h := Eq.refl (block 131581 q r35.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h36 : r36.val = sModNat q 92500 :=
  joinBlocks 131581 q 90000 2500 r35.val r36.val modulus h35 r36.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r37 : {v : ℕ // v = block 131581 q r36.val 2500} := by
  have h := Eq.refl (block 131581 q r36.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h37 : r37.val = sModNat q 95000 :=
  joinBlocks 131581 q 92500 2500 r36.val r37.val modulus h36 r37.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r38 : {v : ℕ // v = block 131581 q r37.val 2500} := by
  have h := Eq.refl (block 131581 q r37.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h38 : r38.val = sModNat q 97500 :=
  joinBlocks 131581 q 95000 2500 r37.val r38.val modulus h37 r38.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r39 : {v : ℕ // v = block 131581 q r38.val 2500} := by
  have h := Eq.refl (block 131581 q r38.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h39 : r39.val = sModNat q 100000 :=
  joinBlocks 131581 q 97500 2500 r38.val r39.val modulus h38 r39.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r40 : {v : ℕ // v = block 131581 q r39.val 2500} := by
  have h := Eq.refl (block 131581 q r39.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h40 : r40.val = sModNat q 102500 :=
  joinBlocks 131581 q 100000 2500 r39.val r40.val modulus h39 r40.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r41 : {v : ℕ // v = block 131581 q r40.val 2500} := by
  have h := Eq.refl (block 131581 q r40.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h41 : r41.val = sModNat q 105000 :=
  joinBlocks 131581 q 102500 2500 r40.val r41.val modulus h40 r41.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r42 : {v : ℕ // v = block 131581 q r41.val 2500} := by
  have h := Eq.refl (block 131581 q r41.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h42 : r42.val = sModNat q 107500 :=
  joinBlocks 131581 q 105000 2500 r41.val r42.val modulus h41 r42.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r43 : {v : ℕ // v = block 131581 q r42.val 2500} := by
  have h := Eq.refl (block 131581 q r42.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h43 : r43.val = sModNat q 110000 :=
  joinBlocks 131581 q 107500 2500 r42.val r43.val modulus h42 r43.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r44 : {v : ℕ // v = block 131581 q r43.val 2500} := by
  have h := Eq.refl (block 131581 q r43.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h44 : r44.val = sModNat q 112500 :=
  joinBlocks 131581 q 110000 2500 r43.val r44.val modulus h43 r44.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r45 : {v : ℕ // v = block 131581 q r44.val 2500} := by
  have h := Eq.refl (block 131581 q r44.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h45 : r45.val = sModNat q 115000 :=
  joinBlocks 131581 q 112500 2500 r44.val r45.val modulus h44 r45.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r46 : {v : ℕ // v = block 131581 q r45.val 2500} := by
  have h := Eq.refl (block 131581 q r45.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h46 : r46.val = sModNat q 117500 :=
  joinBlocks 131581 q 115000 2500 r45.val r46.val modulus h45 r46.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r47 : {v : ℕ // v = block 131581 q r46.val 2500} := by
  have h := Eq.refl (block 131581 q r46.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h47 : r47.val = sModNat q 120000 :=
  joinBlocks 131581 q 117500 2500 r46.val r47.val modulus h46 r47.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r48 : {v : ℕ // v = block 131581 q r47.val 2500} := by
  have h := Eq.refl (block 131581 q r47.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h48 : r48.val = sModNat q 122500 :=
  joinBlocks 131581 q 120000 2500 r47.val r48.val modulus h47 r48.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r49 : {v : ℕ // v = block 131581 q r48.val 2500} := by
  have h := Eq.refl (block 131581 q r48.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h49 : r49.val = sModNat q 125000 :=
  joinBlocks 131581 q 122500 2500 r48.val r49.val modulus h48 r49.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r50 : {v : ℕ // v = block 131581 q r49.val 2500} := by
  have h := Eq.refl (block 131581 q r49.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h50 : r50.val = sModNat q 127500 :=
  joinBlocks 131581 q 125000 2500 r49.val r50.val modulus h49 r50.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r51 : {v : ℕ // v = block 131581 q r50.val 2500} := by
  have h := Eq.refl (block 131581 q r50.val 2500)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h51 : r51.val = sModNat q 130000 :=
  joinBlocks 131581 q 127500 2500 r50.val r51.val modulus h50 r51.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r52 : {v : ℕ // v = block 131581 q r51.val 1579} := by
  have h := Eq.refl (block 131581 q r51.val 1579)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h52 : r52.val = sModNat q 131579 :=
  joinBlocks 131581 q 130000 1579 r51.val r52.val modulus h51 r52.property

private theorem check : ¬ (2^131581-1 : ℕ).Prime :=
  nonzero 131581 131579 q r52.val (by decide) (by decide) modulus h52 (by decide +kernel)

end M131581

private def exponent (m : ℕ) := 18 * m ^ 2 + 18 * m + 1

private def candidates : List ℕ :=
  [1621,8317,9109,11701,12637,15661,16741,25309,38917,44101,
   51517,59509,70309,99901,108109,110917,119557,122509,131581,134677,
   174637,200341,231877,248509,265717,283501,306541,365509,381061,424117,
   429661,493021,523261,541837,709237,730837,738109,760141,790021,797581,
   883117,915301,923437,948061,956341,981397,1015309,1093717,1120501,1129501,
   1165861,1278397,1346437,1477477,1603837,1636237]

-- Both tables are checked against the entire interval inside the kernel.
private def small : List ℕ :=
  [29,31,37,47,53,59,83,103,109,113,137,139,149,167,193,197,223,227,271,277,283,307,317,367,389,401,419,421,467,701,709,971]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem sieve (m : ℕ) (hl : 8 ≤ m) (hu : m ≤ 308)
    (hr : m % 4 = 1 ∨ m % 4 = 2) (h₇ : m % 7 ≠ 3) (ha : m % 19 ≠ 4) (hb : m % 19 ≠ 14)
    (hp : (exponent m).Prime) : exponent m ∈ candidates := by
  have tab : (List.range' 8 301).all (fun i =>
      decide ((i % 4 = 1 ∨ i % 4 = 2) → i % 7 ≠ 3 → i % 19 ≠ 4 → i % 19 ≠ 14 →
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
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a176549_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 m hl hu hr h₇ ha hb hp
  have h := sieve m hl hu hr h₇ ha hb hp
  change ¬ (2 ^ exponent m - 1).Prime
  generalize exponent m = p at h ⊢
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact divisor 1621 649412561933038085071 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 8317 382583 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 9109 4955297 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 11701 70207 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M12637.check
  · exact divisor 15661 93967 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 16741 100447 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M25309.check
  · exact divisor 38917 919691758879 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 44101 30341489 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 51517 15507341844191 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 59509 133181143 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 70309 8437081 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 99901 1746346706470031 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 108109 2378399 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 110917 7132323635156381794081 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 119557 1296715223 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 122509 99722327 (by decide) (by decide +kernel) (by decide +kernel)
  · exact M131581.check
  · exact divisor 134677 10615950079729 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 174637 375209340871 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 200341 124029840644390177326504331737 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 231877 28501531028371753607 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 248509 59145143 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 265717 581225118579473 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 283501 726101189470457 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 306541 72199769284697519 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 365509 22084105682279 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 381061 47699691737 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 424117 217417334162710142023287481 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 429661 (429661-2) (2^429661-1) _ (by decide) rfl rfl rfl h1
  · exact divisor 493021 55218353 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 523261 649235087142608233857404536769 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 541837 18478809049 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 709237 (709237-2) (2^709237-1) _ (by decide) rfl rfl rfl h2
  · exact divisor 730837 152014097 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 738109 2869767793 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 760141 40294581838633 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 790021 4038587353 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 797581 1426481348356547578666639 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 883117 356306418898457 (by decide) (by decide +kernel) (by decide +kernel)
  · exact nonzero 915301 (915301-2) (2^915301-1) _ (by decide) rfl rfl rfl h3
  · exact nonzero 923437 (923437-2) (2^923437-1) _ (by decide) rfl rfl rfl h4
  · exact divisor 948061 1061828321 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 956341 65566738961 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 981397 835591481692463 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1015309 3866296673 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1093717 39972526560693863 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1120501 491693730959969 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1129501 192654467567 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1165861 7186301244003512996641 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1278397 161078023 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1346437 498520233971984752601 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1477477 191658316441 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1603837 497189471 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 1636237 135738514367598245681 (by decide) (by decide +kernel) (by decide +kernel)

end OMA.R_oeis_a176549_R1_H2_R1_H1_R1

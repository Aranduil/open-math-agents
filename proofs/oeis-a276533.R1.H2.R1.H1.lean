import OMAReductions.R_oeis_a276533_R1_H2_R1

-- Step oeis-a276533.R1.H2.R1.H1
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e74f2ca4ef92516da60ad0b1a125e70462002e4/proofs/oeis-a276533.R1.H1.lean (via LTS Wiki)

/-!
# Representation counts 1001 through 1300 at primes for A276533

This continues @Cameron-Lyons's certificate for counts 16 through 1000.
The target of @walterreade's split of @vmancier's reduction is the
filtered triple count, with the fourth square determined by subtraction.

A separate enumeration of x = s² - 3y - 5z and convolution with squares
gives 300 new prime witnesses. Their 18-bit codes are checked here.
No claim of least witnesses or of existence beyond this interval is needed.

For r = x + 3y, advancing by (1,3) increases x² + y² by 2r + 10.
Boundary contributions account for the remaining pairs. Multiplication
by the polynomial of admissible z and then of w counts the representations.
For p ≤ 197551 every coordinate is at most 444 and r² ≤ 10p, so r < 1410.
The square roots of r + 5z are below 61. A digit in base 2^27 holds a
whole coefficient since 445³ < 2^27 and w is unique for a fixed triple.
Higher terms are discarded modulo the power at digit 197552.
-/

namespace Sun135

def width : ℕ := 27
def cap : ℕ := 197551
def modN : ℕ := 1 <<< (width * (cap+1))

def unitAt (u : ℕ) : ℕ := if u ≤ cap then 1 <<< (width*u) else 0

def edge (r : ℕ) : ℕ :=
  unitAt (r*r) +
  (if 3 ≤ r then unitAt ((r-3)*(r-3)+1) else 0) +
  (if 6 ≤ r then unitAt ((r-6)*(r-6)+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then unitAt ((r/3)*(r/3)) else 0)

def rows (b : ℕ) : ℕ → ℕ
  | 0 => edge b
  | k+1 =>
    let r := b+10*k
    ((rows b k <<< (width*(2*r+10))) + edge (r+10)) % modN

def zs (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    let d := s*s-r
    if r ≤ s*s ∧ d%5 = 0 ∧ d/5 ≤ 444 then
      zs r s + unitAt ((d/5)*(d/5))
    else zs r s

def line (b k : ℕ) : ℕ :=
  let z := zs (b+10*k) 61
  if z == 0 then 0 else rows b k * z % modN

def lane (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => lane b k + line b k

def allLanes : ℕ → ℕ
  | 0 => 0
  | b+1 => allLanes b + lane b 141

def ws : ℕ → ℕ
  | 0 => 0
  | w+1 => ws w + unitAt (w*w)

-- A named product. Comparing a closed `a * b` with a constant would make the
-- kernel evaluate every lane again.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L74-L74 (via LTS Wiki)
def product (x y : ℕ) : ℕ := x * y

def expansion : ℕ := product (allLanes 10) (ws 445)

end Sun135

namespace Sun135

-- These are untrusted arithmetic hints. Each is compared to the full
-- recurrence in the kernel before being used.
-- The comparisons are stored in definitions so that they run one at a time,
-- which keeps the memory needed by the kernel small.
-- Check each residue class in three equal pieces, so intermediates
-- from one piece can be discarded before the next kernel check.
def band (b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => band b j k + line b (j+k)

theorem band_spec (b j n : ℕ) : lane b (j+n) = lane b j + band b j n := by
  induction n with
  | zero => simp [band]
  | succ k ih =>
    rw [← Nat.add_assoc, lane, ih, band, Nat.add_assoc]

theorem checkedLane (b u v w : ℕ) (hu : lane b 47 = u)
    (hv : band b 47 47 = v) (hw : band b 94 47 = w) :
    lane b 141 = u + v + w := by
  have h : lane b 94 = lane b 47 + band b 47 47 := band_spec b 47 47
  have k : lane b 141 = lane b 94 + band b 94 47 := band_spec b 94 47
  exact k.trans (congrArg₂ Nat.add (h.trans (congrArg₂ Nat.add hu hv)) hw)

def value0a : ℕ := eval% lane 0 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block0a : PLift (lane 0 47 = value0a) := ⟨by decide +kernel⟩

def value0b : ℕ := eval% band 0 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block0b : PLift (band 0 47 47 = value0b) := ⟨by decide +kernel⟩

def value0c : ℕ := eval% band 0 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block0c : PLift (band 0 94 47 = value0c) := ⟨by decide +kernel⟩

def packed0 : ℕ := value0a + value0b + value0c
def checked0 : PLift (lane 0 141 = packed0) :=
  ⟨checkedLane 0 value0a value0b value0c block0a.down block0b.down block0c.down⟩

def value1a : ℕ := eval% lane 1 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block1a : PLift (lane 1 47 = value1a) := ⟨by decide +kernel⟩

def value1b : ℕ := eval% band 1 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block1b : PLift (band 1 47 47 = value1b) := ⟨by decide +kernel⟩

def value1c : ℕ := eval% band 1 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block1c : PLift (band 1 94 47 = value1c) := ⟨by decide +kernel⟩

def packed1 : ℕ := value1a + value1b + value1c
def checked1 : PLift (lane 1 141 = packed1) :=
  ⟨checkedLane 1 value1a value1b value1c block1a.down block1b.down block1c.down⟩

def value2a : ℕ := eval% lane 2 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block2a : PLift (lane 2 47 = value2a) := ⟨by decide +kernel⟩

def value2b : ℕ := eval% band 2 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block2b : PLift (band 2 47 47 = value2b) := ⟨by decide +kernel⟩

def value2c : ℕ := eval% band 2 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block2c : PLift (band 2 94 47 = value2c) := ⟨by decide +kernel⟩

def packed2 : ℕ := value2a + value2b + value2c
def checked2 : PLift (lane 2 141 = packed2) :=
  ⟨checkedLane 2 value2a value2b value2c block2a.down block2b.down block2c.down⟩

def value3a : ℕ := eval% lane 3 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block3a : PLift (lane 3 47 = value3a) := ⟨by decide +kernel⟩

def value3b : ℕ := eval% band 3 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block3b : PLift (band 3 47 47 = value3b) := ⟨by decide +kernel⟩

def value3c : ℕ := eval% band 3 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block3c : PLift (band 3 94 47 = value3c) := ⟨by decide +kernel⟩

def packed3 : ℕ := value3a + value3b + value3c
def checked3 : PLift (lane 3 141 = packed3) :=
  ⟨checkedLane 3 value3a value3b value3c block3a.down block3b.down block3c.down⟩

def value4a : ℕ := eval% lane 4 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block4a : PLift (lane 4 47 = value4a) := ⟨by decide +kernel⟩

def value4b : ℕ := eval% band 4 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block4b : PLift (band 4 47 47 = value4b) := ⟨by decide +kernel⟩

def value4c : ℕ := eval% band 4 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block4c : PLift (band 4 94 47 = value4c) := ⟨by decide +kernel⟩

def packed4 : ℕ := value4a + value4b + value4c
def checked4 : PLift (lane 4 141 = packed4) :=
  ⟨checkedLane 4 value4a value4b value4c block4a.down block4b.down block4c.down⟩

def value5a : ℕ := eval% lane 5 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block5a : PLift (lane 5 47 = value5a) := ⟨by decide +kernel⟩

def value5b : ℕ := eval% band 5 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block5b : PLift (band 5 47 47 = value5b) := ⟨by decide +kernel⟩

def value5c : ℕ := eval% band 5 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block5c : PLift (band 5 94 47 = value5c) := ⟨by decide +kernel⟩

def packed5 : ℕ := value5a + value5b + value5c
def checked5 : PLift (lane 5 141 = packed5) :=
  ⟨checkedLane 5 value5a value5b value5c block5a.down block5b.down block5c.down⟩

def value6a : ℕ := eval% lane 6 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block6a : PLift (lane 6 47 = value6a) := ⟨by decide +kernel⟩

def value6b : ℕ := eval% band 6 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block6b : PLift (band 6 47 47 = value6b) := ⟨by decide +kernel⟩

def value6c : ℕ := eval% band 6 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block6c : PLift (band 6 94 47 = value6c) := ⟨by decide +kernel⟩

def packed6 : ℕ := value6a + value6b + value6c
def checked6 : PLift (lane 6 141 = packed6) :=
  ⟨checkedLane 6 value6a value6b value6c block6a.down block6b.down block6c.down⟩

def value7a : ℕ := eval% lane 7 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block7a : PLift (lane 7 47 = value7a) := ⟨by decide +kernel⟩

def value7b : ℕ := eval% band 7 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block7b : PLift (band 7 47 47 = value7b) := ⟨by decide +kernel⟩

def value7c : ℕ := eval% band 7 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block7c : PLift (band 7 94 47 = value7c) := ⟨by decide +kernel⟩

def packed7 : ℕ := value7a + value7b + value7c
def checked7 : PLift (lane 7 141 = packed7) :=
  ⟨checkedLane 7 value7a value7b value7c block7a.down block7b.down block7c.down⟩

def value8a : ℕ := eval% lane 8 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block8a : PLift (lane 8 47 = value8a) := ⟨by decide +kernel⟩

def value8b : ℕ := eval% band 8 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block8b : PLift (band 8 47 47 = value8b) := ⟨by decide +kernel⟩

def value8c : ℕ := eval% band 8 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block8c : PLift (band 8 94 47 = value8c) := ⟨by decide +kernel⟩

def packed8 : ℕ := value8a + value8b + value8c
def checked8 : PLift (lane 8 141 = packed8) :=
  ⟨checkedLane 8 value8a value8b value8c block8a.down block8b.down block8c.down⟩

def value9a : ℕ := eval% lane 9 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block9a : PLift (lane 9 47 = value9a) := ⟨by decide +kernel⟩

def value9b : ℕ := eval% band 9 47 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block9b : PLift (band 9 47 47 = value9b) := ⟨by decide +kernel⟩

def value9c : ℕ := eval% band 9 94 47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def block9c : PLift (band 9 94 47 = value9c) := ⟨by decide +kernel⟩

def packed9 : ℕ := value9a + value9b + value9c
def checked9 : PLift (lane 9 141 = packed9) :=
  ⟨checkedLane 9 value9a value9b value9c block9a.down block9b.down block9c.down⟩

def collect : ℕ := product (0 + packed0 + packed1 + packed2 + packed3 + packed4 + packed5 + packed6 + packed7 + packed8 + packed9) (ws 445)

def hint : ℕ := eval% collect

set_option maxHeartbeats 10000000 in
def collected : PLift (collect = hint) := ⟨by decide +kernel⟩

theorem lanes_add (b : ℕ) {x y : ℕ} (h : allLanes b = x) (hl : lane b 141 = y) :
    allLanes (b+1) = x + y := by rw [allLanes, h, hl]

theorem lanes_ten : allLanes 10 =
    0 + packed0 + packed1 + packed2 + packed3 + packed4 + packed5 + packed6 + packed7 + packed8 + packed9 :=
  lanes_add 9 (lanes_add 8 (lanes_add 7 (lanes_add 6 (lanes_add 5 (lanes_add 4 (lanes_add 3 (lanes_add 2 (lanes_add 1 (lanes_add 0 rfl checked0.down) checked1.down) checked2.down) checked3.down) checked4.down) checked5.down) checked6.down) checked7.down) checked8.down) checked9.down

theorem expansion_eq : expansion = hint :=
  (congrArg (fun x => product x (ws 445)) lanes_ten).trans collected.down

end Sun135

namespace Sun135
open Finset

def B : ℕ := 2^width

theorem base_pos : 0 < B := by decide

theorem modulus_eq : modN = B^(cap+1) := by
  rw [modN, Nat.shiftLeft_eq, one_mul, pow_mul, B]

theorem unitAt_spec (u : ℕ) : unitAt u ≡ B^u [MOD modN] := by
  unfold unitAt
  split
  · rw [Nat.shiftLeft_eq, one_mul, pow_mul, B]
  · exact (Nat.modEq_zero_iff_dvd.mpr
      (by rw [modulus_eq]; exact pow_dvd_pow B (by omega))).symm

-- A r sums over x + 3y = r by eliminating x.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L184-L184 (via LTS Wiki)
def A (r : ℕ) : ℕ := ∑ y ∈ range (r/3+1), B^((r-3*y)^2+y^2)

def E (r : ℕ) : ℕ :=
  B^(r^2) +
  (if 3 ≤ r then B^((r-3)^2+1) else 0) +
  (if 6 ≤ r then B^((r-6)^2+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then B^((r/3)^2) else 0)

theorem edge_spec (r : ℕ) : edge r ≡ E r [MOD modN] := by
  have h (p : Prop) [Decidable p] (a : ℕ) :
      (if p then unitAt a else 0) ≡ (if p then B^a else 0) [MOD modN] := by
    split
    · exact unitAt_spec _
    · rfl
  unfold E edge
  simp only [sq]
  exact (((unitAt_spec (r*r)).add (h _ _)).add (h _ _)).add (h _ _)

theorem init (r : ℕ) (hr : r < 10) : A r = E r := by
  interval_cases r <;> norm_num [A, E, sum_range_succ]

-- Adding (1,3) to (x,y) raises x+3y by 10 and the squared
-- length by 2r+10, independently of the particular representation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L207-L238 (via LTS Wiki)
theorem advance (r : ℕ) : A (r+10) = A r * B^(2*r+10) + E (r+10) := by
  let f := fun y : ℕ => B^((r+10-3*y)^2+y^2)
  have mid : (∑ y ∈ range (r/3+1), f (3+y)) = A r * B^(2*r+10) := by
    rw [A, sum_mul]
    refine sum_congr rfl ?_
    intro y hy
    have yl := mem_range.mp hy
    have eq : r+10-3*(3+y) = (r-3*y)+1 := by omega
    have xx : r-3*y + 3*y = r := by omega
    unfold f
    rw [eq, ← pow_add]
    congr 1
    nlinarith only [xx]
  have first : (∑ y ∈ range 3, f y) =
      B^((r+10)^2) + B^((r+10-3)^2+1) + B^((r+10-6)^2+4) := by
    norm_num [sum_range_succ, f]
  change (∑ y ∈ range ((r+10)/3+1), f y) = _
  unfold E
  rw [if_pos (by omega : 3 ≤ r+10), if_pos (by omega : 6 ≤ r+10)]
  by_cases hd : (r+10)%3 = 0
  · have he : f (3+(r/3+1)) = B^(((r+10)/3)^2) := by
      have e : 3+(r/3+1) = (r+10)/3 := by omega
      have z : r+10-3*((r+10)/3) = 0 := by omega
      unfold f
      rw [e, z, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [show (r+10)/3+1 = 3+(r/3+1)+1 by omega,
      sum_range_succ, sum_range_add, mid, first, he,
      if_pos (show 9 ≤ r+10 ∧ (r+10)%3 = 0 from ⟨by omega,hd⟩)]
    ac_rfl
  · rw [show (r+10)/3+1 = 3+(r/3+1) by omega, sum_range_add, mid, first,
      if_neg (by omega : ¬ (9 ≤ r+10 ∧ (r+10)%3 = 0)), add_zero]
    ac_rfl

theorem rows_spec (b k : ℕ) (hb : b < 10) :
    rows b k ≡ A (b+10*k) [MOD modN] := by
  induction k with
  | zero =>
    rw [rows, mul_zero, add_zero, init b hb]
    exact edge_spec _
  | succ k ih =>
    rw [show b+10*(k+1) = (b+10*k)+10 by omega, advance, rows]
    simp only [Nat.shiftLeft_eq, pow_mul]
    exact (Nat.mod_modEq _ modN).trans ((ih.mul_right _).add (edge_spec _))

end Sun135

namespace Sun135
open Finset

def wanted (r s : ℕ) : Prop :=
  r ≤ s*s ∧ (s*s-r)%5 = 0 ∧ (s*s-r)/5 ≤ 444

instance (r s : ℕ) : Decidable (wanted r s) := by unfold wanted; infer_instance

def Zset (r : ℕ) := (range 445).filter fun z => IsSquare (r+5*z)
def Z (r : ℕ) : ℕ := ∑ z ∈ Zset r, B^(z^2)

theorem squareScan (r k : ℕ) :
    zs r k = ∑ s ∈ (range k).filter (wanted r), unitAt (((s*s-r)/5)^2) := by
  rw [sum_filter]
  induction k with
  | zero => simp [zs]
  | succ k ih =>
    rw [zs, sum_range_succ, ih]
    by_cases h : wanted r k
    · rw [if_pos h, if_pos (show r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 444 from h), sq]
    · rw [if_neg h, if_neg (show ¬ (r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 444) from h),
        add_zero]

theorem zs_spec (r : ℕ) (hr : r < 1410) : zs r 61 ≡ Z r [MOD modN] := by
  have eq : zs r 61 = ∑ z ∈ Zset r, unitAt (z^2) := by
    rw [squareScan]
    refine sum_bij (fun s _ => (s*s-r)/5) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      rw [Zset, mem_filter, mem_range]
      have h := (mem_filter.mp hs).2
      unfold wanted at h
      exact ⟨by omega, s, by omega⟩
    · intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      unfold wanted at a b
      apply Nat.mul_self_inj.mp
      omega
    · intro z hz
      obtain ⟨hz, s, he⟩ := mem_filter.mp hz
      have hl := mem_range.mp hz
      have sl : s < 61 := by
        by_contra! hn
        have := Nat.mul_self_le_mul_self hn
        omega
      exact ⟨s, mem_filter.mpr ⟨mem_range.mpr sl, by unfold wanted; omega⟩, by omega⟩
  rw [eq, Z]
  exact Nat.ModEq.sum fun _ _ => unitAt_spec _

theorem line_spec (b k : ℕ) (hb : b < 10) (hk : k < 141) :
    line b k ≡ A (b+10*k) * Z (b+10*k) [MOD modN] := by
  have h := (rows_spec b k hb).mul (zs_spec (b+10*k) (by omega))
  unfold line
  dsimp only
  split
  · have hz : zs (b+10*k) 61 = 0 := eq_of_beq (by assumption)
    rw [hz, mul_zero] at h
    exact h
  · exact (Nat.mod_modEq _ modN).trans h

theorem lane_sum (b m : ℕ) : lane b m = ∑ k ∈ range m, line b k := by
  induction m with
  | zero => simp [lane]
  | succ k ih => rw [lane, sum_range_succ, ih]

theorem all_sum (m : ℕ) : allLanes m = ∑ b ∈ range m, lane b 141 := by
  induction m with
  | zero => simp [allLanes]
  | succ b ih => rw [allLanes, sum_range_succ, ih]

theorem all_spec : allLanes 10 ≡ ∑ r ∈ range 1410, A r * Z r [MOD modN] := by
  rw [all_sum]
  have e : (∑ r ∈ range 1410, A r * Z r) =
      ∑ b ∈ range 10, ∑ k ∈ range 141, A (b+10*k) * Z (b+10*k) := by
    let g := fun p : ℕ × ℕ => A (p.1+10*p.2) * Z (p.1+10*p.2)
    rw [← show (∑ p ∈ range 10 ×ˢ range 141, g p) = _ from sum_product _ _ g]
    symm
    refine sum_bij (fun p _ => p.1+10*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      omega
    · intro p hp q hq h
      simp only [mem_product, mem_range] at hp hq
      exact Prod.ext (by omega) (by omega)
    · intro r hr
      have l := mem_range.mp hr
      exact ⟨(r%10,r/10), by simp only [mem_product, mem_range]; omega, by dsimp; omega⟩
  rw [e]
  apply Nat.ModEq.sum
  intro b hb
  rw [lane_sum]
  exact Nat.ModEq.sum fun k hk => line_spec b k (mem_range.mp hb) (mem_range.mp hk)

theorem ws_spec (n : ℕ) : ws n ≡ ∑ w ∈ range n, B^(w^2) [MOD modN] := by
  induction n with
  | zero => rw [ws, range_zero, sum_empty]
  | succ w ih =>
    rw [ws, sum_range_succ, sq]
    exact ih.add (unitAt_spec _)

end Sun135

namespace Sun135
open Finset

variable {α : Type} (s : Finset α) (f : α → ℕ)

def multiplicity (p : ℕ) : ℕ := (s.filter (fun t => f t = p)).card

-- Reindex the sum by the lengths up to a fixed place.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L363-L381 (via LTS Wiki)
theorem grouping (p : ℕ) :
    (∑ t ∈ s, B^(f t)) ≡ ∑ j ∈ range (p+1), B^j * multiplicity s f j
      [MOD B^(p+1)] := by
  have e := sum_fiberwise_eq_sum_filter' s (range (p+1)) f (fun j => B^j)
  have h : (∑ j ∈ range (p+1), B^j * multiplicity s f j) =
      ∑ t ∈ s with f t ∈ range (p+1), B^(f t) := by
    rw [← e]
    apply sum_congr rfl
    intro j _
    simp [multiplicity, mul_comm]
  rw [h, sum_filter]
  apply Nat.ModEq.sum
  intro t _
  split
  · rfl
  · apply Nat.modEq_zero_iff_dvd.mpr
    apply pow_dvd_pow
    simp only [mem_range] at *
    omega

theorem low_bound (p : ℕ) (h : ∀ j < p, multiplicity s f j < B) :
    ∑ j ∈ range p, B^j * multiplicity s f j < B^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := ih (fun j hj => h j (by omega))
    have c := Nat.mul_le_mul_left (B^p) (h p (Nat.lt_succ_self p))
    rw [Nat.mul_succ] at c
    rw [sum_range_succ, pow_succ]
    omega

def slot (v p : ℕ) := (v >>> (width*p)) % B

theorem read_slot {v p : ℕ} (he : v ≡ ∑ t ∈ s, B^(f t) [MOD modN])
    (hp : p ≤ cap) (hb : ∀ j ≤ cap, multiplicity s f j < B) :
    slot v p = multiplicity s f p := by
  have hd : B^(p+1) ∣ modN := by rw [modulus_eq]; exact pow_dvd_pow B (by omega)
  have hx := (he.of_dvd hd).trans (grouping s f p)
  have small := low_bound s f p (fun j hj => hb j (by omega))
  have hm := hb p hp
  have hpow : 0 < B^p := Nat.pow_pos base_pos
  rw [sum_range_succ] at hx
  have high : (∑ j ∈ range p, B^j * multiplicity s f j) +
      B^p * multiplicity s f p < B^p * B := by
    have c := Nat.mul_le_mul_left (B^p) hm
    rw [Nat.mul_succ] at c
    omega
  have hdv : v % (B^p*B) = (∑ j ∈ range p, B^j * multiplicity s f j) +
      B^p * multiplicity s f p := by
    unfold Nat.ModEq at hx
    rw [pow_succ, Nat.mod_eq_of_lt high] at hx
    exact hx
  rw [slot, Nat.shiftRight_eq_div_pow, pow_mul]
  change v / B^p % B = _
  rw [← Nat.mod_mul_right_div_self, hdv, Nat.add_mul_div_left _ _ hpow,
    Nat.div_eq_of_lt small, zero_add]

end Sun135

namespace Sun135
open Finset

variable (R : ℕ)

def part (u : (ℕ × ℕ × ℕ)) := u.1^2 + u.2.1^2 + u.2.2^2

def index (u : (ℕ × ℕ × ℕ)) := u.1 + 3*u.2.1

def triples : Finset (ℕ × ℕ × ℕ) :=
  (range R ×ˢ range R ×ˢ range 445).filter fun u =>
    index u < R ∧ IsSquare (index u + 5*u.2.2)

def box := (triples R) ×ˢ range 445
def energy (u : (ℕ × ℕ × ℕ) × ℕ) := part u.1 + u.2^2

set_option maxRecDepth 2200 in
theorem fixed_index (r : ℕ) (hr : r < R) :
    A r * Z r = ∑ u ∈ (triples R) with index u = r, B^(part u) := by
  let g := fun p : ℕ × ℕ => B^((r-3*p.1)^2+p.1^2) * B^(p.2^2)
  have e : A r * Z r = ∑ p ∈ range (r/3+1) ×ˢ Zset r, g p := by
    rw [A, Z, sum_mul_sum, sum_product]
  rw [e]
  refine sum_bij (fun p _ => (r-3*p.1, p.1, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨y,z⟩ hp
    simp only [mem_filter, triples, Zset, mem_product, mem_range] at hp ⊢
    dsimp only [index]
    rw [show r-3*y+3*y = r by omega]
    exact ⟨⟨⟨by omega, by omega, hp.2.1⟩, hr, hp.2.2⟩, rfl⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact congrArg Prod.snd h
  · rintro ⟨x,y,z⟩ hu
    simp only [mem_filter, triples, mem_product, mem_range] at hu
    dsimp only [index] at hu
    obtain ⟨⟨⟨_, _, hz⟩, _, hsq⟩, eq⟩ := hu
    rw [eq] at hsq
    exact ⟨(y,z), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_filter.mpr ⟨mem_range.mpr hz, hsq⟩⟩, by dsimp; rw [show r-3*y = x by omega]⟩
  · rintro ⟨y,z⟩ _
    exact (pow_add B ((r-3*y)^2+y^2) (z^2)).symm

set_option maxRecDepth 2200 in
theorem meaning {x : ℕ} (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) : x * ws 445 ≡ ∑ u ∈ (box R), B^(energy u) [MOD modN] := by
  have toRange : ∀ u ∈ (triples R), index u ∈ range R :=
    by
      intro t ht
      unfold triples at ht
      rw [mem_filter] at ht
      exact mem_range.mpr ht.2.1
  have e : (∑ r ∈ range R, A r * Z r) = ∑ u ∈ (triples R), B^(part u) := by
    rw [← sum_fiberwise_of_maps_to toRange (fun u => B^(part u))]
    exact sum_congr rfl fun i hi => fixed_index R i (mem_range.mp hi)
  have op : (∑ u ∈ (box R), B^(energy u)) =
      (∑ r ∈ range R, A r * Z r) * (∑ w ∈ range 445, B^(w^2)) := by
    rw [e, sum_mul_sum]
    unfold box
    rw [sum_product]
    simp only [energy, pow_add]
  rw [op]
  exact spec.mul (ws_spec 445)

-- This is exactly the triple set in step H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L484-L486 (via LTS Wiki)
def targets (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (p.sqrt+1) ×ˢ range (p.sqrt+1) ×ˢ range (p.sqrt+1)).filter fun t =>
    part t ≤ p ∧ IsSquare (p-part t) ∧ IsSquare (index t + 5*t.2.2)

theorem bounds (p : ℕ) (hp : p ≤ cap) : p.sqrt < 445 := by
  exact Nat.sqrt_lt.mpr (lt_of_le_of_lt hp (by decide))

theorem coord {a d : ℕ} (h : a^2 ≤ d) : a ≤ d.sqrt :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

set_option maxRecDepth 2200 in
theorem count (hR : 1410 ≤ R) (p : ℕ) (hp : p ≤ cap) :
    multiplicity (box R) energy p = (targets p).card := by
  unfold multiplicity
  refine card_bij (fun u _ => u.1) ?_ ?_ ?_
  · rintro ⟨⟨x,y,z⟩,w⟩ hu
    simp only [box, triples, targets, mem_filter, mem_product, mem_range] at hu ⊢
    dsimp only [energy, part, index] at hu ⊢
    obtain ⟨⟨⟨_, _, hsq⟩, _⟩, he⟩ := hu
    refine ⟨⟨Nat.lt_succ_of_le (coord (by omega)), Nat.lt_succ_of_le (coord (by omega)),
      Nat.lt_succ_of_le (coord (by omega))⟩, by omega, ⟨w, ?_⟩, hsq⟩
    rw [← sq]
    omega
  · rintro ⟨u,w⟩ hu ⟨v,j⟩ hv h
    change u = v at h
    rw [mem_filter] at hu hv
    have e := hu.2
    have d := hv.2
    simp only [energy, sq] at e d
    rw [h] at e
    have wj := Nat.mul_self_inj.mp (show w*w = j*j by omega)
    exact Prod.ext h wj
  · rintro ⟨x,y,z⟩ hu
    simp only [targets, mem_filter, mem_product, mem_range] at hu
    dsimp only [index, part] at hu
    obtain ⟨⟨hx,hy,hz⟩, hl, ⟨w, hw⟩, hs⟩ := hu
    have hm := bounds p hp
    have he : x^2+y^2+z^2+w^2=p := by rw [sq w]; omega
    have hi : x + 3*y < 1410 := by
      have hq : (x + 3*y)^2 ≤ 10*(x^2+y^2) := by
        zify
        nlinarith [sq_nonneg (3*(x:ℤ) - y)]
      by_contra! hn
      have hg := Nat.mul_self_le_mul_self hn
      rw [← sq (x + 3*y)] at hg
      unfold cap at hp
      omega
    have wl := coord (show w^2 ≤ p by omega)
    refine ⟨((x,y,z),w), ?_, rfl⟩
    simp only [box, triples, mem_filter, mem_product, mem_range]
    dsimp only [energy, part, index]
    exact ⟨⟨⟨⟨by omega, by omega, by omega⟩, by omega, hs⟩, by omega⟩, he⟩

theorem small (hR : 1410 ≤ R) (p : ℕ) (hp : p ≤ cap) : multiplicity (box R) energy p < B := by
  rw [count R hR p hp, targets]
  apply lt_of_le_of_lt (card_filter_le _ _)
  rw [card_product, card_product, card_range]
  have m := bounds p hp
  have h : p.sqrt+1 ≤ 445 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul h (Nat.mul_le_mul h h)) (by decide)

theorem recover_aux (hR : 1410 ≤ R) {x : ℕ}
    (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) {p : ℕ} (hp : p ≤ cap) :
    slot (product x (ws 445)) p = (targets p).card :=
  (read_slot (box R) energy (meaning R spec) hp (small R hR)).trans (count R hR p hp)

theorem recover_count {p : ℕ} (hp : p ≤ cap) :
    slot expansion p = (targets p).card :=
  recover_aux 1410 le_rfl all_spec hp

end Sun135

namespace Sun135

-- Only p ≤ 197551 is used. Thus division by 2 through 444 suffices.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L550-L552 (via LTS Wiki)
def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (p < (k+2)*(k+2)) || p%(k+2) != 0) && trial p k

theorem trial_spec {p k : ℕ} (ht : trial p k = true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ k+1 → m*m ≤ p → ¬ m ∣ p := by
  induction k with
  | zero => intro m hm hk; omega
  | succ k ih =>
    rw [trial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    intro m hm hk he
    rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · exact fun hd => ht.1.elim (fun h => Nat.not_lt_of_ge he h) (fun h => h (Nat.mod_eq_zero_of_dvd hd))
    · exact ih ht.2 m hm (by omega) he

def examine (v start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, table =>
    let p := table%262144
    decide (2 ≤ p ∧ p ≤ cap) && trial p 443 && (slot v p == start+k) &&
      examine v start k (table/262144)

theorem examine_spec {v start m t : ℕ} (ht : examine v start m t = true) :
    ∀ n : ℕ, start ≤ n → n < start+m →
      ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot v p = n := by
  induction m generalizing t with
  | zero => intro n hn hi; omega
  | succ m ih =>
    rw [examine] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨hp,hu⟩, ht⟩, eq⟩, rest⟩ := ht
    intro n hn hi
    by_cases en : n = start+m
    · refine ⟨t%262144, Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩, hu, eq.trans en.symm⟩
      intro a ha hy
      have up := Nat.sqrt_lt.mpr (show t%262144 < 445*445 from hu.trans_lt (by decide))
      exact trial_spec ht a ha (by omega) (Nat.le_sqrt.mp hy)
    · exact ih rest n hn (by omega)

end Sun135

namespace Sun135

-- Each group of 50 witnesses encodes the last prime in its least significant 18 bits.

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table1001 : PLift (examine hint 1001 50
    0x62e6592117214dde87660657b99601257711684059259595e57d196444598916bb2597b1616c583b96e84d7ea960a25a0a16292591716c225856967a25aa735e805949966a25a80965d658679723658749704e561216fe45ad3164805933162a458b5961b45b3e9658e5c8c16e8e5d3b9 = true) :=
  ⟨by decide +kernel⟩

theorem part1001 : ∀ n : ℕ, 1001 ≤ n → n < 1051 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1001.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table1051 : PLift (examine hint 1051 50
    0x698e57f5162405df7766ac5a3d16b2659c81657a5e35365b859d2166165a2c163ee5f1416772587616e045d4d168dc5c28964185e74367ec5b56979a458cb97cda5d7f16b8c5cc8163ba5a9f968a05aa416bda58af967565a1d16b625f4716ccc5f2d7761a5b6016c2e59841729a5a0e1 = true) :=
  ⟨by decide +kernel⟩

theorem part1051 : ∀ n : ℕ, 1051 ≤ n → n < 1101 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1051.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table1101 : PLift (examine hint 1101 50
    0x6d065ad196c525a7d1651a5ce0177685ff0181fa5b0a16ade5d219756a5b4698228dbf297cec5aa716daa5b9c16fea5cb4970a8610b364de5ccd978485cf01743e5c8e965685ca71753a5e2a171ce703af724c5a561802c5dfe1710e5d78977945b21174205d1c16f405d9e9695e60cd1 = true) :=
  ⟨by decide +kernel⟩

theorem part1101 : ∀ n : ℕ, 1101 ≤ n → n < 1151 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1101.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table1151 : PLift (examine hint 1151 50
    0x6dd85f8a972945d84373e65bdc17aca5c59172dc609b78ac45c871714a5d8a9ae0bdf2a174b05df9976c85f891701e5e6616df05f58979485dcb17f00dbb517ace5d6997ff85ea3979625fdd1751e5d5917f926074179185d4918122606517c3c602218a4cdd159782a5de2183c25f9d9 = true) :=
  ⟨by decide +kernel⟩

theorem part1151 : ∀ n : ℕ, 1151 ≤ n → n < 1201 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1151.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table1201 : PLift (examine hint 1201 50
    0x7890615d17af25fa11805c62d6975125f5c182845f7597e10621d18a8260bf187ae60539806a5f1097c0e5f5e981965ec917dda600397d445e19984465f5017e2e670238524611c1793062f0976245ec597f2660c1180a060509835c5fd217e7e603a17fb4608e77ce061cd17e1661a09 = true) :=
  ⟨by decide +kernel⟩

theorem part1201 : ∀ n : ℕ, 1201 ≤ n → n < 1251 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1201.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table1251 : PLift (examine hint 1251 50
    0x87ea610b99d326264391f4e2e1982f0622198136614a9772e600e18ea264b879524dfc498d2e62f9181f4629e18ff265723842861fc18b54614c988fe63d7189f264d61834461c018b08621b187a263e91892861a7993306075990ae61e2992a663d5989d06b5678dc6647a9934c62cc9 = true) :=
  ⟨by decide +kernel⟩

theorem part1251 : ∀ n : ℕ, 1251 ≤ n → n < 1301 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table1251.down

theorem witnesses (n : ℕ) (hl : 1000 < n) (hu : n ≤ 1300) :
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n := by
  by_cases h1001 : n < 1051
  · exact part1001 n (by omega) h1001
  by_cases h1051 : n < 1101
  · exact part1051 n (by omega) h1051
  by_cases h1101 : n < 1151
  · exact part1101 n (by omega) h1101
  by_cases h1151 : n < 1201
  · exact part1151 n (by omega) h1151
  by_cases h1201 : n < 1251
  · exact part1201 n (by omega) h1201
  exact part1251 n (by omega) (by omega)

end Sun135

open Sun135

theorem OMA.solution : OMA.R_oeis_a276533_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p, hp, hc, he⟩ := witnesses n hl hu
  refine ⟨p, hp, ?_⟩
  change (targets p).card = n
  exact (recover_count hc).symm.trans ((congrArg (fun a => slot a p) expansion_eq).trans he)

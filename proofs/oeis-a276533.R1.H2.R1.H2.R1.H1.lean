import OMAReductions.R_oeis_a276533_R1_H2_R1_H2_R1

-- Step oeis-a276533.R1.H2.R1.H2.R1.H1
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e74f2ca4ef92516da60ad0b1a125e70462002e4/proofs/oeis-a276533.R1.H1.lean (via LTS Wiki)

/-!
# Representation counts 1301 through 2600 at primes for A276533

This extends the method of @Cameron-Lyons (counts 16 through 1000)
and @oneski (counts 1001 through 1300, LTS submission 173603).
The new interval inherits from the preceding reductions the
filtered triple count, with the fourth square determined by subtraction.

The packed coefficients generate candidates internally. Each of the
1300 witnesses is checked for primality and for the required count.
No claim of least witnesses or of existence beyond this interval is needed.

For r = x + 3y, advancing by (1,3) increases x² + y² by 2r + 10.
Boundary contributions account for the remaining pairs. Multiplication
by the polynomial of admissible z and then of w counts the representations.
For p ≤ 421607 every coordinate is at most 649 and r² ≤ 10p, so r < 2100.
The square roots of r + 5z are below 74. A digit in base 2^29 holds a
whole coefficient since 650³ < 2^29 and w is unique for a fixed triple.
Higher terms are discarded modulo the power at digit 421608.
-/

namespace Sun135Next

def width : ℕ := 29
def cap : ℕ := 421607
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
    if r ≤ s*s ∧ d%5 = 0 ∧ d/5 ≤ 649 then
      zs r s + unitAt ((d/5)*(d/5))
    else zs r s

def line (b k : ℕ) : ℕ :=
  let z := zs (b+10*k) 74
  if z == 0 then 0 else rows b k * z % modN

def lane (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => lane b k + line b k

def allLanes : ℕ → ℕ
  | 0 => 0
  | b+1 => allLanes b + lane b 210

def ws : ℕ → ℕ
  | 0 => 0
  | w+1 => ws w + unitAt (w*w)

-- A named product. Comparing a closed `a * b` with a constant would make the
-- kernel evaluate every lane again.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L74-L74 (via LTS Wiki)
def product (x y : ℕ) : ℕ := x * y

def expansion : ℕ := product (allLanes 10) (ws 650)

end Sun135Next

namespace Sun135Next

-- These are untrusted arithmetic hints. Each is compared to the full
-- recurrence in the kernel before being used.
-- The comparisons are stored in definitions so that they run one at a time,
-- which keeps the memory needed by the kernel small.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L86-L86 (via LTS Wiki)
def band (b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => band b j k + line b (j+k)

theorem band_spec (b j n : ℕ) : lane b (j+n) = lane b j + band b j n := by
  induction n with
  | zero => simp [band]
  | succ k ih =>
    rw [← Nat.add_assoc, lane, ih, band, Nat.add_assoc]

theorem joinLane (b : ℕ) (u : {x : ℕ // lane b 105 = x})
    (v : {x : ℕ // band b 105 105 = x}) : lane b 210 = u.val + v.val :=
  (band_spec b 105 105).trans (congrArg₂ Nat.add u.property v.property)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low0 : {x : ℕ // lane 0 105 = x} :=
  ⟨eval% lane 0 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high0 : {x : ℕ // band 0 105 105 = x} :=
  ⟨eval% band 0 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low1 : {x : ℕ // lane 1 105 = x} :=
  ⟨eval% lane 1 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high1 : {x : ℕ // band 1 105 105 = x} :=
  ⟨eval% band 1 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low2 : {x : ℕ // lane 2 105 = x} :=
  ⟨eval% lane 2 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high2 : {x : ℕ // band 2 105 105 = x} :=
  ⟨eval% band 2 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low3 : {x : ℕ // lane 3 105 = x} :=
  ⟨eval% lane 3 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high3 : {x : ℕ // band 3 105 105 = x} :=
  ⟨eval% band 3 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low4 : {x : ℕ // lane 4 105 = x} :=
  ⟨eval% lane 4 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high4 : {x : ℕ // band 4 105 105 = x} :=
  ⟨eval% band 4 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low5 : {x : ℕ // lane 5 105 = x} :=
  ⟨eval% lane 5 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high5 : {x : ℕ // band 5 105 105 = x} :=
  ⟨eval% band 5 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low6 : {x : ℕ // lane 6 105 = x} :=
  ⟨eval% lane 6 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high6 : {x : ℕ // band 6 105 105 = x} :=
  ⟨eval% band 6 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low7 : {x : ℕ // lane 7 105 = x} :=
  ⟨eval% lane 7 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high7 : {x : ℕ // band 7 105 105 = x} :=
  ⟨eval% band 7 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low8 : {x : ℕ // lane 8 105 = x} :=
  ⟨eval% lane 8 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high8 : {x : ℕ // band 8 105 105 = x} :=
  ⟨eval% band 8 105 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def low9 : {x : ℕ // lane 9 105 = x} :=
  ⟨eval% lane 9 105, by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
def high9 : {x : ℕ // band 9 105 105 = x} :=
  ⟨eval% band 9 105 105, by decide +kernel⟩

def collect : ℕ := product (0 + (low0.val + high0.val) + (low1.val + high1.val) + (low2.val + high2.val) + (low3.val + high3.val) + (low4.val + high4.val) + (low5.val + high5.val) + (low6.val + high6.val) + (low7.val + high7.val) + (low8.val + high8.val) + (low9.val + high9.val)) (ws 650)

def hint : ℕ := eval% collect

set_option maxHeartbeats 10000000 in
def collected : PLift (collect = hint) := ⟨by decide +kernel⟩

theorem lanes_add (b : ℕ) {x y : ℕ} (h : allLanes b = x) (hl : lane b 210 = y) :
    allLanes (b+1) = x + y := by rw [allLanes, h, hl]

theorem lanes_ten : allLanes 10 =
    0 + (low0.val + high0.val) + (low1.val + high1.val) + (low2.val + high2.val) + (low3.val + high3.val) + (low4.val + high4.val) + (low5.val + high5.val) + (low6.val + high6.val) + (low7.val + high7.val) + (low8.val + high8.val) + (low9.val + high9.val) :=
  lanes_add 9 (lanes_add 8 (lanes_add 7 (lanes_add 6 (lanes_add 5 (lanes_add 4 (lanes_add 3 (lanes_add 2 (lanes_add 1 (lanes_add 0 rfl (joinLane 0 low0 high0)) (joinLane 1 low1 high1)) (joinLane 2 low2 high2)) (joinLane 3 low3 high3)) (joinLane 4 low4 high4)) (joinLane 5 low5 high5)) (joinLane 6 low6 high6)) (joinLane 7 low7 high7)) (joinLane 8 low8 high8)) (joinLane 9 low9 high9)

theorem expansion_eq : expansion = hint :=
  (congrArg (fun x => product x (ws 650)) lanes_ten).trans collected.down

end Sun135Next

namespace Sun135Next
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

end Sun135Next

namespace Sun135Next
open Finset

def wanted (r s : ℕ) : Prop :=
  r ≤ s*s ∧ (s*s-r)%5 = 0 ∧ (s*s-r)/5 ≤ 649

instance (r s : ℕ) : Decidable (wanted r s) := by unfold wanted; infer_instance

def Zset (r : ℕ) := (range 650).filter fun z => IsSquare (r+5*z)
def Z (r : ℕ) : ℕ := ∑ z ∈ Zset r, B^(z^2)

theorem squareScan (r k : ℕ) :
    zs r k = ∑ s ∈ (range k).filter (wanted r), unitAt (((s*s-r)/5)^2) := by
  rw [sum_filter]
  induction k with
  | zero => simp [zs]
  | succ k ih =>
    rw [zs, sum_range_succ, ih]
    by_cases h : wanted r k
    · rw [if_pos h, if_pos (show r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 649 from h), sq]
    · rw [if_neg h, if_neg (show ¬ (r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 649) from h),
        add_zero]

theorem zs_spec (r : ℕ) (hr : r < 2100) : zs r 74 ≡ Z r [MOD modN] := by
  have eq : zs r 74 = ∑ z ∈ Zset r, unitAt (z^2) := by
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
      have sl : s < 74 := by
        by_contra! hn
        have := Nat.mul_self_le_mul_self hn
        omega
      exact ⟨s, mem_filter.mpr ⟨mem_range.mpr sl, by unfold wanted; omega⟩, by omega⟩
  rw [eq, Z]
  exact Nat.ModEq.sum fun _ _ => unitAt_spec _

theorem line_spec (b k : ℕ) (hb : b < 10) (hk : k < 210) :
    line b k ≡ A (b+10*k) * Z (b+10*k) [MOD modN] := by
  have h := (rows_spec b k hb).mul (zs_spec (b+10*k) (by omega))
  unfold line
  dsimp only
  split
  · have hz : zs (b+10*k) 74 = 0 := eq_of_beq (by assumption)
    rw [hz, mul_zero] at h
    exact h
  · exact (Nat.mod_modEq _ modN).trans h

theorem lane_sum (b m : ℕ) : lane b m = ∑ k ∈ range m, line b k := by
  induction m with
  | zero => simp [lane]
  | succ k ih => rw [lane, sum_range_succ, ih]

theorem all_sum (m : ℕ) : allLanes m = ∑ b ∈ range m, lane b 210 := by
  induction m with
  | zero => simp [allLanes]
  | succ b ih => rw [allLanes, sum_range_succ, ih]

theorem all_spec : allLanes 10 ≡ ∑ r ∈ range 2100, A r * Z r [MOD modN] := by
  rw [all_sum]
  have e : (∑ r ∈ range 2100, A r * Z r) =
      ∑ b ∈ range 10, ∑ k ∈ range 210, A (b+10*k) * Z (b+10*k) := by
    let g := fun p : ℕ × ℕ => A (p.1+10*p.2) * Z (p.1+10*p.2)
    rw [← show (∑ p ∈ range 10 ×ˢ range 210, g p) = _ from sum_product _ _ g]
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

end Sun135Next

namespace Sun135Next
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

end Sun135Next

namespace Sun135Next
open Finset

variable (R : ℕ)

def part (u : (ℕ × ℕ × ℕ)) := u.1^2 + u.2.1^2 + u.2.2^2

def index (u : (ℕ × ℕ × ℕ)) := u.1 + 3*u.2.1

def triples : Finset (ℕ × ℕ × ℕ) :=
  (range R ×ˢ range R ×ˢ range 650).filter fun u =>
    index u < R ∧ IsSquare (index u + 5*u.2.2)

def box := (triples R) ×ˢ range 650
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
theorem meaning {x : ℕ} (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) : x * ws 650 ≡ ∑ u ∈ (box R), B^(energy u) [MOD modN] := by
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
      (∑ r ∈ range R, A r * Z r) * (∑ w ∈ range 650, B^(w^2)) := by
    rw [e, sum_mul_sum]
    unfold box
    rw [sum_product]
    simp only [energy, pow_add]
  rw [op]
  exact spec.mul (ws_spec 650)

-- This is exactly the triple set in step H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L484-L486 (via LTS Wiki)
def targets (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (p.sqrt+1) ×ˢ range (p.sqrt+1) ×ˢ range (p.sqrt+1)).filter fun t =>
    part t ≤ p ∧ IsSquare (p-part t) ∧ IsSquare (index t + 5*t.2.2)

theorem bounds (p : ℕ) (hp : p ≤ cap) : p.sqrt < 650 := by
  exact Nat.sqrt_lt.mpr (lt_of_le_of_lt hp (by decide))

theorem coord {a d : ℕ} (h : a^2 ≤ d) : a ≤ d.sqrt :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

set_option maxRecDepth 2200 in
theorem count (hR : 2100 ≤ R) (p : ℕ) (hp : p ≤ cap) :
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
    have hi : x + 3*y < 2100 := by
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

theorem small (hR : 2100 ≤ R) (p : ℕ) (hp : p ≤ cap) : multiplicity (box R) energy p < B := by
  rw [count R hR p hp, targets]
  apply lt_of_le_of_lt (card_filter_le _ _)
  rw [card_product, card_product, card_range]
  have m := bounds p hp
  have h : p.sqrt+1 ≤ 650 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul h (Nat.mul_le_mul h h)) (by decide)

theorem recover_aux (hR : 2100 ≤ R) {x : ℕ}
    (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) {p : ℕ} (hp : p ≤ cap) :
    slot (product x (ws 650)) p = (targets p).card :=
  (read_slot (box R) energy (meaning R spec) hp (small R hR)).trans (count R hR p hp)

theorem recover_count {p : ℕ} (hp : p ≤ cap) :
    slot expansion p = (targets p).card :=
  recover_aux 2100 le_rfl all_spec hp

end Sun135Next

namespace Sun135Next

-- Only p ≤ 421607 is used. Thus division by 2 through 649 suffices.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L550-L552 (via LTS Wiki)
def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => p%(k+2) != 0 && trial p k

theorem trial_spec {p k : ℕ} (h : trial p k = true) :
    ∀ j : ℕ, 2 ≤ j → j ≤ k+1 → ¬ j ∣ p := by
  induction k with
  | zero => intro j h₁ h₂; omega
  | succ k ih =>
    rw [trial, Bool.and_eq_true, bne_iff_ne] at h
    intro j h₁ h₂
    rcases h₂.eq_or_lt with rfl | lt
    · exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 j h₁ (by omega)

-- The sieve only proposes witnesses. Extract 128 coefficients at a time
-- so that the search need not shift a multi-megabit value for every prime.
-- The trusted checks below verify each proposed prime and its coefficient.
def proposals : ℕ := Id.run do
  -- A geometric progression marks the multiples from 2i up to the cap.
  let mut marked := 3
  for i in [2:650] do
    let copies := cap/i-1
    let repeats := ((1 <<< (i*copies)) - 1) / ((1 <<< i) - 1)
    marked := marked ||| (repeats <<< (2*i))
  let mut answer := Array.replicate 2601 0
  let mut rest := hint
  for i in [:cap/128+1] do
    let mut chunk := rest % (1 <<< (128*width))
    rest := rest >>> (128*width)
    let mask := marked % (1 <<< 128)
    marked := marked >>> 128
    for j in [:128] do
      let p := 128*i+j
      if p ≤ cap && !(mask.testBit j) then
        let n := chunk%B
        if 1300 < n && n ≤ 2600 && answer[n]! == 0 then
          answer := answer.set! n p
      chunk := chunk >>> width
  let mut out := 0
  for i in [1301:2601] do out := (out <<< 19) + answer[i]!
  return out

def digits : ℕ := eval% proposals

def examine (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, t =>
    let p := (t%524288)
    decide (2 ≤ p ∧ p ≤ cap) && trial p 648 && (slot hint p == s+m) &&
      examine s m (t/524288)

def found (n : ℕ) := ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n

theorem examine_spec {s m t : ℕ} (ht : examine s m t = true) :
    ∀ n : ℕ, s ≤ n → n < s+m → found n := by
  induction m generalizing t with
  | zero => intro n hn hi; omega
  | succ m ih =>
    rw [examine] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨hp,hu⟩, ht⟩, eq⟩, rest⟩ := ht
    intro n hn hi
    by_cases en : n = s+m
    · refine ⟨_, Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩, hu, eq.trans en.symm⟩
      intro a ha hy
      have up := Nat.sqrt_lt.mpr (show (t%524288) < 650*650 from hu.trans_lt (by decide))
      exact trial_spec ht a ha (by omega)
    · exact ih rest n hn (by omega)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
def table1301 : PLift (examine 1301 260 (digits >>> 19760) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
def table1561 : PLift (examine 1561 260 (digits >>> 14820) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
def table1821 : PLift (examine 1821 260 (digits >>> 9880) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
def table2081 : PLift (examine 2081 260 (digits >>> 4940) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
def table2341 : PLift (examine 2341 260 (digits >>> 0) = true) :=
  ⟨by decide +kernel⟩

theorem witnesses (n : ℕ) (hl : 1300 < n) (hu : n ≤ 2600) : found n := by
  by_cases h1301 : n < 1561
  · exact examine_spec table1301.down n hl h1301
  by_cases h1561 : n < 1821
  · exact examine_spec table1561.down n (Nat.le_of_not_lt h1301) h1561
  by_cases h1821 : n < 2081
  · exact examine_spec table1821.down n (Nat.le_of_not_lt h1561) h1821
  by_cases h2081 : n < 2341
  · exact examine_spec table2081.down n (Nat.le_of_not_lt h1821) h2081
  exact examine_spec table2341.down n (Nat.le_of_not_lt h2081) (Nat.lt_succ_of_le hu)
end Sun135Next

open Sun135Next

theorem OMA.solution : OMA.R_oeis_a276533_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p, hp, hc, he⟩ := witnesses n hl hu
  refine ⟨p, hp, ?_⟩
  change (targets p).card = n
  exact (recover_count hc).symm.trans ((congrArg (fun a => slot a p) expansion_eq).trans he)

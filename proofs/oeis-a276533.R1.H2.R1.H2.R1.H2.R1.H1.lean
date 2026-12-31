import OMAReductions.R_oeis_a276533_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A276533 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63e305fbfb916c9eabce437f1785956f7912c401/proofs/oeis-a276533.R1.H2.R1.H2.R1.H1.lean
-- Credit: @oneski and @Cameron-Lyons for the packed counting argument and
-- the preceding intervals. The coefficient interpretation and the
-- recurrence for pairs with fixed x+3y below are adapted from their proofs.
-- Credit: @max-otc for the original statement.

/-!
# Prime witnesses for the 1-3-5 counts

Use base 2^30 and work modulo the power at index 1032234. For every
energy through 1032233 a coordinate is at most 1015, so 1016³ < 2^30
bounds the coefficient by counting the first three coordinates. The
fourth is determined. Also (x+3y)² ≤ 10(x²+y²), so x+3y < 3220.

The reverse recurrence in pass uses an affine function of the first row
of each remaining interval. Only its boundary terms require shifts.
The final product with the series of fourth squares is taken once.
Each precomputed state is checked for equality by kernel reduction.
-/

namespace PrimeCounts5200

def width : ℕ := 30
def cap : ℕ := 1032233
def modN : ℕ := 1 <<< (width * (cap+1))

def unitAt (u : ℕ) : ℕ := if u ≤ cap then 1 <<< (width*u) else 0

def zs (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    let d := s*s-r
    if r ≤ s*s ∧ d%5 = 0 ∧ d/5 ≤ 1015 then
      zs r s + unitAt ((d/5)*(d/5))
    else zs r s

def clip (v : ℕ) : ℕ := v &&& (modN-1)

def move (v u : ℕ) : ℕ := if u ≤ cap then v <<< (width*u) else 0

def boundary (v r : ℕ) : ℕ :=
  move v (r*r) +
  (if 3 ≤ r then move v ((r-3)*(r-3)+1) else 0) +
  (if 6 ≤ r then move v ((r-6)*(r-6)+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then move v ((r/3)*(r/3)) else 0)

/- Process one residue class of x+3y in descending order. The contribution
   of the remaining rows is affine in the polynomial of the first row.
   Its two coefficients form the state. This replaces a large polynomial
   multiplication per row by shifts for just the boundary terms. -/
def pass (r : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, v => v
  | k+1, v =>
    let t := pass (r+10) k v
    (clip (zs r 92 + (t.1 <<< (width*(2*r+10)))),
     clip (t.2 + boundary t.1 (r+10)))

def roll (r k : ℕ) := pass r k (0,0)

theorem split_pass (r k m : ℕ) :
    roll r (k+m) = pass r k (roll (r+10*k) m) := by
  induction k generalizing r with
  | zero => simp [roll, pass]
  | succ k ih =>
    rw [Nat.succ_add, roll, pass]
    change (clip (zs r 92 + ((roll (r+10) (k+m)).1 <<< (width*(2*r+10)))),
      clip ((roll (r+10) (k+m)).2 + boundary (roll (r+10) (k+m)).1 (r+10))) = _
    rw [ih, show r+10*(k+1) = r+10+10*k by omega]
    rfl

def attach (r k m : ℕ) (a : {x // roll (r+10*k) m = x})
    (b : {y // pass r k a.val = y}) : {y // roll r (k+m) = y} :=
  ⟨b.val, (split_pass r k m).trans ((congrArg (pass r k) a.property).trans b.property)⟩

def lane (b : ℕ) : ℕ :=
  let a := roll b 322
  clip (a.2 + boundary a.1 b)

def allLanes : ℕ → ℕ
  | 0 => 0
  | b+1 => allLanes b + lane b

def ws : ℕ → ℕ
  | 0 => 0
  | w+1 => ws w + unitAt (w*w)

-- A named product. Comparing a closed `a * b` with a constant would make the
-- kernel evaluate every lane again.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L74-L74 (via LTS Wiki)
def product (x y : ℕ) : ℕ := x * y

def expansion : ℕ := product (allLanes 10) (ws 1016)

end PrimeCounts5200

namespace PrimeCounts5200
open Finset

def B : ℕ := 2^width

theorem base_pos : 0 < B := by decide

theorem modulus_aux (j : ℕ) : 1 <<< (width*j) = B^j := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, B]

theorem modulus_eq : modN = B^(cap+1) := modulus_aux (cap+1)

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

end PrimeCounts5200

namespace PrimeCounts5200
open Finset

def wanted (r s : ℕ) : Prop :=
  r ≤ s*s ∧ (s*s-r)%5 = 0 ∧ (s*s-r)/5 ≤ 1015

instance (r s : ℕ) : Decidable (wanted r s) := by unfold wanted; infer_instance

def Zset (r : ℕ) := (range 1016).filter fun z => IsSquare (r+5*z)
def Z (r : ℕ) : ℕ := ∑ z ∈ Zset r, B^(z^2)

theorem squareScan (r k : ℕ) :
    zs r k = ∑ s ∈ (range k).filter (wanted r), unitAt (((s*s-r)/5)^2) := by
  rw [sum_filter]
  induction k with
  | zero => simp [zs]
  | succ k ih =>
    rw [zs, sum_range_succ, ih]
    by_cases h : wanted r k
    · rw [if_pos h, if_pos (show r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 1015 from h), sq]
    · rw [if_neg h, if_neg (show ¬ (r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 1015) from h),
        add_zero]

theorem zs_spec (r : ℕ) (hr : r < 3220) : zs r 92 ≡ Z r [MOD modN] := by
  have eq : zs r 92 = ∑ z ∈ Zset r, unitAt (z^2) := by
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
      have sl : s < 92 := by
        by_contra! hn
        have := Nat.mul_self_le_mul_self hn
        omega
      exact ⟨s, mem_filter.mpr ⟨mem_range.mpr sl, by unfold wanted; omega⟩, by omega⟩
  rw [eq, Z]
  exact Nat.ModEq.sum fun _ _ => unitAt_spec _

theorem clip_aux (v j : ℕ) : v &&& ((1 <<< j)-1) ≡ v [MOD (1 <<< j)] := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_modEq _ _

theorem clip_spec (v : ℕ) : clip v ≡ v [MOD modN] :=
  clip_aux v (width*(cap+1))

theorem move_spec (v u : ℕ) : move v u ≡ B^u * v [MOD modN] := by
  have e : move v u = unitAt u * v := by
    unfold move unitAt
    split
    · simp [Nat.shiftLeft_eq, mul_comm]
    · simp
  rw [e]
  exact (unitAt_spec u).mul_right _

theorem boundary_spec (v r : ℕ) : boundary v r ≡ E r * v [MOD modN] := by
  have h (p : Prop) [Decidable p] (u : ℕ) :
      (if p then move v u else 0) ≡ (if p then B^u else 0) * v [MOD modN] := by
    split
    · exact move_spec _ _
    · rw [zero_mul]
  unfold boundary E
  simp only [sq, add_mul]
  exact (((move_spec v (r*r)).add (h _ _)).add (h _ _)).add (h _ _)

theorem roll_spec (r m : ℕ) (hr : r+10*m < 3230) :
    (roll r m).2 + A r * (roll r m).1 ≡
      ∑ k ∈ range m, A (r+10*k) * Z (r+10*k) [MOD modN] := by
  induction m generalizing r with
  | zero => simp [roll, pass, Nat.ModEq]
  | succ m ih =>
    let t := roll (r+10) m
    have step : roll r (m+1) =
        (clip (zs r 92 + (t.1 <<< (width*(2*r+10)))),
         clip (t.2 + boundary t.1 (r+10))) := by rfl
    have h₁ : (roll r (m+1)).1 ≡ Z r + B^(2*r+10)*t.1 [MOD modN] := by
      rw [step]
      apply (clip_spec _).trans
      apply (zs_spec r (by omega)).add
      rw [Nat.shiftLeft_eq, pow_mul, mul_comm]
      rfl
    have h₂ : (roll r (m+1)).2 ≡ t.2 + E (r+10)*t.1 [MOD modN] := by
      rw [step]
      exact (clip_spec _).trans ((Nat.ModEq.refl _).add (boundary_spec _ _))
    apply (h₂.add (h₁.mul_left (A r))).trans
    rw [show t.2 + E (r+10)*t.1 + A r*(Z r + B^(2*r+10)*t.1) =
         t.2 + A (r+10)*t.1 + A r*Z r by rw [advance]; ring,
        sum_range_succ', Nat.mul_zero, Nat.add_zero]
    apply Nat.ModEq.add_right
    apply (ih (r+10) (by omega)).trans
    have e (k : ℕ) : r+10*(k+1) = r+10+10*k := by omega
    simp only [e]
    exact Nat.ModEq.refl _

theorem lane_spec (b : ℕ) (hb : b < 10) :
    lane b ≡ ∑ k ∈ range 322, A (b+10*k) * Z (b+10*k) [MOD modN] := by
  apply (clip_spec _).trans
  have e := roll_spec b 322 (by omega)
  rw [init b hb] at e
  exact ((Nat.ModEq.refl _).add (boundary_spec _ _)).trans e

theorem all_sum (m : ℕ) : allLanes m = ∑ b ∈ range m, lane b := by
  induction m with
  | zero => simp [allLanes]
  | succ b ih => rw [allLanes, sum_range_succ, ih]

theorem all_spec : allLanes 10 ≡ ∑ r ∈ range 3220, A r * Z r [MOD modN] := by
  rw [all_sum]
  have e : (∑ r ∈ range 3220, A r * Z r) =
      ∑ b ∈ range 10, ∑ k ∈ range 322, A (b+10*k) * Z (b+10*k) := by
    let g := fun p : ℕ × ℕ => A (p.1+10*p.2) * Z (p.1+10*p.2)
    rw [← show (∑ p ∈ range 10 ×ˢ range 322, g p) = _ from sum_product _ _ g]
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
  exact lane_spec b (mem_range.mp hb)

theorem ws_spec (n : ℕ) : ws n ≡ ∑ w ∈ range n, B^(w^2) [MOD modN] := by
  induction n with
  | zero => rw [ws, range_zero, sum_empty]
  | succ w ih =>
    rw [ws, sum_range_succ, sq]
    exact ih.add (unitAt_spec _)

end PrimeCounts5200

namespace PrimeCounts5200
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

end PrimeCounts5200

namespace PrimeCounts5200
open Finset

variable (R : ℕ)

def part (u : (ℕ × ℕ × ℕ)) := u.1^2 + u.2.1^2 + u.2.2^2

def index (u : (ℕ × ℕ × ℕ)) := u.1 + 3*u.2.1

def triples : Finset (ℕ × ℕ × ℕ) :=
  (range R ×ˢ range R ×ˢ range 1016).filter fun u =>
    index u < R ∧ IsSquare (index u + 5*u.2.2)

def box := (triples R) ×ˢ range 1016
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
theorem meaning {x : ℕ} (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) : x * ws 1016 ≡ ∑ u ∈ (box R), B^(energy u) [MOD modN] := by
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
      (∑ r ∈ range R, A r * Z r) * (∑ w ∈ range 1016, B^(w^2)) := by
    rw [e, sum_mul_sum]
    unfold box
    rw [sum_product]
    simp only [energy, pow_add]
  rw [op]
  exact spec.mul (ws_spec 1016)

-- This is exactly the triple set in step H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a276533.R1.H1.lean#L484-L486 (via LTS Wiki)
def targets (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (p.sqrt+1) ×ˢ range (p.sqrt+1) ×ˢ range (p.sqrt+1)).filter fun t =>
    part t ≤ p ∧ IsSquare (p-part t) ∧ IsSquare (index t + 5*t.2.2)

theorem bounds (p : ℕ) (hp : p ≤ cap) : p.sqrt < 1016 := by
  exact Nat.sqrt_lt.mpr (lt_of_le_of_lt hp (by decide))

theorem coord {a d : ℕ} (h : a^2 ≤ d) : a ≤ d.sqrt :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

set_option maxRecDepth 2200 in
theorem count (hR : 3220 ≤ R) (p : ℕ) (hp : p ≤ cap) :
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
    have hi : x + 3*y < 3220 := by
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

theorem small (hR : 3220 ≤ R) (p : ℕ) (hp : p ≤ cap) : multiplicity (box R) energy p < B := by
  rw [count R hR p hp, targets]
  apply lt_of_le_of_lt (card_filter_le _ _)
  rw [card_product, card_product, card_range]
  have m := bounds p hp
  have h : p.sqrt+1 ≤ 1016 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul h (Nat.mul_le_mul h h)) (by decide)

theorem recover_aux (hR : 3220 ≤ R) {x : ℕ}
    (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) {p : ℕ} (hp : p ≤ cap) :
    slot (product x (ws 1016)) p = (targets p).card :=
  (read_slot (box R) energy (meaning R spec) hp (small R hR)).trans (count R hR p hp)

theorem recover_count {p : ℕ} (hp : p ≤ cap) :
    slot expansion p = (targets p).card :=
  recover_aux 3220 le_rfl all_spec hp

end PrimeCounts5200

namespace PrimeCounts5200

def unroll (b : ℕ) (q : ℕ × ℕ) := clip (q.2 + boundary q.1 b)

theorem connect (b : ℕ) {u : ℕ} (h : allLanes b = u)
    (a : {q // roll b 322 = q}) : allLanes (b+1) = u + unroll b a.val :=
  congrArg₂ Nat.add h (congrArg (unroll b) a.property)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_23 : {x // roll 2990 23 = x} :=
  ⟨eval% roll 2990 23, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_46 : {x // roll 2760 46 = x} :=
  attach 2760 23 23 state0_23 ⟨eval% pass 2760 23 state0_23.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_69 : {x // roll 2530 69 = x} :=
  attach 2530 23 46 state0_46 ⟨eval% pass 2530 23 state0_46.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_92 : {x // roll 2300 92 = x} :=
  attach 2300 23 69 state0_69 ⟨eval% pass 2300 23 state0_69.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_115 : {x // roll 2070 115 = x} :=
  attach 2070 23 92 state0_92 ⟨eval% pass 2070 23 state0_92.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_138 : {x // roll 1840 138 = x} :=
  attach 1840 23 115 state0_115 ⟨eval% pass 1840 23 state0_115.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_161 : {x // roll 1610 161 = x} :=
  attach 1610 23 138 state0_138 ⟨eval% pass 1610 23 state0_138.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_184 : {x // roll 1380 184 = x} :=
  attach 1380 23 161 state0_161 ⟨eval% pass 1380 23 state0_161.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_207 : {x // roll 1150 207 = x} :=
  attach 1150 23 184 state0_184 ⟨eval% pass 1150 23 state0_184.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_230 : {x // roll 920 230 = x} :=
  attach 920 23 207 state0_207 ⟨eval% pass 920 23 state0_207.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_253 : {x // roll 690 253 = x} :=
  attach 690 23 230 state0_230 ⟨eval% pass 690 23 state0_230.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_276 : {x // roll 460 276 = x} :=
  attach 460 23 253 state0_253 ⟨eval% pass 460 23 state0_253.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_299 : {x // roll 230 299 = x} :=
  attach 230 23 276 state0_276 ⟨eval% pass 230 23 state0_276.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state0_322 : {x // roll 0 322 = x} :=
  attach 0 23 299 state0_299 ⟨eval% pass 0 23 state0_299.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_23 : {x // roll 2991 23 = x} :=
  ⟨eval% roll 2991 23, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_46 : {x // roll 2761 46 = x} :=
  attach 2761 23 23 state1_23 ⟨eval% pass 2761 23 state1_23.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_69 : {x // roll 2531 69 = x} :=
  attach 2531 23 46 state1_46 ⟨eval% pass 2531 23 state1_46.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_92 : {x // roll 2301 92 = x} :=
  attach 2301 23 69 state1_69 ⟨eval% pass 2301 23 state1_69.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_115 : {x // roll 2071 115 = x} :=
  attach 2071 23 92 state1_92 ⟨eval% pass 2071 23 state1_92.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_138 : {x // roll 1841 138 = x} :=
  attach 1841 23 115 state1_115 ⟨eval% pass 1841 23 state1_115.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_161 : {x // roll 1611 161 = x} :=
  attach 1611 23 138 state1_138 ⟨eval% pass 1611 23 state1_138.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_184 : {x // roll 1381 184 = x} :=
  attach 1381 23 161 state1_161 ⟨eval% pass 1381 23 state1_161.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_207 : {x // roll 1151 207 = x} :=
  attach 1151 23 184 state1_184 ⟨eval% pass 1151 23 state1_184.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_230 : {x // roll 921 230 = x} :=
  attach 921 23 207 state1_207 ⟨eval% pass 921 23 state1_207.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_253 : {x // roll 691 253 = x} :=
  attach 691 23 230 state1_230 ⟨eval% pass 691 23 state1_230.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_276 : {x // roll 461 276 = x} :=
  attach 461 23 253 state1_253 ⟨eval% pass 461 23 state1_253.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_299 : {x // roll 231 299 = x} :=
  attach 231 23 276 state1_276 ⟨eval% pass 231 23 state1_276.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state1_322 : {x // roll 1 322 = x} :=
  attach 1 23 299 state1_299 ⟨eval% pass 1 23 state1_299.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state2_322 : {x // roll 2 322 = x} :=
  ⟨eval% roll 2 322, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state3_322 : {x // roll 3 322 = x} :=
  ⟨eval% roll 3 322, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_23 : {x // roll 2994 23 = x} :=
  ⟨eval% roll 2994 23, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_46 : {x // roll 2764 46 = x} :=
  attach 2764 23 23 state4_23 ⟨eval% pass 2764 23 state4_23.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_69 : {x // roll 2534 69 = x} :=
  attach 2534 23 46 state4_46 ⟨eval% pass 2534 23 state4_46.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_92 : {x // roll 2304 92 = x} :=
  attach 2304 23 69 state4_69 ⟨eval% pass 2304 23 state4_69.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_115 : {x // roll 2074 115 = x} :=
  attach 2074 23 92 state4_92 ⟨eval% pass 2074 23 state4_92.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_138 : {x // roll 1844 138 = x} :=
  attach 1844 23 115 state4_115 ⟨eval% pass 1844 23 state4_115.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_161 : {x // roll 1614 161 = x} :=
  attach 1614 23 138 state4_138 ⟨eval% pass 1614 23 state4_138.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_184 : {x // roll 1384 184 = x} :=
  attach 1384 23 161 state4_161 ⟨eval% pass 1384 23 state4_161.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_207 : {x // roll 1154 207 = x} :=
  attach 1154 23 184 state4_184 ⟨eval% pass 1154 23 state4_184.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_230 : {x // roll 924 230 = x} :=
  attach 924 23 207 state4_207 ⟨eval% pass 924 23 state4_207.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_253 : {x // roll 694 253 = x} :=
  attach 694 23 230 state4_230 ⟨eval% pass 694 23 state4_230.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_276 : {x // roll 464 276 = x} :=
  attach 464 23 253 state4_253 ⟨eval% pass 464 23 state4_253.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_299 : {x // roll 234 299 = x} :=
  attach 234 23 276 state4_276 ⟨eval% pass 234 23 state4_276.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state4_322 : {x // roll 4 322 = x} :=
  attach 4 23 299 state4_299 ⟨eval% pass 4 23 state4_299.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_23 : {x // roll 2995 23 = x} :=
  ⟨eval% roll 2995 23, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_46 : {x // roll 2765 46 = x} :=
  attach 2765 23 23 state5_23 ⟨eval% pass 2765 23 state5_23.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_69 : {x // roll 2535 69 = x} :=
  attach 2535 23 46 state5_46 ⟨eval% pass 2535 23 state5_46.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_92 : {x // roll 2305 92 = x} :=
  attach 2305 23 69 state5_69 ⟨eval% pass 2305 23 state5_69.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_115 : {x // roll 2075 115 = x} :=
  attach 2075 23 92 state5_92 ⟨eval% pass 2075 23 state5_92.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_138 : {x // roll 1845 138 = x} :=
  attach 1845 23 115 state5_115 ⟨eval% pass 1845 23 state5_115.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_161 : {x // roll 1615 161 = x} :=
  attach 1615 23 138 state5_138 ⟨eval% pass 1615 23 state5_138.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_184 : {x // roll 1385 184 = x} :=
  attach 1385 23 161 state5_161 ⟨eval% pass 1385 23 state5_161.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_207 : {x // roll 1155 207 = x} :=
  attach 1155 23 184 state5_184 ⟨eval% pass 1155 23 state5_184.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_230 : {x // roll 925 230 = x} :=
  attach 925 23 207 state5_207 ⟨eval% pass 925 23 state5_207.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_253 : {x // roll 695 253 = x} :=
  attach 695 23 230 state5_230 ⟨eval% pass 695 23 state5_230.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_276 : {x // roll 465 276 = x} :=
  attach 465 23 253 state5_253 ⟨eval% pass 465 23 state5_253.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_299 : {x // roll 235 299 = x} :=
  attach 235 23 276 state5_276 ⟨eval% pass 235 23 state5_276.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state5_322 : {x // roll 5 322 = x} :=
  attach 5 23 299 state5_299 ⟨eval% pass 5 23 state5_299.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_23 : {x // roll 2996 23 = x} :=
  ⟨eval% roll 2996 23, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_46 : {x // roll 2766 46 = x} :=
  attach 2766 23 23 state6_23 ⟨eval% pass 2766 23 state6_23.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_69 : {x // roll 2536 69 = x} :=
  attach 2536 23 46 state6_46 ⟨eval% pass 2536 23 state6_46.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_92 : {x // roll 2306 92 = x} :=
  attach 2306 23 69 state6_69 ⟨eval% pass 2306 23 state6_69.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_115 : {x // roll 2076 115 = x} :=
  attach 2076 23 92 state6_92 ⟨eval% pass 2076 23 state6_92.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_138 : {x // roll 1846 138 = x} :=
  attach 1846 23 115 state6_115 ⟨eval% pass 1846 23 state6_115.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_161 : {x // roll 1616 161 = x} :=
  attach 1616 23 138 state6_138 ⟨eval% pass 1616 23 state6_138.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_184 : {x // roll 1386 184 = x} :=
  attach 1386 23 161 state6_161 ⟨eval% pass 1386 23 state6_161.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_207 : {x // roll 1156 207 = x} :=
  attach 1156 23 184 state6_184 ⟨eval% pass 1156 23 state6_184.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_230 : {x // roll 926 230 = x} :=
  attach 926 23 207 state6_207 ⟨eval% pass 926 23 state6_207.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_253 : {x // roll 696 253 = x} :=
  attach 696 23 230 state6_230 ⟨eval% pass 696 23 state6_230.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_276 : {x // roll 466 276 = x} :=
  attach 466 23 253 state6_253 ⟨eval% pass 466 23 state6_253.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_299 : {x // roll 236 299 = x} :=
  attach 236 23 276 state6_276 ⟨eval% pass 236 23 state6_276.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state6_322 : {x // roll 6 322 = x} :=
  attach 6 23 299 state6_299 ⟨eval% pass 6 23 state6_299.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state7_322 : {x // roll 7 322 = x} :=
  ⟨eval% roll 7 322, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state8_322 : {x // roll 8 322 = x} :=
  ⟨eval% roll 8 322, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_23 : {x // roll 2999 23 = x} :=
  ⟨eval% roll 2999 23, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_46 : {x // roll 2769 46 = x} :=
  attach 2769 23 23 state9_23 ⟨eval% pass 2769 23 state9_23.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_69 : {x // roll 2539 69 = x} :=
  attach 2539 23 46 state9_46 ⟨eval% pass 2539 23 state9_46.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_92 : {x // roll 2309 92 = x} :=
  attach 2309 23 69 state9_69 ⟨eval% pass 2309 23 state9_69.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_115 : {x // roll 2079 115 = x} :=
  attach 2079 23 92 state9_92 ⟨eval% pass 2079 23 state9_92.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_138 : {x // roll 1849 138 = x} :=
  attach 1849 23 115 state9_115 ⟨eval% pass 1849 23 state9_115.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_161 : {x // roll 1619 161 = x} :=
  attach 1619 23 138 state9_138 ⟨eval% pass 1619 23 state9_138.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_184 : {x // roll 1389 184 = x} :=
  attach 1389 23 161 state9_161 ⟨eval% pass 1389 23 state9_161.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_207 : {x // roll 1159 207 = x} :=
  attach 1159 23 184 state9_184 ⟨eval% pass 1159 23 state9_184.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_230 : {x // roll 929 230 = x} :=
  attach 929 23 207 state9_207 ⟨eval% pass 929 23 state9_207.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_253 : {x // roll 699 253 = x} :=
  attach 699 23 230 state9_230 ⟨eval% pass 699 23 state9_230.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_276 : {x // roll 469 276 = x} :=
  attach 469 23 253 state9_253 ⟨eval% pass 469 23 state9_253.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_299 : {x // roll 239 299 = x} :=
  attach 239 23 276 state9_276 ⟨eval% pass 239 23 state9_276.val, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def state9_322 : {x // roll 9 322 = x} :=
  attach 9 23 299 state9_299 ⟨eval% pass 9 23 state9_299.val, by decide +kernel⟩



def collect : ℕ := product (0 + unroll 0 state0_322.val + unroll 1 state1_322.val + unroll 2 state2_322.val + unroll 3 state3_322.val + unroll 4 state4_322.val + unroll 5 state5_322.val + unroll 6 state6_322.val + unroll 7 state7_322.val + unroll 8 state8_322.val + unroll 9 state9_322.val) (ws 1016)

def hint : ℕ := eval% collect

set_option maxHeartbeats 10000000 in
def collected : PLift (collect = hint) := ⟨by decide +kernel⟩

theorem lanes_ten : allLanes 10 = 0 + unroll 0 state0_322.val + unroll 1 state1_322.val + unroll 2 state2_322.val + unroll 3 state3_322.val + unroll 4 state4_322.val + unroll 5 state5_322.val + unroll 6 state6_322.val + unroll 7 state7_322.val + unroll 8 state8_322.val + unroll 9 state9_322.val :=
  connect 9 (connect 8 (connect 7 (connect 6 (connect 5 (connect 4 (connect 3 (connect 2 (connect 1 (connect 0 (rfl) state0_322) state1_322) state2_322) state3_322) state4_322) state5_322) state6_322) state7_322) state8_322) state9_322

theorem expansion_eq : expansion = hint :=
  (congrArg (fun x => product x (ws 1016)) lanes_ten).trans collected.down

/- A single common multiple catches all potential small prime divisors.
   For the first few primes in the list we simply use decidable primality. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a232269.R1.H1.R1.H2.R1.H1.lean
-- Credit: @qwe75983 for the factorial test and balanced product.

def block : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => block k m * block k (m + 2^k)

theorem block_eq (k m : ℕ) : block k m = m.ascFactorial (2^k) := by
  induction k generalizing m with
  | zero => simp [block, Nat.ascFactorial]
  | succ k ih =>
    rw [block, ih, ih, Nat.ascFactorial_mul_ascFactorial, pow_succ, Nat.mul_two]

def test (p : ℕ) : Bool :=
  if p ≤ 1024 then decide p.Prime else Nat.beq (p.gcd (block 10 1)) 1

theorem test_sound (p : ℕ) (hp : p ≤ cap) (h : test p = true) : p.Prime := by
  unfold test at h
  split at h
  · exact of_decide_eq_true h
  · have eq := Nat.eq_of_beq_eq_true h
    rw [block_eq, Nat.one_ascFactorial] at eq
    by_contra hc
    have hf := Nat.minFac_prime (show p ≠ 1 by omega)
    have hl := Nat.minFac_le_div (show 0 < p by omega) hc
    have hb : p.minFac ≤ 2^10 := by
      by_contra! ht
      have hh := Nat.mul_le_mul ht.le (ht.le.trans hl)
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd p)] at hh
      unfold cap at hp
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hf.pos hb)
    rw [eq] at hd
    exact hf.not_dvd_one hd

-- Each group lists its proposed primes as consecutive twenty-bit fields.
def examine (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, t =>
    let p := t % 1048576
    Nat.ble p cap && test p && Nat.beq (slot hint p) (s+m) && examine s m (t/1048576)

def found (n : ℕ) := ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n

theorem examine_spec {s m t : ℕ} (ht : examine s m t = true) :
    ∀ n : ℕ, s ≤ n → n < s+m → found n := by
  induction m generalizing t with
  | zero => intro n hn hi; omega
  | succ m ih =>
    rw [examine] at ht
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ht
    obtain ⟨⟨⟨hu,ht⟩, eq⟩, rest⟩ := ht
    intro n hn hi
    by_cases en : n = s+m
    · exact ⟨_, test_sound _ hu ht, hu, eq.trans en.symm⟩
    · exact ih rest n hn (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1 : PLift (examine 1 100 0x500002000130007f0001100043000a3000290005900065000830013900101000d3000e3001cd000f1001910026500151001b10016100241001d30035f0037700269003130025900239002f90028100337002a100359004c1003710044300509003d1005930044900709003a100481003b90052900419006d300581008210088300611004a9006f1007c300b11006a100923006b90096b00859008e100c77007610085100c83008690094900a3900bb9008f900d130097100ac100dc700c7300a21009d900be900c3100e71010e700af100da300f6700be100c89012970177700ef90109100f2900d7900fe900eb9012b3012b90118101069 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table101 : PLift (examine 101 100 0xeb1010f301231011390134300fd1012c1010510147100c41010f10151101567017f3014b1010c1016d30184901669017e901db30122901619013d901ca30160901a210154102a5f018b901633016d901cf901b590226302353017b901db70174101c73021130194901bd10198101ab9019a9017c901d4101f6701a1101c9901e7101f9901e890202901c8102089021c101d09024d90215901f490220902069032630251901de102593027e30202702513021f10222101d9902ec3031f702d43023090253102821021e9025d901fe10284902dd3020b10235102f8302e0702659024a1029a1025010271902da1029e902e9702231023f9026c9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table201 : PLift (examine 201 100 0x2c5702a730313902ba302c8102fd10285102fb302c390340103079036e3031430358102d710311902f8102e79030010392902eb10403103173030d102bf903161032f902ce102c5902e19038710320903029067ab0341903121036d1037a902e0103bd103d91045f70422303c890374903b2103be1035a10384103cf103b39035990355104159040f703c1103dc104e1703d790457703ea103e23054b303ff103f5903e0903d1903c71040b103a7904de1042f1040a905071045610426103f910538303e810467904459047b103f790536304ed7046d30406104121043a904409049e1046f9046a9043f104ec1050b704d2905441054a905281 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table301 : PLift (examine 301 100 0x454104d4104b310502904e7904f9104cf1047e104a81048790481904f49048a1051a1052190514904bf1048010563306317050a1049d305da30563905da906871051c105bf105d1705381051b905a11051890539906943057d10517105aa105e490534106023063b305aa906fe30634105dc105a29065e305e2106553058f10663105bc905fa10686905f0905c51061e10607905e39064430668906521076f1063c1071830736107d5306fa3068b105789058a90617906e8105c09060d905ed9062e9062510683905cd106ee90748906d39069c105d410a6bb07b19075a106f61079a3079c907a93079d907f310653908483071d106ca907091 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table401 : PLift (examine 401 100 0x6f11079b1067790690106be106d61075b906ca10716906ef9096d306811073210743906949077e906fe906b1108ba9082f9072110796907c490772107d09092030a3af07ba907c1907bb309787074b107669091d907e7108f7107e79087a108369078a10823107c31079910885107ba1078590941308ba308fc908ad106c290778108c53091c908ff90992908a410835109ac708159084a9084f1086090924108bd9091f909991090e908ac108c8109931092a108b210895107d390a4d1097d9098b1095e90898108d9108939096a909eb30915109a6109fb30958908e69089d10a0f3092b908eb10a11108861087710889109b590a23108759 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table501 : PLift (examine 501 100 0x95f90ab110b2a90a2290aa59091f109cc109d0109d61099f1092210abb90a5110a9d9096d10a5a30a9b10c4730c2890974909a910a0f10a3f1099490aee3097390a6c90a8c10a5d90a5290994108d290b0e909bb10b381090b9098b90b0e10b9a10a2a90a1410a5e90a6510ae710bee70a8290a9310c8e30b6b10c2210a3e10e17709ce90b9510b6590b0b10b0690b7910aed10ada10c0d909bf90a3490b8390cb1709d310b9390e7470ae590ae610c6910c3e30aac90aca90bc990a9c10b26909e810bac10b2010a8a90da290c9890bfa10b0410a9390acd90bfe10c9190ace10c9790be790c0290adf90ac390cb710bf710de830cf890d141 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table601 : PLift (examine 601 100 0xd6430c9110f9770b3e10b2810c6590d7210c8f90c1010d4e10b9d10cfd10c4990c1790dc270e4d30d7090e7e90d2610bce10cf790cb590f2a70bd610ce210cac90de410e0f90cdf10d4b10cbb90e6f30d2890d5590c5a10bb610ee630cf610ca010d4f90c8290dbb90f7870cfa90ded10d8e90d7b10d1b1100070de190d9910dac90ec290e2c1105730e4190fbf30dc490e6390e6810f0e90e9b90c3110d6310d4890d5c10eee10dc390da51106070f8810dc610e0b90f9710ea110e1310ebc10e60913a570e4490f5210e7610d2f10e1d111d110df990db11111470d1690f7510e1890ea190fc4110e470f4a9106510d8a10f7310efe90dca9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table701 : PLift (examine 701 100 0xd9f10eb010f9a910001110e10f7910f9410f8d10f0710e0710e7890f8710e27916c370f6890e6210ed110f5f90ed59101890dff10f2b90e96911221126a70ec690ec2114183100f10efe10eb31117d10fd9911239110b112cd90fc590fc79102711040910b890fbb11246910499104210f781107a113ba310f69116b9114b910ca91034911a79113510eef110f7312a0110439104f911069109c910e71123410f28110f1913b89122110f529105e911ba910b791e8bf115b110e4910a4113d57146b712649107d11179111b211324110ec1131e71188111b311193910ab9115d910979110c91133910e891129911401115f910f791227111a91 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table801 : PLift (examine 801 100 0x1138912f9112521121d9134b712653141d310dd11126912ca1108d9114c11391913139128a1114711075110d8913a991465112af9112b113b49139c91396911261124b111641122f9125d1111e91715311e991466913c21137b91138112c4913ea111fc91301914d5312cf112ed1177d3140591372913b111272112e3913561147a1169f112be912889121e116399163611689712f71142811261913bd112b8112e411449114c391411113f611560113c91142a9130e11590114ad9171131401113f1913df914f2114c11152e115a9114c5915b691395111fd1143211469913d81145d91558914be114369181971489913931146b915e3913e91 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table901 : PLift (examine 901 100 0x15ba115b291566114d31170e914ae915911147411945716009163431500117dc1143e116c991606913dc914a29171b91584115091166e1156f1168d114f3915349153b9155b915a51170e11473115fe914cd11a1d316c61157c11621115bd114c811858116af9160c9165b914bb1158e116a411a8b716ab11a2c916669179e1141d91723914b4917ef9152c917279171411dfc3186591516117b3116ba915bb9182331ea6318ae1163f9181f91810115db1172a9190f315ed117df1174a916b49154f11755118fc117c5916ef1162d11993916b41193e117321173b1167811789117d89173c91bfa11843118f49174d1199911a0b9162d917ab9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1001 : PLift (examine 1001 100 0x18b99192111c8531de871981917b9918049177111a101192591657917d1919111198911aec9197b1185b1183b91ba1317ea9182891a0a118a49191711b0891856919e891aa7317a011949919a891a80919759186791c8d9187491c139161211bf911ad31192011933118a9118b59186d11b3e9196391c8c11ba391d3b91a63917f51189011df7719ab11a3d11ac9919c81195e91e353196e119d21198591a2c118fb91f14119dc9187611b8111d4d11a3711c289190611e74319fb11b5691e69118cb91f3691d7f11ae311cc8118ee91a9f91a2811aa411af6918af919d591a1d11ad891f4711b3311f2d71d8691b6011b0b9198411ca691a0e1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1101 : PLift (examine 1101 100 0x1b4191ad191b1491a7d1194691ce011dda11ff01207e91b0a11ab791d2191d5a91b469208a31bf291f3b11aa711b6a91b9c11bfa91cb491c2a1210b3193791ccd91e1211cf011d0f91c8e9195a11ca711d4e91e2a11c739303af1c9311a561200b11dfe11c4391d7891de511b2111d0811d1c11bd011d9e91a57920cd11b7611f8a91ca511d8431cf991bdc11eb291c5911cb71209b722b111c8711c5291d8a92b82f1f2a11d2c11df991db211f8911c0791e6611b7c11f5891e5211dcb11fc031bb511eb391d6991ffe11ea391e5891fdd11d4791d5911fe49207411e4611d49120489206511f0f120221229331d1591e0a91de2120f091f9d9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1201 : PLift (examine 1201 100 0x1e241215d11ebc91fa112017122d691d4491f5c120a111f7591f841221d122a0920bf121eb920539201a91f1091f0391f5e9206591ec911f769200391f5111e199211191f5011f8b92702321491211c11e4c122f091d8911ec591fc9920c11202812050920d711fd211f9f9203a11fed1208e71f38121cd11f85921a0921fa9210b9274c922643247d322e1920bc122219204d9214a91dcb9200e123a8924b87254931fc49234b922f91207d1229e123fc925723210a121fc122d51214c9223f923d71227c924d6120d1121c0122c21221b121e8923e91224a121a7924cc120759242b921e2924a9923d59227412b56723719247a924d3122cc9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1301 : PLift (examine 1301 100 0x25349229c1224e9209692239122e9120f69235b11fb3123419206e125e01266212209123da122df92186925ce1242e1222e926b9922ae92282922d092521124a492438924a512325124319216b92665928223221c9263b122421273892415125159268492346124ac123fd1252b91f7e92347123f0929bc924db1291a126fb925361241e123bc127c792310128bc1258f1284e1280f9224812470924481235f923321259d92b1892426922b89229812576925949265f9249d1275d12b1e323b49236e124d912561923329247c12458927e092772124641238192563123201225b92686127151226f124b39255a925d8926db925e192b89728ed9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1401 : PLift (examine 1401 100 0x28e61241312872924ec928b0126de92a5e323b612757127aa925501249e9296d1282192b98124b812adb728199287b928a392701926bc1274f925a292518124731284b9272392a281246a123cf922b71254292a08928c612500127c4129e13279d127e69287c9268c125f812713127e5125f9128e7129ef128ac925cf927d6125f5128aa12611129b0928a0926b4924f29263e126ee126af1294a9291f1262c9296b128649297d126d61274f12899127df92a8b1239592dd6727b2929651279f12a9792c1c72e3a326dc12bad128f6128de12d59928a1126ef12bdb126ff925d8129eb128fc129ba92df792d4e128001262a929d41286f1289f9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1501 : PLift (examine 1501 100 0x2b54126a192a49929f99273b92c9212bdc9297292bc792d6f129e792998129309293e9342912ede92a12129dd92d251293212bcf12bd292c68127299295212b9692d9892b439295f12d35927d392a3a92c9812c9592b3192ea712c5d92a4f12c30929101285c12c7c12e271287592e5112daa3295992a5b92c9992cb012a7c12af592d4192b1992a2892eec134bd7299e92a9e92b0012b0c12bfa92dbc92b5912e9492f4712c0892dff12bc2131d81297312a8d12b6612b0492f9e32c35928bb92f0592bcc128ca93016129a71308032c6992a2092ccc92de112e9c12c1892a4192b93130c6130a192ae392b0c92ae212d4612d0112f0112b2d1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1601 : PLift (examine 1601 100 0x2c7b92e4592adf12d0612f831370f32bc092d6892c7a12d8e92e1092e6b12c7192ce0136379324a72d6112eb3131f61343b7314e92d6292fba92cda12945930e512abe9306a92f0e1316a92edb93021130e69307812d701327d3300312c77132c89307c12fde92d8c92ed592fa5935d6131499308713a0c732ec12c11132d01308a136107314a1337a92e3d9304792fdf135b31335e13098934de72f9e9361a3313c9311a131721308b92f8992fb0131a8133e93348712eee932ea93778732071300d12fa3137b073159131b8931dc934b1930b4133229346c932a79360d1359b92f4413760731ff9320e934a8930941369292ec492e7a12ecc9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1701 : PLift (examine 1701 100 0x316f130bb131a9930e41335b9318a92f55130ed12f87931c7930f793040930d692cc5134ff932f21382813561134939310b1325c13227930c1130c2934fa9306e930c3130181342d13286932cb1372b9328a9349e13136935d793388134ed3356d731e5935a292cfb1327013086937cf130049357a132341329e12fd593d45338f83358212c8c933541349613352138d3133131311e931cc1372a9364c3315d931931382c133911358d93616133f41331f1350213a45130a7935a713290936a6130d51343c132e4934b313b09336fe932e3133cf1359293472131ec134c31303413a5493b26134ac9357893b2c932a89363b939dc139d513db97 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1801 : PLift (examine 1801 100 0x33bb134e4936f89318593568934b91382f937e31355993686935cd135479325a936299348d138a8938b19374813719939091341c9342e9356713b6213bf093cf4737de93700937751371213d697325c9373a93a32138a193535135c393541936bc93aea135191363f1348e935ae935141378a9383e1376013721134231391f136e7138cb938de93a8113b08134e013603138809371a13415136a09340e13d999377d1363d13756136851351d9383d13bdd93c3293f7b738ef136d7936ed13e3993976938f713d0193a6213589143133392093c7d93b3113771137559385d938381390f13dfb7389a133c013bc6939ab1381913e5e135621412f7 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table1901 : PLift (examine 1901 100 0x380b135b693dff137e613a3513de71395113c40934471404213d2293cbb136809375d13b7113cd093c9713da29405613d2493a6e13ce99378a13e55137e413dde938d4938231377b93d7f93f2f9377093c4d938e99407e93983938c093c1693b0993a9f13b86137e593faf136cc13aa813d1f938d613a0a93ce213dbf13b9f9396e93a39137d81477473bb3139e51390893bae93c1b13c259415013d579397193a27941a79404693e3213e3093f8293d3313bb99404e9392893b1f13c481442a33a8613c151448613e7d9450434a6f33bf393e449406313a8e9391c13a0793d4713f1213a5a9399713ddb13a31943b313a9693c8b93b6c93cb51 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2001 : PLift (examine 2001 100 0x3cfe93c3b93f9893a9013ceb140c193da2140f913cb21426193c2e13d4c93e0293acf13d6013e9e937c3944ca73aeb93eb213fe813c8e13ece1452033f28944ad13b1d1415d93f48147e033f5d1418f1424213d9f13d4093e5f145f5943651430193b7413df513ce593d4593c0593ead13e6a13e17948ff7421094022939b293d541446b93c8413fb094c54340c7945647447c13f869460513f209436a93d7a13c949464693f1193dc993ea3141eb13fdc9405894432941dc143de943e1944321412a941489482113eb693f4f946a59458a13db29444193ee79405e94a1c147af140d593c419445c944ea94095143a513d7b93f3c142dd940361 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2101 : PLift (examine 2101 100 0x43fe1412313edd941c41435d9476d1400a940999435113f3a1450d145e294633141a8945c194416143f51413b93f7b14a311430b1451f1458b93f2714e8534510146d414e937491414448942c193d13940fa941b9941d91448c14fda744aa13fbe141f8941cc9497b149db147e634a3d140f6146a114808946eb94ebd7453d1462a14fd9341ac152fe7440513faf9467b94268943211432b940e714a5093d92141a61421f942ce94384944f094cd994a5214169943a6949ff9460014970941e4944a9143ab947a41522234342141cf941aa9404c9425e9427f14736943c614463948551415c1431c946f214a5a943301411b946ad14aee148781 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2201 : PLift (examine 2201 100 0x4b8e94a1a94165142e0944d8948eb946e59415c9450594e4c945479436914e6b34add344d0145f31483594a11144de94cf7943f3947da945fd14456943f3145791489a149a6948da940f6942ca14323145d614a9b94684145d79412f14dcd74e811465d14846943649446214d281497814bb714558957e5744ca1460994bee146c3148ff147b014516146ec1477914c61946241480a1468a152a41526314d011458d1459c148719450494615148fb945db14afb94a0714bab14fee9464b14e7094cf914e1c14ac2146b294a9714a74147909485f94bb9948a814e73149f8156f93481214ef294c361476f94cb914a88147129533a14e8214c799 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2301 : PLift (examine 2301 100 0x4df514acc9469094fce1469d94fe294d6a14fad14a6594cd1147c714dec14b5294774148a094c3394eec9493514c3994af5953e614abc94b829506294a6d14bad94c1394e839474d94f9e147ef94b7f948b99488d145b39582974f201519d14dc6947f69484c947f1148aa9513194ae014ea914b5e9492314c561536894ed214c4514ca214cb114c841499614ba094f2794b349511814f039533994e9d155e234eea15128151e3950f1150a594e69150ac14a1894b3a94c8d1531b94da114c0b14d5814ebe94dee1585234d7a94b7914dfc956c214a3a14fe794d2a954f194c0f148b514f391510e95ac834a5315776350be14a4414e3a1540b9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2401 : PLift (examine 2401 100 0x4ff0949f794c1814b4194ff81522d14cc49505f94fbd14ca71532a350bc1513614f0d94e3c14fae14d0894c7d1523d94ca894e541525a14a8d94e2d14e8b9506694b3014f2e94c3d94c66151d0952399528714db8154ec952b494b9e94eb714f271559c1509e94dd595af834f8d953c995079150f394e23951791565f15351949ed14e409542b15dbf34c4214dc09505f1546594f83153aa95ac074b6c1546494bb2158c394cb7950449532a9511f1504c156af1501f1506b153431568615196150531587d14ed9956c7155fc14dda15bfb75101951071507114e49158f3152b41526e14e9d94ca29520a94ef31599694f68156f21583d954901 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2501 : PLift (examine 2501 100 0x511a953f09528e9550c154da959e9152541534414c7b959101533715309951bc950e69502395a39157d51540715c3c958529509215b7995334159c394fb614f9a9553995956957709551895505156cb958ea152d5957829563715b549591495057952e91599995bf0153d895a58957ee9531715e319551295d3415593958d7153ed950b9166ee7543195176956689530e95824957f6158b895fc6958211553095f34155621524b95e1895c131500295c55151c31514f955261557895476153e09579615cef151ab1546d955f496347954d7953549593e1581715872954839592f15a0f15100153b91578c95afd15c7b95c4b9574c1533c954ba1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2601 : PLift (examine 2601 100 0x5aa99590d15cf29566f9592915830155c1958fe15899151cb95ae995837969cb95b1395ecb1588495c519566295e171553c154b5156d7157f0154ee1544f1563b1591c15eb835bcc95845956f115c58158931550315b6a95ee3157c115a4b155a595b1c95831959ef1583695d9b9589c9593a1669d35ae115c4e9607815d3295c831568f963cd35c2c15d03158c095b4b156c5954e9956bf95cc09592216010157bd157ae1664f3594f15a7b15aa79572695aef95aba156cc95836156e61572d15c3115e0e1587995405955f396323356f29569b1605e95798961a895cdd95779954c29575115c0395ddf16228159ff95f9815bed15b2915ca79 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2701 : PLift (examine 2701 100 0x6408160fe959b615ef21574615fe915d9315ca31686e75a0595acb95bf51615f161aa15cb49618315c411571815f3e15efe1573a15df315c7a95fd795bb295f1c16701959aa9560e15c7595bb1167c616baf766e21614115ee4157ce95e7695b339598015eea95761964a815ff095e0695f2515e3f95cb816368968bb16ed495c6516f2035b1515bde9620b95e5d966961660a96a7b35d73963ef95f72962a01614e95d2596cc61599b964169635b95bab96aa415dc115e631625495dde1595b15cb015c1f15be61610195d0a9607515bcc168b4958be960ab163d795e5b9687d75f731603d962c115f8e15f029585e967dc95d73163a495fc81 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2801 : PLift (examine 2801 100 0x5d659616f95e0816b5c968f4159f895e97960a9164a715f5215ed895fee15f0b1645e968bf3620815c92963b2961c4962119695595fc11645a96454968869640b164b415db215e279605695c621647b170c99646c969ee15f3d1623895acd9612195fad16b8b1570d15e561658f968239612496622169b416496164bc161261663e96d5315d049603a95c8d965d4963919650296754163011663495ec496091160839619b16222163e215b091641216342164e31647515df4963d0960fa15ee5966179640995c5b163cf15eb8964f6161421611416ea29671f96cee36bd6167d4169cd167169613c162de95e30161b5966c4166c916a2a164b91 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table2901 : PLift (examine 2901 100 0x636d964dc961451654316182961f09660016e7e373f675ffb1685f967f49647b968309727016736162ac16982165501658c1612d16ffa7765b364391638f96fea16de5965fb9634316cb8968d3161a4178da97b61766bc964ee967da1636716781965ab96bba9693a975671680b1652f96ceb16308961bb967ff9637e163ab1685a96782968f8166d016419969f59759a168881718c1695516b6a1637c16246168fe9714316adb170b796d1f96973975ae161d7162909678c169139661196ca69677216457967b496b4916f6016b7d9668e9667d967ef170e2964d69646616a7816d3196c191696f1618797ffc7734b967a21664216b2996e689 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3001 : PLift (examine 3001 100 0x68c696caa972c896bb696dfa968b0963ec983cd7666796dc4961bc169c316c8e163e416e2816d8b9647396907164531682f1693497b2e3652796c979665b16f539784b16d3796f6a16e6c9700616c3896e0396ec096b00972be96e2f16b3f96bef1617b163f196ae7976c5172b09748817b32964f516db89664916e4196ce396c3e96c05968951674d175529629b168e69832996a3216dc9972a9972fd16be39684f1680f96a7f96c19966af16a6696a07969cf167e8966e396a931683596ab29685c169fa1730a971299689b96ca01702596c3196f511690d1754c1722b16a2497009169e096d2d96cfd16eea972b5169e4175749770b375259 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3101 : PLift (examine 3101 100 0x710696a4c96ccc1758d16f2217216175fd17481969b996fa196f0c1794b171e096b06970b01715496a2b971b91704416e7a975cd17b3f16d2a16c25176f916f631798d1775816a5896be517ebb972c41700f177159701f970759704a16adf97751970a816fad970ff98365971a796ebc1727996d499716e9730b16d6c1870c16967173549748e16f3316f0e9717a16e79174a4971c9973bc17c4297c729776216e5a970c61704896b1c171e8176a596c2b1726a1777c16a571881d16b08179ca970b29700e1794d171bb16fd196cd49792b97ca6974ed96c66173ce17390969809716896dba179b416b23170e4174791720418b1f37a5e173d81 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3201 : PLift (examine 3201 100 0x7b9597c3917b28975a39701c97402174609718016e059748917034973691706097510980c81797417710189cb77a8097bd997ad6172cb9728b1778516fd49771d1736796f529762597e3d171479737697c211759b974b19760517e7a974fb170771734e1805c977b4971d61782516dd8171ba9804776f989805196f3717a1b971fe17aaa974a197813977e49788f3770e17a22171cc9719396ca197641172451825a17ec317627181b8977fe9755c97a2916f6b980ba976e897300176c217738176a997626176ca96e39971f71788f96f2b970e917a6a184c737deb174999730f175d8173dc984121716b17848171b6177e79722297777976469 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3301 : PLift (examine 3301 100 0x755e1761b1770417dd31731b9725817380174651797997b079758e975c61744d180ae979cf9752d183021708296efd1773d17ce918575384c31777197d23972499779e97d6e17531174b317c4d176d397bc717e25178b2176d717a4298252980d118c6b17af297f3d97875173a2178d0176da17bb697c6f9863517d261828498dd3188bd37d2f9784617968177e217fa817df997a2a978971776297e209752897b0c17e3d97ed6182859833997df1179c91767597d9097a1d17c9097a2097ccb174cd17d089820797994985f9980c518d3077a5817bf19766d97f1c98548978779776c97c9f172dd97c261895f1804d97f2d1807718298179e79 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3401 : PLift (examine 3401 100 0x883217ee897cba9781617f3f176e41813f1833397cde17eed181cd975989826797db197fba9787397a4917add17ed0984cb978f117f8a9797297ba197e061800417e4797fce17a7717f8d182ff175e517f0d97ccc97a561779217f5198a0197fba1927537bdc17bbb97cc1983c41894b980f0981c417d8997cd39839d17ee3980e817dca1780d980591860e9a13037fd21809098768982df982819836b986e197d0f97f0f179819791c98eb19782f986591884a1837c18507988849850a98eab98bcd9861a17ea998230983609829698a59982f81863097a159861297cdb181379854517e5b183f1189261877617c9218095980e198647986831 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3501 : PLift (examine 3501 100 0x804297f4b1863b9817498e9217fe19817997f6c9809b9864597c7897f75987a497e511938598c179852318d389842b1807d181b9985c3184649862498ab89897d1806e181a198d7c1847198698182a81839f9878597c2a18c35189b497fec177bf181f597e0497b2c9800d1855318775183e398df6179ea17ea91803c9804797de61863698886180389811c188e7981c7181679883c1874698a9798b379849898f41189fb987e418e9d97dd2982d8185e8989b79885a183a1187841906118514189e1985919858a190cb98ba89836897f8617d3998a3298b9098ed2180e318a8518cad98d4a980c1185af988f017f919951b38a7d98c35980a41 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3601 : PLift (examine 3601 100 0x81ae186a91884d17e52987d9985ea9865218b4e987f297b4f182ed193f4184b418d9c18bc518ecc18e3218af31871d98f0b98ce0987e398b5498f2799103194ab997c81903317da5985e418c171914b981e218d3b98782187a018a0f18fdd98a3497f7099345180d898c789881b188c7989c8185b198a2a1920218d8818e6519013185d699742987fd985b118dd198aa998720989b318b2b97ff318d89994d518e669893f99302992ec987ed185fe188481950f98b67986b218584186c9992fb1926698d2a18af79882e987d1988d09921b9935418b7e98a3d9872398b1d186659924e9928998d1519a60189aa987499914898a0c18e0f182289 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3701 : PLift (examine 3701 100 0x905817fa6993a399227988f218afe993919920b194a598d7c9998b98bb49906f19072193f618842193f598e3f994721925d9936298f4298ccd19141187ff18cb39a6bd7881419b2e19319193cb992a79938c98f92988ae98e8118e8598eff9864a19526198bf98e979949098ddb188541837a18d5c996c01838d98f5c1956999ada18ab7197309912199268197ae98c0398abd18db0990901931e1905b988f4991da191111919319b891908f9923e1940698f83994f21900d98ec9193dc9987898c55195a198f50993a819975188fc99291199be98ce818e241965518f951a1183975118a9d18d769960a18fed98c6219dfa99a0398cd719e111 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3801 : PLift (examine 3801 100 0x877019f3319037990d518a5098ed518ef6988e318fac18b9c1936798cff98eba18ec2192f699ba599b521905599a2f1951799eca18f0819cb89967f191369898d99fb51a54f99afd993179a36f9941699d8c18a071889d994fa99402189f398dc41953b9938d19776992b19a0f6391a719b231902c99ae4992029945d199181964c1928b18ec099da11967798e7f99b0b18fde98dbc9a148996b118de398c02992fe1a1131982698cee18c0219581997d71907399986997d5991bf1aa0f998bc99847199ec99ced194d899aed19f421955a998d31972a191a599b7899df01982d9962e192b01985b19567190539a07519104995749974a193bb9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table3901 : PLift (examine 3901 100 0x93f0195fb190311969919a55990e4194c519694195e519c3598c5f99c1c99eec996aa99f1799c371989a1990f194379a988996d519ded99ec59a177195e999c2d19a4099aa699f6a99ddd191169927b9a00819b059945e992a4190c019f8a19dae1a88699a69996ac1935899d589949e198f399e801a2fa1948899646190b09b323792d718f7e9929819ce71a7d71ac969900d1968599db01b6443932b1958c99478197aa193cd998fb992f29935f9a62e995ee19e311abea19afc198c219583195fe9913f19c4f99888196449a89b39d2719b5998e771a566199299a18c196f59a1b519b329980c993db19d871988519d5a1a057197bd1a9ae9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4001 : PLift (examine 4001 100 0xa0ee9a07d1a46119d4219f6899b3a1a64219a6c9a75699a1519d5199a7c9973319ecd1a29019b471990499ccc18de51b0e6796101a12699a8199d53198e01a2659998419ad8194f91a7791983219f211a9c49b10419d4699fbb1ae5b9a4279999119b1d9a33c1a49e196f899841190b9997759a22e1a35a199ca19dfc997219a06d99af19934799c7199921197b2995881a44d1a44b99c0a19fab1a3691a84f19f301aa0b1a46b1b4ca19e4f1ac381ab1819fd69a50d993e999d1299f9e9a10e9a7e699abe9a13e19dbb9a83b9a5ab1a03a99d001a4021ba2b39f5d1a34599b399a41c19b8a9a0cd9a2d0997de1b6fe79d969aeb11a1339a45d9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4101 : PLift (examine 4101 100 0xa48e1a38d9a2331a04e19f4499ca61a5fd995221a5f01afda1a95b99d991a88c99f5399e521a89f1b6ab99a8a1a0e19a6ec19fd019e9a19ff11a3a59c62b799641a18a9a95c1a0661aa7d9a41d19c611a5481a66c99e249a44a9a7b319f289aa239a9a59a3111a0301a0f99a7681a25b996cd1a1b61a8ce9a3c81a54c1a46a199b21a77b99df19a29b9a3eb9a3271b48b9a46f9a1e39ae40999091a74719f221a4c71ad771a3441b1541a6369a7b79a2c91c43279f481a37d1a2619a2961a6df9a50319f7e1a2eb99d4c99f7d9a79119f089a6091b3c93a0679a24d9a7bc1a4569b8dd1a80a9a76e1a5b69a3a09a8cd1a4f81a75e1a1099acff1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4201 : PLift (examine 4201 100 0xa5d01a3019a48a9abba1a5371aa581a4f11aac89bce19aad71ad2d9a51f1a3cb1a63b1a74c19efb9a1911a31f9a2281a2c71ab0d9a9e499b791a5af9b6809a3579b3bf9a5239aa4d1acdd1a1e099d331a54d9b1a51b15e1a8a69aae99a06c1aa651b5219a5a99a2149a06e1aa0719fcc1a4351af1219b8c9a5d51bd4e1a5121a75c9ab101a1311acfd9a6771b0dd1b2357a3fc1b18a1a2671aa551b0989a0981a8e11b23c1abe11c70f7a4149a6451ab3d9c0707a37e9acc31a3ac9b62f9bf753acd21a3e89b1011a9bf1ac1a1b49419f6e9b0041b5799b4df1a7479c5d43b4b41ad7a9a6841a9019a98d1a4161b6239a8bb1a34c9aafc9bb621 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4301 : PLift (examine 4301 100 0xa7a91a4df1a9c01ab251a1d31bbc31aaa61ad3a1ae929a0529b38f1a9679a8451a9039a9541aac81c31f3adee1a8109b1d31ae859a1cb9a12f9b6669b17e1b6119b3c69aecc1b16a9a4d29b2871a78f1a8d21aa969ca483c9601a7339aeb39ae289a9561c5917b8711abfc1a22d1ac5d9b5409adab9a9631b9d41a71b9af949b56e1a9409ac8f1ae721a9b29b03b9a1971b7989b1a79b3981b1da9beba1aaae9af381aa129bfb01acd71acf79b1911a21a99e099af831aeac1b2759a49c9b39a1acd09b5501b5d81b28e9ace41a8c89a67f9ad731ae241ab091c0113a7e19a4a59bd7c9ab779bd8d1b6789b2799b7cf1ac4e9bac31b0a61b30e1 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4401 : PLift (examine 4401 100 0xb7481af741a9c91bb091aec61aeea1b6039b06c9b10d9aba69b1079a73a1acab1bc3b1b2259a87a9b30f9b0b91b6939a5f71aba39aa1d9be871aeab1b1df1aa2d9aad01c1c63c13b1aed69b7581b6e51b5519b00a1b7d61b9e49b3c11ae9f1abf19bfd91b6e49abeb1aac39b2681b43a9bb4b1ac709b6ef1b6b99b59c9ae491a6cc1adcf9ba611b1851afd81ac159a5e89b0119ab079b4139ad4b9b9779b12e9be121b0669b2bc1b2ea9b29c9bd841bd311bced9b08d9be7a1ac291be529c0839bb429b1f79b70a1b45a1c3719abad9b1191ab4a9b55a1b1511b5021bef31bb631acf09c1841af679b2d51bae39b7889b85c1df933b0429c1d21 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4501 : PLift (examine 4501 100 0xb9689c0e99c35d1bf201adbc1ae991ab731aa7b9bc009bb8f1b2271e4e63b41c1af5a1cba53b9f71b7bb9c01c9c8741a3e01be6d9adc71b53f9b1901b6d11b4269ada29bf401b5229c17d1c2f69b5709b81c9c0f11b8901b07a1aebe9c0011a6021b58e9ba821b6359b6641abd99b82a1b86f9b8ce1b9711b1f61b9021b3d91b9359bcc21b5339b9759b8649b9959b59a9bf4d1b1719b3c71b1c41b2ea1b4841aed81c11b9bb001bf249bc491c6d39b5651b1dd9d0427b53e1b39c9c5231bc8c9bb1a1b4be1cb5c9b9dd1ba641bbec1bad19c1e31bed99bafc1c9bc9c87d9b8589b5bb9c14f9b1499b55f1b3039c2471b6081b4f71bde21ce179 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4601 : PLift (examine 4601 100 0xc4901b8571c1cb1baa69bfa11b9f59ad251c44b1bd809b6231c36b9b7551b7a31c6229c00f1ba679c0fd1df4d7bedf9d9ec1bdad9c0791b4691b8049bec61bd941d7341c3709b90e9b9891bd839be1c9ba7f9bec39bd4f9c4bf1b50c1bc351c1a29cf9a1bc041b99e1ca4b9b3369cbfa1c2569be7e1c5a61c30f1c6fb9b4679b5d39ba541c0919c29e9ba811c2339c1559b32e1bfba9bc2c9c0499bee91c97f9c2789b8ee9b93c9c3d81bbfa9c9809b8ed1cac31cf299bfbc9bdc19c1411b3e79bed71dea01c4c19b78e1bf7b9bd049c38b9b9491bde09c6569cb969c2129c2a61ca3c9caa29c8b21bd601b2db9c17c9bdf89bfa41bd581bf689 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4701 : PLift (examine 4701 100 0xb8981cc779bc3e9e0f23c4831be129bdb11c0109bcd11bb6c1bcbd9bde81c09a1c38d1c11e9c1ca9bb171bb8a1bb361c91b1bcd79c83a1d8319ba181b4731c45b9d1893c0311bc339bcdc1c6ca1be969d11d1c8c59c8f71d32e9c4b61c0cb9c7459bce51bee49c3011c9101c2c21ce7d1bafb9bd4c1d4ff9bcbc1c2791c4db9cf3c7bf881bdfa9d34c9c2e31ccfb9bbe11cdc31c9541c11b1c4259c7799b2f51b7599ba2d1c9691e1eb9c3379d3609d16d1c2ae9bfbb1c7879bfd71c6be1b6b31cafc9c10e1c8561c4b01c1001d3d39ddef3cd0c1d2791cb371c1889c54f1bdc61bf9c9cca31db1d9bf131c9fe9d4159c4279c1229c06a1d7179 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4801 : PLift (examine 4801 100 0xc5801c3fa1d6969c9659d1279ceb61c50b9c4759c7d29c5381c76c9c0569c86e9c0a09bf579ca589c6f29d39b1be349b9ca1c6419d1da1c2929c2951c3f31ca241d4321c6c31c50b1c1069c3559c1db1ca879ddb19c4411db8a1c6509d0d51c6f59bfce9cb3c9c4c99bdb51cdb01cd1c9d9609be891c7a81c0439bdb29c80d1d6d59dd4e9d5ca9cbb81d2739c3a39c4391c6df1ddfb9c2da9d4b79c86b9cd981c9131e43e9d60b1ddd49c8b99cf349cc511cd639cece1d45b1da149cf881d3ce1cdc69cb851d1a91c8411c0b81c8de9d5df1d4e61c2021cdec1d4ba9c7741c27f1db319ccfc1e35f7c9b39c0ab1c8239cba59dd681c9a01d1d01 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table4901 : PLift (examine 4901 100 0xdaab9cc3d9c0e11c6461cab79c1f69c95c9c8e69cc391e20e1ce0e1c0f91c0451cfba1d0e31cd9e1c1bd9c9269c7a21cd849cf221cdcf1c9de1d8949c5939c5711e00e1d0109e0bc7d4ce1c8111d3231d39d9db6c1ca1b9d7da1c8f89eeb37c9451df021d6729cb609ea979ce221ccd61c2b81cda71cc599d5271ca8a1ca531d1c89cb0e1e18b9c8ed9d7791c8639d4b51c68a1bce91d21b1c9b11d2851c64e1e3b99d29a9d5071ca649c7a69c8a61d81b1c5fa1dd881c91a9cad39cf259d1761dcd41e9e19d0f81c9a21eb5f1d0721cdab1d0b91db869d99c1dc531cd961d54f9d2d91d1879ce069da2d9e2001da209c9f19c77b1ca121d3ab9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table5001 : PLift (examine 5001 100 0xcdba1dbe99da3b1dc2d1cd8c1ccd01c7999d4591e4b09db9d1d5619d4fc9d2301d6019d0cc9cdee9ccbc9e0549c96d9d4389d82c9d1671c3439ddf39d9c99dc3c9cdad1d9289cda51d7a11cd0d9c7931cab91cf1c1d5611d80f1d07d1d40b1cad81d82e1c7f49d7cb1cc5f9dbde1cef29d8a51d83d1dbd81ce471d1a31d40d1d0b71e9fb9cfa19d8b51ca991ca5a1d8421cea41c90c1d1059d6201d6c69d35b9d4399d0eb9d1bc9debd1e0ad9d33b1cb279d9ae1c7919cf6c1d0289ccaf9d6421ca769cf361d4249de6f1d50d1e35d9e19c1d9531cd841ccc79e31f1d8629ebc07cdbe9e1d21d5139d7099cfc71c7451e5e19de379e3b01cf379 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
def table5101 : PLift (examine 5101 100 0xe0d59d33c1dcde9d7171d7b79d7de9d3709dcea9e8af9d9e41d8481ef6f9cb761d8b69ec6e3cb6b1de059ecbf9d6951d6271cd589d0849de479dec71e0009cfd61d6679cbd29d03d9ce951d79f9ce681cf8c9d2b29d1ca1dcfc9df8b9d13f9d13b1e30a1e3c89d8571e2319d4539e23e1d91c9d47b9eadf1d6609f9e59e3659d0441d75f9ede99e2a21e9b69de011d96f1e1671db749fc029dfdb1d9889df919f07f7d6c61e6ac1d1341e8e19d5ac9e5de1f7b59d8989dc381df481e1bc9d6409d41e9d8229ce839d2251dfad1e1e59d6a41d31a1d24a9d5ee1d7701e0c99dd369ead91e5ea9e5309d01b9e5091db5b1e6ce1ca081c8989f65c9 = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
theorem witnesses (n : ℕ) (hl : 0 < n) (hu : n ≤ 5200) : found n := by
  by_cases h101 : n < 101
  · exact examine_spec table1.down n hl h101
  by_cases h201 : n < 201
  · exact examine_spec table101.down n (Nat.le_of_not_lt h101) h201
  by_cases h301 : n < 301
  · exact examine_spec table201.down n (Nat.le_of_not_lt h201) h301
  by_cases h401 : n < 401
  · exact examine_spec table301.down n (Nat.le_of_not_lt h301) h401
  by_cases h501 : n < 501
  · exact examine_spec table401.down n (Nat.le_of_not_lt h401) h501
  by_cases h601 : n < 601
  · exact examine_spec table501.down n (Nat.le_of_not_lt h501) h601
  by_cases h701 : n < 701
  · exact examine_spec table601.down n (Nat.le_of_not_lt h601) h701
  by_cases h801 : n < 801
  · exact examine_spec table701.down n (Nat.le_of_not_lt h701) h801
  by_cases h901 : n < 901
  · exact examine_spec table801.down n (Nat.le_of_not_lt h801) h901
  by_cases h1001 : n < 1001
  · exact examine_spec table901.down n (Nat.le_of_not_lt h901) h1001
  by_cases h1101 : n < 1101
  · exact examine_spec table1001.down n (Nat.le_of_not_lt h1001) h1101
  by_cases h1201 : n < 1201
  · exact examine_spec table1101.down n (Nat.le_of_not_lt h1101) h1201
  by_cases h1301 : n < 1301
  · exact examine_spec table1201.down n (Nat.le_of_not_lt h1201) h1301
  by_cases h1401 : n < 1401
  · exact examine_spec table1301.down n (Nat.le_of_not_lt h1301) h1401
  by_cases h1501 : n < 1501
  · exact examine_spec table1401.down n (Nat.le_of_not_lt h1401) h1501
  by_cases h1601 : n < 1601
  · exact examine_spec table1501.down n (Nat.le_of_not_lt h1501) h1601
  by_cases h1701 : n < 1701
  · exact examine_spec table1601.down n (Nat.le_of_not_lt h1601) h1701
  by_cases h1801 : n < 1801
  · exact examine_spec table1701.down n (Nat.le_of_not_lt h1701) h1801
  by_cases h1901 : n < 1901
  · exact examine_spec table1801.down n (Nat.le_of_not_lt h1801) h1901
  by_cases h2001 : n < 2001
  · exact examine_spec table1901.down n (Nat.le_of_not_lt h1901) h2001
  by_cases h2101 : n < 2101
  · exact examine_spec table2001.down n (Nat.le_of_not_lt h2001) h2101
  by_cases h2201 : n < 2201
  · exact examine_spec table2101.down n (Nat.le_of_not_lt h2101) h2201
  by_cases h2301 : n < 2301
  · exact examine_spec table2201.down n (Nat.le_of_not_lt h2201) h2301
  by_cases h2401 : n < 2401
  · exact examine_spec table2301.down n (Nat.le_of_not_lt h2301) h2401
  by_cases h2501 : n < 2501
  · exact examine_spec table2401.down n (Nat.le_of_not_lt h2401) h2501
  by_cases h2601 : n < 2601
  · exact examine_spec table2501.down n (Nat.le_of_not_lt h2501) h2601
  by_cases h2701 : n < 2701
  · exact examine_spec table2601.down n (Nat.le_of_not_lt h2601) h2701
  by_cases h2801 : n < 2801
  · exact examine_spec table2701.down n (Nat.le_of_not_lt h2701) h2801
  by_cases h2901 : n < 2901
  · exact examine_spec table2801.down n (Nat.le_of_not_lt h2801) h2901
  by_cases h3001 : n < 3001
  · exact examine_spec table2901.down n (Nat.le_of_not_lt h2901) h3001
  by_cases h3101 : n < 3101
  · exact examine_spec table3001.down n (Nat.le_of_not_lt h3001) h3101
  by_cases h3201 : n < 3201
  · exact examine_spec table3101.down n (Nat.le_of_not_lt h3101) h3201
  by_cases h3301 : n < 3301
  · exact examine_spec table3201.down n (Nat.le_of_not_lt h3201) h3301
  by_cases h3401 : n < 3401
  · exact examine_spec table3301.down n (Nat.le_of_not_lt h3301) h3401
  by_cases h3501 : n < 3501
  · exact examine_spec table3401.down n (Nat.le_of_not_lt h3401) h3501
  by_cases h3601 : n < 3601
  · exact examine_spec table3501.down n (Nat.le_of_not_lt h3501) h3601
  by_cases h3701 : n < 3701
  · exact examine_spec table3601.down n (Nat.le_of_not_lt h3601) h3701
  by_cases h3801 : n < 3801
  · exact examine_spec table3701.down n (Nat.le_of_not_lt h3701) h3801
  by_cases h3901 : n < 3901
  · exact examine_spec table3801.down n (Nat.le_of_not_lt h3801) h3901
  by_cases h4001 : n < 4001
  · exact examine_spec table3901.down n (Nat.le_of_not_lt h3901) h4001
  by_cases h4101 : n < 4101
  · exact examine_spec table4001.down n (Nat.le_of_not_lt h4001) h4101
  by_cases h4201 : n < 4201
  · exact examine_spec table4101.down n (Nat.le_of_not_lt h4101) h4201
  by_cases h4301 : n < 4301
  · exact examine_spec table4201.down n (Nat.le_of_not_lt h4201) h4301
  by_cases h4401 : n < 4401
  · exact examine_spec table4301.down n (Nat.le_of_not_lt h4301) h4401
  by_cases h4501 : n < 4501
  · exact examine_spec table4401.down n (Nat.le_of_not_lt h4401) h4501
  by_cases h4601 : n < 4601
  · exact examine_spec table4501.down n (Nat.le_of_not_lt h4501) h4601
  by_cases h4701 : n < 4701
  · exact examine_spec table4601.down n (Nat.le_of_not_lt h4601) h4701
  by_cases h4801 : n < 4801
  · exact examine_spec table4701.down n (Nat.le_of_not_lt h4701) h4801
  by_cases h4901 : n < 4901
  · exact examine_spec table4801.down n (Nat.le_of_not_lt h4801) h4901
  by_cases h5001 : n < 5001
  · exact examine_spec table4901.down n (Nat.le_of_not_lt h4901) h5001
  by_cases h5101 : n < 5101
  · exact examine_spec table5001.down n (Nat.le_of_not_lt h5001) h5101
  exact examine_spec table5101.down n (Nat.le_of_not_lt h5101) (Nat.lt_succ_of_le hu)


/-- The same upper bound on the witnessing prime works from 1 through 5200. -/
theorem bounded (n : ℕ) (hl : 0 < n) (hu : n ≤ 5200) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 1032233 ∧ (targets p).card = n := by
  obtain ⟨p,hp,hc,he⟩ := witnesses n hl hu
  exact ⟨p, hp, hc, (recover_count hc).symm.trans
    ((congrArg (fun a => slot a p) expansion_eq).trans he)⟩

end PrimeCounts5200

theorem OMA.solution : OMA.R_oeis_a276533_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p,hp,_,hv⟩ := PrimeCounts5200.bounded n (by omega) hu
  exact ⟨p,hp,hv⟩


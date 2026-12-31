import OMAStatements.S_oeis_a283712_c2
import Mathlib

/-!
Rule 758 from a single ON cell. We prove an invariant of the evolution for all stages `n ≥ 8`:
* near the left corner (`x + n ≤ 6`) the pattern is periodic in `n` with period 8 (table `Wd`);
* the three central rows `|y| ≤ 1` are ON from distance 4 of the left corner up to `x = -3`;
* the `5 × 5` box around the origin is frozen (table `Cd`).
The small stages `n ≤ 8` are checked against an explicit table (`Ed`).
From this the x-axis is known exactly, which gives closed forms for the sequence.
-/

namespace HB39R758a

open OMA.S_oeis_a283712_c2
open PowerSeries

def rl (c l rr d u : Bool) : Bool :=
  Nat.testBit 758 (c.toNat + 2 * (l.toNat + rr.toNat + d.toNat + u.toNat))

theorem state_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

theorem state_succ (n : ℕ) (x y : ℤ) :
    state (n + 1) x y = rl (state n x y) (state n (x - 1) y) (state n (x + 1) y)
      (state n x (y - 1)) (state n x (y + 1)) := rfl

theorem rl_swap : ∀ c l rr d u : Bool, rl c l rr d u = rl c rr l d u := by decide +kernel

theorem rl_on : ∀ d u : Bool, rl true true true d u = true := by decide +kernel

theorem rl_off : rl false false false false false = false := by decide +kernel

theorem toNatEx (z : ℤ) (h : 0 ≤ z) : ∃ i : ℕ, z = (i : ℤ) :=
  ⟨z.toNat, (Int.toNat_of_nonneg h).symm⟩

theorem symm_x (n : ℕ) : ∀ x y : ℤ, state n (-x) y = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [state_zero, state_zero]
    by_cases hx : x = 0
    · subst hx
      simp
    · have h1 : ¬ (-x = 0 ∧ y = 0) := by omega
      have h2 : ¬ (x = 0 ∧ y = 0) := by omega
      rw [decide_eq_false h1, decide_eq_false h2]
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ]
    have h1 : -x - 1 = -(x + 1) := by ring
    have h2 : -x + 1 = -(x - 1) := by ring
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    exact rl_swap _ _ _ _ _

/-! ### Exact stages `0 ≤ n ≤ 8` -/

def rowsD : List (List ℕ) := [[1], [2, 7, 2], [4, 10, 21, 10, 4], [8, 28, 54, 107, 54, 28, 8], [16, 40, 124, 238, 341, 238, 124, 40, 16], [32, 112, 136, 508, 730, 1707, 730, 508, 136, 112, 32], [64, 160, 336, 744, 1524, 3002, 5981, 3002, 1524, 744, 336, 160, 64], [128, 448, 864, 1584, 3544, 7148, 14198, 26291, 14198, 7148, 3544, 1584, 864, 448, 128], [256, 640, 1984, 4064, 8176, 15288, 30684, 65278, 97661, 65278, 30684, 15288, 8176, 4064, 1984, 640, 256]]

def Ed (n : ℕ) (x y : ℤ) : Bool :=
  if 0 ≤ x + (n:ℤ) ∧ x ≤ (n:ℤ) ∧ 0 ≤ y + (n:ℤ) ∧ y ≤ (n:ℤ) then
    Nat.testBit ((rowsD.getD n []).getD (y + (n:ℤ)).toNat 0) (x + (n:ℤ)).toNat
  else false

theorem Ed_out (n : ℕ) (x y : ℤ) (h : x < -(n:ℤ) ∨ (n:ℤ) < x ∨ y < -(n:ℤ) ∨ (n:ℤ) < y) :
    Ed n x y = false := by
  unfold Ed
  split
  · exfalso
    omega
  · rfl

theorem Ed_check : ∀ n : ℕ, n < 8 → ∀ i : ℕ, i < 2 * n + 3 → ∀ j : ℕ, j < 2 * n + 3 →
    rl (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1) - 1) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1) + 1) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1) - 1))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1) + 1))
      = Ed (n + 1) ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1)) := by
  decide +kernel

theorem Ed_zero (x y : ℤ) : state 0 x y = Ed 0 x y := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    decide +kernel
  · rw [state_zero, decide_eq_false h, Ed_out 0 x y (by omega)]

theorem Ed_all : ∀ n : ℕ, n ≤ 8 → ∀ x y : ℤ, state n x y = Ed n x y := by
  intro n
  induction n with
  | zero =>
    intro _ x y
    exact Ed_zero x y
  | succ n ih =>
    intro hn x y
    have ih' := ih (by omega)
    rw [state_succ, ih' x y, ih' (x - 1) y, ih' (x + 1) y, ih' x (y - 1), ih' x (y + 1)]
    by_cases hb : -((n:ℤ) + 1) ≤ x ∧ x ≤ (n:ℤ) + 1 ∧ -((n:ℤ) + 1) ≤ y ∧ y ≤ (n:ℤ) + 1
    · obtain ⟨i, hi⟩ := toNatEx (x + ((n:ℤ) + 1)) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + ((n:ℤ) + 1)) (by omega)
      have hx : x = (i:ℤ) - ((n:ℤ) + 1) := by omega
      have hy : y = (j:ℤ) - ((n:ℤ) + 1) := by omega
      subst hx hy
      exact Ed_check n (by omega) i (by omega) j (by omega)
    · rw [Ed_out n x y (by omega), Ed_out n (x - 1) y (by omega), Ed_out n (x + 1) y (by omega),
        Ed_out n x (y - 1) (by omega), Ed_out n x (y + 1) (by omega),
        Ed_out (n + 1) x y (by omega)]
      exact rl_off

/-! ### The left corner, periodic with period 8 for `n ≥ 8` -/

def wrowsD : List (List ℕ) := [[64, 160, 496, 1016, 2044, 3822, 7671], [64, 224, 272, 1016, 2044, 4094, 7919], [64, 160, 336, 744, 2044, 4094, 8191], [64, 224, 432, 792, 1252, 4094, 8191], [64, 160, 496, 1016, 1524, 3066, 8191], [64, 224, 272, 1016, 1524, 3574, 5113], [64, 160, 336, 744, 1524, 3066, 6141], [64, 224, 432, 792, 1772, 3574, 7163]]

def Wd (k : ℕ) (u y : ℤ) : Bool :=
  if 0 ≤ u ∧ u ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 then
    Nat.testBit ((wrowsD.getD k []).getD u.toNat 0) (y + 6).toNat
  else false

theorem Wd_out (k : ℕ) (u y : ℤ) (h : u < 0 ∨ 6 < u ∨ y < -6 ∨ 6 < y) : Wd k u y = false := by
  unfold Wd
  split
  · exfalso
    omega
  · rfl

theorem Wd_check : ∀ k : ℕ, k < 8 → ∀ i : ℕ, i < 7 → ∀ j : ℕ, j < 15 →
    rl (Wd k ((i:ℤ) - 1) ((j:ℤ) - 7)) (Wd k ((i:ℤ) - 2) ((j:ℤ) - 7)) (Wd k (i:ℤ) ((j:ℤ) - 7))
       (Wd k ((i:ℤ) - 1) ((j:ℤ) - 7 - 1)) (Wd k ((i:ℤ) - 1) ((j:ℤ) - 7 + 1))
      = Wd ((k + 1) % 8) (i:ℤ) ((j:ℤ) - 7) := by
  decide +kernel

theorem Wd_step (k : ℕ) (hk : k < 8) (u y : ℤ) (hu : u ≤ 6) :
    rl (Wd k (u - 1) y) (Wd k (u - 2) y) (Wd k u y) (Wd k (u - 1) (y - 1)) (Wd k (u - 1) (y + 1))
      = Wd ((k + 1) % 8) u y := by
  by_cases hb : 0 ≤ u ∧ -7 ≤ y ∧ y ≤ 7
  · obtain ⟨i, hi⟩ := toNatEx u hb.1
    obtain ⟨j, hj⟩ := toNatEx (y + 7) (by omega)
    have hy : y = (j:ℤ) - 7 := by omega
    subst hi hy
    exact Wd_check k hk i (by omega) j (by omega)
  · rw [Wd_out k (u - 1) y (by omega), Wd_out k (u - 2) y (by omega), Wd_out k u y (by omega),
      Wd_out k (u - 1) (y - 1) (by omega), Wd_out k (u - 1) (y + 1) (by omega),
      Wd_out ((k + 1) % 8) u y (by omega)]
    exact rl_off

theorem Wd_strip_check : ∀ k : ℕ, k < 8 → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Wd k ((i:ℤ) + 4) ((j:ℤ) - 1) = true := by
  decide +kernel

theorem Wd_strip (k : ℕ) (hk : k < 8) (u y : ℤ) (h1 : 4 ≤ u) (h2 : u ≤ 6) (h3 : -1 ≤ y)
    (h4 : y ≤ 1) : Wd k u y = true := by
  obtain ⟨i, hi⟩ := toNatEx (u - 4) (by omega)
  obtain ⟨j, hj⟩ := toNatEx (y + 1) (by omega)
  have hu : u = (i:ℤ) + 4 := by omega
  have hy : y = (j:ℤ) - 1 := by omega
  subst hu hy
  exact Wd_strip_check k hk i (by omega) j (by omega)

/-! ### The frozen centre -/

def Cd (x y : ℤ) : Bool := !(decide ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))))

def Kd (x y : ℤ) (b : Bool) : Bool :=
  if -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 then Cd x y else if -1 ≤ y ∧ y ≤ 1 then true else b

theorem Cd_check : ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 5 → ∀ b1 b2 b3 b4 : Bool,
    rl (Cd ((i:ℤ) - 2) ((j:ℤ) - 2)) (Kd ((i:ℤ) - 2 - 1) ((j:ℤ) - 2) b1)
      (Kd ((i:ℤ) - 2 + 1) ((j:ℤ) - 2) b2) (Kd ((i:ℤ) - 2) ((j:ℤ) - 2 - 1) b3)
      (Kd ((i:ℤ) - 2) ((j:ℤ) - 2 + 1) b4) = Cd ((i:ℤ) - 2) ((j:ℤ) - 2) := by
  decide +kernel

theorem Cd_m2 (y : ℤ) : Cd (-2) y = true := by
  have h : ¬ (((-2:ℤ) = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ ((-2:ℤ) = 1 ∨ (-2:ℤ) = -1))) := by omega
  unfold Cd
  rw [decide_eq_false h]
  rfl

/-! ### The invariant -/

def Inv (n : ℕ) : Prop :=
  (∀ x y : ℤ, x + (n:ℤ) ≤ 6 → state n x y = Wd (n % 8) (x + (n:ℤ)) y) ∧
  (∀ x y : ℤ, -1 ≤ y → y ≤ 1 → x ≤ -3 → 4 ≤ x + (n:ℤ) → state n x y = true) ∧
  (∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -2 ≤ y → y ≤ 2 → state n x y = Cd x y)

theorem A8_check : ∀ i : ℕ, i < 7 → ∀ j : ℕ, j < 17 → Ed 8 ((i:ℤ) - 8) ((j:ℤ) - 8) = Wd 0 (i:ℤ) ((j:ℤ) - 8) := by
  decide +kernel

theorem B8_check : ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 3 → Ed 8 ((i:ℤ) - 4) ((j:ℤ) - 1) = true := by
  decide +kernel

theorem C8_check : ∀ i : ℕ, i < 5 → ∀ j : ℕ, j < 5 → Ed 8 ((i:ℤ) - 2) ((j:ℤ) - 2) = Cd ((i:ℤ) - 2) ((j:ℤ) - 2) := by
  decide +kernel

theorem Inv8 : Inv 8 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx
    rw [Ed_all 8 le_rfl x y]
    have h88 : (8:ℕ) % 8 = 0 := by norm_num
    rw [h88]
    by_cases hb : -8 ≤ x ∧ -8 ≤ y ∧ y ≤ 8
    · obtain ⟨i, hi⟩ := toNatEx (x + 8) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + 8) (by omega)
      have hx' : x = (i:ℤ) - 8 := by omega
      have hy' : y = (j:ℤ) - 8 := by omega
      subst hx' hy'
      have e : (i:ℤ) - 8 + ((8:ℕ):ℤ) = (i:ℤ) := by norm_num
      rw [e]
      exact A8_check i (by omega) j (by omega)
    · rw [Ed_out 8 x y (by omega), Wd_out 0 (x + ((8:ℕ):ℤ)) y (by omega)]
  · intro x y h1 h2 h3 h4
    rw [Ed_all 8 le_rfl x y]
    obtain ⟨i, hi⟩ := toNatEx (x + 4) (by omega)
    obtain ⟨j, hj⟩ := toNatEx (y + 1) (by omega)
    have hx' : x = (i:ℤ) - 4 := by omega
    have hy' : y = (j:ℤ) - 1 := by omega
    subst hx' hy'
    exact B8_check i (by omega) j (by omega)
  · intro x y h1 h2 h3 h4
    rw [Ed_all 8 le_rfl x y]
    obtain ⟨i, hi⟩ := toNatEx (x + 2) (by omega)
    obtain ⟨j, hj⟩ := toNatEx (y + 2) (by omega)
    have hx' : x = (i:ℤ) - 2 := by omega
    have hy' : y = (j:ℤ) - 2 := by omega
    subst hx' hy'
    exact C8_check i (by omega) j (by omega)

theorem Keq (n : ℕ) (hn : 8 ≤ n) (hI : Inv n) (x y : ℤ) (hx1 : -3 ≤ x) (hx2 : x ≤ 3) :
    state n x y = Kd x y (state n x y) := by
  unfold Kd
  by_cases h1 : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · rw [if_pos h1]
    exact hI.2.2 x y h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  · rw [if_neg h1]
    by_cases h2 : -1 ≤ y ∧ y ≤ 1
    · rw [if_pos h2]
      rcases (show x = -3 ∨ x = 3 by omega) with hx | hx
      · exact hI.2.1 x y h2.1 h2.2 (by omega) (by omega)
      · rw [← symm_x n x y]
        exact hI.2.1 (-x) y h2.1 h2.2 (by omega) (by omega)
    · rw [if_neg h2]

theorem Inv_succ (n : ℕ) (hn : 8 ≤ n) (hI : Inv n) : Inv (n + 1) := by
  have hA := hI.1
  have hB := hI.2.1
  have hC := hI.2.2
  have hA' : ∀ x y : ℤ, x + ((n + 1 : ℕ) : ℤ) ≤ 6 →
      state (n + 1) x y = Wd ((n + 1) % 8) (x + ((n + 1 : ℕ) : ℤ)) y := by
    intro x y hx
    rw [state_succ, hA x y (by omega), hA (x - 1) y (by omega), hA (x + 1) y (by omega),
      hA x (y - 1) (by omega), hA x (y + 1) (by omega)]
    have e1 : x + (n:ℤ) = x + ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have e2 : x - 1 + (n:ℤ) = x + ((n + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e3 : x + 1 + (n:ℤ) = x + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    have hm : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [hm]
    exact Wd_step (n % 8) (Nat.mod_lt _ (by norm_num)) _ y (by omega)
  have hB' : ∀ x y : ℤ, -1 ≤ y → y ≤ 1 → x ≤ -3 → 4 ≤ x + ((n + 1 : ℕ) : ℤ) →
      state (n + 1) x y = true := by
    intro x y h1 h2 h3 h4
    by_cases h5 : x + ((n + 1 : ℕ) : ℤ) ≤ 6
    · rw [hA' x y h5]
      exact Wd_strip _ (Nat.mod_lt _ (by norm_num)) _ y h4 h5 h1 h2
    · rw [state_succ, hB x y h1 h2 h3 (by omega), hB (x - 1) y h1 h2 (by omega) (by omega)]
      by_cases h6 : x + 1 ≤ -3
      · rw [hB (x + 1) y h1 h2 h6 (by omega)]
        exact rl_on _ _
      · have hx : x + 1 = -2 := by omega
        rw [hx, hC (-2) y (by norm_num) (by norm_num) (by omega) (by omega), Cd_m2]
        exact rl_on _ _
  have hC' : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -2 ≤ y → y ≤ 2 → state (n + 1) x y = Cd x y := by
    intro x y h1 h2 h3 h4
    rw [state_succ, hC x y h1 h2 h3 h4]
    obtain ⟨i, hi⟩ := toNatEx (x + 2) (by omega)
    obtain ⟨j, hj⟩ := toNatEx (y + 2) (by omega)
    have key := Cd_check i (by omega) j (by omega) (state n (x - 1) y) (state n (x + 1) y)
      (state n x (y - 1)) (state n x (y + 1))
    have ex : (i:ℤ) - 2 = x := by omega
    have ey : (j:ℤ) - 2 = y := by omega
    rw [ex, ey] at key
    rw [← Keq n hn hI (x - 1) y (by omega) (by omega), ← Keq n hn hI (x + 1) y (by omega) (by omega),
      ← Keq n hn hI x (y - 1) (by omega) (by omega), ← Keq n hn hI x (y + 1) (by omega) (by omega)]
      at key
    exact key
  exact ⟨hA', hB', hC'⟩

theorem Inv_all (n : ℕ) (hn : 8 ≤ n) : Inv n := by
  induction n, hn using Nat.le_induction with
  | base => exact Inv8
  | succ n hn ih => exact Inv_succ n hn ih

/-! ### Digit sums in Horner form -/

def Hs (f : ℕ → ℕ) (b : ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, f i * b ^ (m - 1 - i)

theorem Hs_zero (f : ℕ → ℕ) (b : ℕ) : Hs f b 0 = 0 := by
  unfold Hs
  simp

theorem Hs_succ (f : ℕ → ℕ) (b m : ℕ) : Hs f b (m + 1) = b * Hs f b m + f m := by
  unfold Hs
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have h1 : m + 1 - 1 - m = 0 := by omega
  rw [h1, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h2 : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
  rw [h2, pow_succ]
  ring

theorem Hs_congr (f g : ℕ → ℕ) (b m : ℕ) (h : ∀ i, i < m → f i = g i) : Hs f b m = Hs g b m := by
  unfold Hs
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem Hs_add (f : ℕ → ℕ) (b m : ℕ) :
    ∀ j, Hs f b (m + j) = b ^ j * Hs f b m + Hs (fun t => f (m + t)) b j := by
  intro j
  induction j with
  | zero => simp [Hs_zero]
  | succ j ih =>
    rw [← Nat.add_assoc, Hs_succ f b (m + j), ih, Hs_succ (fun t => f (m + t)) b j, pow_succ]
    ring


/-! ### The x-axis read from the left corner -/

def fL (n i : ℕ) : ℕ := (state n ((i:ℤ) - (n:ℤ)) 0).toNat

theorem bitA (n : ℕ) (hI : Inv n) (i : ℕ) (hi : i ≤ 6) : fL n i = (Wd (n % 8) (i:ℤ) 0).toNat := by
  unfold fL
  rw [hI.1 ((i:ℤ) - (n:ℤ)) 0 (by omega), sub_add_cancel]

theorem bitB (n : ℕ) (hI : Inv n) (i : ℕ) (h1 : 7 ≤ i) (h2 : i + 3 ≤ n) : fL n i = 1 := by
  unfold fL
  rw [hI.2.1 ((i:ℤ) - (n:ℤ)) 0 (by norm_num) (by norm_num) (by omega) (by omega)]
  try rfl

theorem bitM2 (n : ℕ) (hI : Inv n) (i : ℕ) (h : i + 2 = n) : fL n i = 1 := by
  unfold fL
  rw [show (i:ℤ) - (n:ℤ) = -2 by omega,
    hI.2.2 (-2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem bitM1 (n : ℕ) (hI : Inv n) (i : ℕ) (h : i + 1 = n) : fL n i = 0 := by
  unfold fL
  rw [show (i:ℤ) - (n:ℤ) = -1 by omega,
    hI.2.2 (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem bitZ (n : ℕ) (hI : Inv n) (i : ℕ) (h : i = n) : fL n i = 1 := by
  unfold fL
  rw [show (i:ℤ) - (n:ℤ) = 0 by omega,
    hI.2.2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem a_eq (n : ℕ) : a n = Hs (fL n) 10 (n + 1) := by
  unfold OMA.S_oeis_a283712_c2.a Hs fL
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + 1 - 1 - i = n - i by omega]

theorem a_E (n : ℕ) (hn : n ≤ 8) :
    a n = Hs (fun i => (Ed n ((i:ℤ) - (n:ℤ)) 0).toNat) 10 (n + 1) := by
  rw [a_eq]
  apply Hs_congr
  intro i _
  unfold fL
  rw [Ed_all n hn]

def Pv (k : ℕ) : ℕ := Hs (fun i => (Wd k (i:ℤ) 0).toNat) 10 7

theorem Pv_per : ∀ k < 8, Pv ((k + 4) % 8) = Pv k := by
  decide +kernel

theorem Pv_per' (m : ℕ) : Pv ((m + 4) % 8) = Pv (m % 8) := by
  rw [show (m + 4) % 8 = (m % 8 + 4) % 8 by omega]
  exact Pv_per (m % 8) (Nat.mod_lt _ (by norm_num))

theorem closed (n : ℕ) (hn : 9 ≤ n) : 9 * a n + 91 = (9 * Pv (n % 8) + 1) * 10 ^ (n - 6) := by
  have hI := Inv_all n (by omega)
  have h7 : Hs (fL n) 10 7 = Pv (n % 8) := by
    unfold Pv
    apply Hs_congr
    intro i hi
    exact bitA n hI i (by omega)
  have hmid : ∀ m, 7 ≤ m → m ≤ n - 2 →
      9 * Hs (fL n) 10 m + 1 = (9 * Pv (n % 8) + 1) * 10 ^ (m - 7) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      simp [h7]
    | succ m hm ih =>
      intro hle
      have ih' := ih (by omega)
      rw [Hs_succ, bitB n hI m hm (by omega), show m + 1 - 7 = (m - 7) + 1 by omega, pow_succ,
        ← mul_assoc]
      generalize (9 * Pv (n % 8) + 1) * 10 ^ (m - 7) = T at ih' ⊢
      omega
  have hA := hmid (n - 2) (by omega) le_rfl
  rw [a_eq, show n + 1 = (n - 2) + 1 + 1 + 1 by omega, Hs_succ (fL n) 10 ((n - 2) + 1 + 1),
    Hs_succ (fL n) 10 ((n - 2) + 1), Hs_succ (fL n) 10 (n - 2),
    bitM2 n hI (n - 2) (by omega), bitM1 n hI (n - 2 + 1) (by omega),
    bitZ n hI (n - 2 + 1 + 1) (by omega),
    show n - 6 = (n - 2 - 7) + 3 by omega, pow_add, ← mul_assoc]
  generalize (9 * Pv (n % 8) + 1) * 10 ^ (n - 2 - 7) = T at hA ⊢
  rw [show (10:ℕ) ^ 3 = 1000 by norm_num]
  omega

theorem rec_big (n : ℕ) (hn : 14 ≤ n) :
    (a n : ℤ) = a (n - 1) + 10000 * a (n - 4) - 10000 * a (n - 5) := by
  have h0 := closed n (by omega)
  have h1 := closed (n - 1) (by omega)
  have h4 := closed (n - 4) (by omega)
  have h5 := closed (n - 5) (by omega)
  have p4 : Pv ((n - 4) % 8) = Pv (n % 8) := by
    have := Pv_per' (n - 4)
    rw [show n - 4 + 4 = n by omega] at this
    exact this.symm
  have p5 : Pv ((n - 5) % 8) = Pv ((n - 1) % 8) := by
    have := Pv_per' (n - 5)
    rw [show n - 5 + 4 = n - 1 by omega] at this
    exact this.symm
  rw [p4] at h4
  rw [p5] at h5
  rw [show n - 6 = (n - 11) + 5 by omega, pow_add] at h0
  rw [show n - 1 - 6 = (n - 11) + 4 by omega, pow_add] at h1
  rw [show n - 4 - 6 = (n - 11) + 1 by omega, pow_add] at h4
  rw [show n - 5 - 6 = n - 11 by omega] at h5
  generalize 10 ^ (n - 11) = T at h0 h1 h4 h5
  generalize Pv (n % 8) = P0 at h0 h4
  generalize Pv ((n - 1) % 8) = P1 at h1 h5
  have h0' : 9 * (a n : ℤ) + 91 = (9 * (P0:ℤ) + 1) * ((T:ℤ) * 10 ^ 5) := by exact_mod_cast h0
  have h1' : 9 * (a (n - 1) : ℤ) + 91 = (9 * (P1:ℤ) + 1) * ((T:ℤ) * 10 ^ 4) := by
    exact_mod_cast h1
  have h4' : 9 * (a (n - 4) : ℤ) + 91 = (9 * (P0:ℤ) + 1) * ((T:ℤ) * 10 ^ 1) := by
    exact_mod_cast h4
  have h5' : 9 * (a (n - 5) : ℤ) + 91 = (9 * (P1:ℤ) + 1) * (T:ℤ) := by exact_mod_cast h5
  have key : (9:ℤ) * ((a n : ℤ) - (a (n - 1) + 10000 * a (n - 4) - 10000 * a (n - 5))) = 0 := by
    linear_combination h0' - h1' - 10000 * h4' + 10000 * h5'
  omega

/-! ### Small values -/

theorem va0 : a 0 = 1 := by
  rw [a_E 0 (by norm_num)]
  decide +kernel

theorem va1 : a 1 = 11 := by
  rw [a_E 1 (by norm_num)]
  decide +kernel

theorem va2 : a 2 = 101 := by
  rw [a_E 2 (by norm_num)]
  decide +kernel

theorem va3 : a 3 = 1101 := by
  rw [a_E 3 (by norm_num)]
  decide +kernel

theorem va4 : a 4 = 10101 := by
  rw [a_E 4 (by norm_num)]
  decide +kernel

theorem va5 : a 5 = 110101 := by
  rw [a_E 5 (by norm_num)]
  decide +kernel

theorem va6 : a 6 = 1011101 := by
  rw [a_E 6 (by norm_num)]
  decide +kernel

theorem va7 : a 7 = 11001101 := by
  rw [a_E 7 (by norm_num)]
  decide +kernel

theorem va8 : a 8 = 101111101 := by
  rw [a_E 8 (by norm_num)]
  decide +kernel

theorem va9 : a 9 = 1101111101 := by
  have h := closed 9 (by norm_num)
  have hp : Pv (9 % 8) = 1101111 := by decide +kernel
  rw [hp] at h
  norm_num at h
  omega

theorem va10 : a 10 = 10111111101 := by
  have h := closed 10 (by norm_num)
  have hp : Pv (10 % 8) = 1011111 := by decide +kernel
  rw [hp] at h
  norm_num at h
  omega

theorem va11 : a 11 = 110011111101 := by
  have h := closed 11 (by norm_num)
  have hp : Pv (11 % 8) = 1100111 := by decide +kernel
  rw [hp] at h
  norm_num at h
  omega

theorem va12 : a 12 = 1011111111101 := by
  have h := closed 12 (by norm_num)
  have hp : Pv (12 % 8) = 1011111 := by decide +kernel
  rw [hp] at h
  norm_num at h
  omega

theorem va13 : a 13 = 11011111111101 := by
  have h := closed 13 (by norm_num)
  have hp : Pv (13 % 8) = 1101111 := by decide +kernel
  rw [hp] at h
  norm_num at h
  omega

theorem rec_all : ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + 10000 * a (n - 4) - 10000 * a (n - 5) := by
  intro n hn
  by_cases h : 14 ≤ n
  · exact rec_big n h
  · interval_cases n <;> norm_num [va4, va5, va6, va7, va8, va9, va10, va11, va12, va13]

theorem gf_main : PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      1 + 10 * X + 90 * X ^ 2 + 1000 * X ^ 3 - 1000 * X ^ 4 + 1000 * X ^ 6 - 10000 * X ^ 7 +
      110000 * X ^ 8 := by
  have hL : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 0 - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1 - PowerSeries.C (R := ℤ) 10000 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4) + PowerSeries.C (R := ℤ) 10000 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 5) := by
    simp only [map_ofNat]
    ring
  have hR : (1 + 10 * X + 90 * X ^ 2 + 1000 * X ^ 3 - 1000 * X ^ 4 + 1000 * X ^ 6 - 10000 * X ^ 7 +
      110000 * X ^ 8 : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 1 * X ^ 0 + PowerSeries.C (R := ℤ) 10 * X ^ 1 + PowerSeries.C (R := ℤ) 90 * X ^ 2 + PowerSeries.C (R := ℤ) 1000 * X ^ 3 - PowerSeries.C (R := ℤ) 1000 * X ^ 4 + PowerSeries.C (R := ℤ) 1000 * X ^ 6 - PowerSeries.C (R := ℤ) 10000 * X ^ 7 + PowerSeries.C (R := ℤ) 110000 * X ^ 8 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hr := rec_all (m + 9) (by omega)
    have c0 : m + 9 ≠ 0 := by omega
    have c1 : m + 9 ≠ 1 := by omega
    have c2 : m + 9 ≠ 2 := by omega
    have c3 : m + 9 ≠ 3 := by omega
    have c4 : m + 9 ≠ 4 := by omega
    have c5 : m + 9 ≠ 5 := by omega
    have c6 : m + 9 ≠ 6 := by omega
    have c7 : m + 9 ≠ 7 := by omega
    have c8 : m + 9 ≠ 8 := by omega
    have d0 : 0 ≤ m + 9 := by omega
    have d1 : 1 ≤ m + 9 := by omega
    have d2 : 2 ≤ m + 9 := by omega
    have d4 : 4 ≤ m + 9 := by omega
    have d5 : 5 ≤ m + 9 := by omega
    have d6 : 6 ≤ m + 9 := by omega
    simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, d0, d1, d2, d4, d5, d6, ↓reduceIte, Nat.sub_zero,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
    linarith [hr]

end HB39R758a

theorem OMA.solution : type_of% @OMA.S_oeis_a283712_c2.main :=
  ⟨HB39R758a.gf_main, HB39R758a.rec_all⟩

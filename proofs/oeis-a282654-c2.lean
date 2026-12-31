import OMAStatements.S_oeis_a282654_c2

-- Proof by chalu72, adapted from commit 0f8c1de4f1 on a282654-corrected.
import Mathlib

/-!
OEIS A282654 (x-axis of the 2D Rule 491): the recurrence for n > 11 and the g.f.

Exact closed form of the whole pattern (stripes of period 12 outside a wake, a texture of period 2 inside it), proved by
induction on the stage; the induction step is a kernel evaluation near the origin and a generated case split elsewhere.
It gives the axis for every stage, hence the digit sums, the recurrence and the generating function.
-/

namespace A282654Corrected
open OMA.S_oeis_a282654_c2 PowerSeries

def p56_stp (c l r d u : Bool) : Bool :=
  Nat.testBit 491 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

/-- Single exceptional cells of the pattern (they are OFF). -/
def p56_Exc (T x y : ℤ) : Prop :=
  (y = 0 ∧ T % 4 = 1 ∧ x - T = -5) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T = -3) ∨ (y = 2 ∧ T % 4 = 0 ∧ x = T - 10) ∨ (x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1))

instance (T x y : ℤ) : Decidable (p56_Exc T x y) := by
  delta p56_Exc
  infer_instance

/-- The wake (the region behind the stripes) in the octant `0 ≤ y ≤ x`. -/
def p56_Wake (T x y : ℤ) : Prop :=
  (y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4))

instance (T x y : ℤ) : Decidable (p56_Wake T x y) := by
  delta p56_Wake
  infer_instance

/-- The period-2 texture of the wake. -/
def p56_Tex (T x y : ℤ) : Prop :=
  (y = 0 ∧ (T % 2 = 0 ∨ x % 2 = 0)) ∨ (y = 1 ∧ (T % 2 = 1 ∨ x % 2 = 1)) ∨ (2 ≤ y ∧ x - y = 1 ∧ (y + T) % 2 = 1) ∨ (2 ≤ y ∧ x = y) ∨ (2 ≤ y ∧ 2 ≤ x - y ∧ ((T % 2 = 0 ∧ (x - y) % 4 ≠ 3) ∨ (T % 2 = 1 ∧ (x - y) % 4 ≠ 1)))

instance (T x y : ℤ) : Decidable (p56_Tex T x y) := by
  delta p56_Tex
  infer_instance

/-- The stripes: a function of `T mod 4` and of the distance `T - x - y` from the front. -/
def p56_Str (T x y : ℤ) : Prop :=
  ((T - x - y) < 0 ∧ T % 2 = 1) ∨ (0 ≤ (T - x - y) ∧ ((T % 4 = 0 ∧ ((T - x - y) % 12 ≤ 4 ∨ (T - x - y) % 12 = 8 ∨ (T - x - y) % 12 = 10)) ∨ (T % 4 = 1 ∧ ((T - x - y) = 1 ∨ (2 ≤ (T - x - y) ∧ ((T - x - y) % 12 ≤ 1 ∨ (T - x - y) % 12 = 5 ∨ (T - x - y) % 12 = 7 ∨ 9 ≤ (T - x - y) % 12)))) ∨ (T % 4 = 2 ∧ ((T - x - y) ≤ 1 ∨ (2 ≤ (T - x - y) ∧ ((T - x - y) % 12 = 2 ∨ (T - x - y) % 12 = 4 ∨ (6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10))))) ∨ (T % 4 = 3 ∧ ((T - x - y) % 12 = 1 ∨ (3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7) ∨ (T - x - y) % 12 = 11))))

instance (T x y : ℤ) : Decidable (p56_Str T x y) := by
  delta p56_Str
  infer_instance

/-- The pattern away from the origin (`7 ≤ x`). -/
def p56_FF (T x y : ℤ) : Prop :=
  ¬p56_Exc T x y ∧ ((p56_Wake T x y ∧ p56_Tex T x y) ∨ (¬p56_Wake T x y ∧ p56_Str T x y))

instance (T x y : ℤ) : Decidable (p56_FF T x y) := by
  delta p56_FF
  infer_instance

/-- Four cells near the origin that blink against the texture. -/
def p56_PEc (T x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 3 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 6 ∧ y = 3)

instance (T x y : ℤ) : Decidable (p56_PEc T x y) := by
  delta p56_PEc
  infer_instance

/-- The texture near the origin. -/
def p56_TexW (T x y : ℤ) : Prop :=
  (p56_PEc T x y ∧ T % 2 = 0) ∨ (¬p56_PEc T x y ∧ p56_Tex T x y)

instance (T x y : ℤ) : Decidable (p56_TexW T x y) := by
  delta p56_TexW
  infer_instance

/-- The pattern near the origin (`x ≤ 6`), up to finitely many overrides. -/
def p56_WF (T x y : ℤ) : Prop :=
  ¬p56_Exc T x y ∧ ((p56_Wake T x y ∧ p56_TexW T x y) ∨ (¬p56_Wake T x y ∧ p56_Str T x y))

instance (T x y : ℤ) : Decidable (p56_WF T x y) := by
  delta p56_WF
  infer_instance

/-- Finitely many cells of the early stages where the formula is wrong. -/
def p56_Ov (T x y : ℤ) : Prop :=
  (T = 9 ∧ x = 2 ∧ y = 2) ∨ (T = 15 ∧ x = 2 ∧ y = 2) ∨ (T = 20 ∧ x = 4 ∧ y = 3) ∨ (T = 20 ∧ x = 6 ∧ y = 3) ∨ (T = 21 ∧ x = 3 ∧ y = 3) ∨ (T = 21 ∧ x = 4 ∧ y = 3) ∨ (T = 21 ∧ x = 6 ∧ y = 3) ∨ (T = 22 ∧ x = 4 ∧ y = 3) ∨ (T = 22 ∧ x = 4 ∧ y = 4) ∨ (T = 22 ∧ x = 5 ∧ y = 3) ∨ (T = 22 ∧ x = 6 ∧ y = 3) ∨ (T = 23 ∧ x = 3 ∧ y = 3) ∨ (T = 23 ∧ x = 5 ∧ y = 4) ∨ (T = 24 ∧ x = 5 ∧ y = 4) ∨ (T = 25 ∧ x = 4 ∧ y = 4) ∨ (T = 25 ∧ x = 5 ∧ y = 4) ∨ (T = 25 ∧ x = 5 ∧ y = 5)

instance (T x y : ℤ) : Decidable (p56_Ov T x y) := by
  delta p56_Ov
  infer_instance

def p56_ff (T x y : ℤ) : Bool := decide (p56_FF T x y)

/-- The pattern in the octant `0 ≤ y ≤ x`. -/
def p56_pat (T x y : ℤ) : Bool :=
  if x ≤ 6 then (decide (p56_WF T x y) != decide (p56_Ov T x y)) else p56_ff T x y

theorem p56_ffT (T x y : ℤ) (h : p56_FF T x y) : p56_ff T x y = true := decide_eq_true h

theorem p56_ffF (T x y : ℤ) (h : ¬p56_FF T x y) : p56_ff T x y = false := decide_eq_false h

theorem p56_far (T x y : ℤ) (h : 7 ≤ x) : p56_pat T x y = p56_ff T x y := by
  unfold p56_pat
  rw [if_neg (by omega)]

theorem p56_ovl (T x y : ℤ) (h : 26 ≤ T) : decide (p56_Ov T x y) = false :=
  decide_eq_false (by unfold p56_Ov; omega)

theorem p56_pfT (T x y : ℤ) (h7 : 7 ≤ x) (h : p56_FF T x y) : p56_pat T x y = true := by
  rw [p56_far T x y h7]
  exact decide_eq_true h

theorem p56_pfF (T x y : ℤ) (h7 : 7 ≤ x) (h : ¬p56_FF T x y) : p56_pat T x y = false := by
  rw [p56_far T x y h7]
  exact decide_eq_false h

theorem p56_pwT (T x y : ℤ) (h6 : x ≤ 6) (hT : 26 ≤ T) (h : p56_WF T x y) : p56_pat T x y = true := by
  unfold p56_pat
  rw [if_pos h6, p56_ovl T x y hT, decide_eq_true h]
  rfl

theorem p56_pwF (T x y : ℤ) (h6 : x ≤ 6) (hT : 26 ≤ T) (h : ¬p56_WF T x y) : p56_pat T x y = false := by
  unfold p56_pat
  rw [if_pos h6, p56_ovl T x y hT, decide_eq_false h]
  rfl

theorem p56_j2 {P1 P2 : Prop} {a1 b1 a2 b2 : Bool} (f1 : P1 → a1 = b1) (f2 : P2 → a2 = b2) (h : P1 ∧ P2) :
    a1 = b1 ∧ a2 = b2 :=
  ⟨f1 h.1, f2 h.2⟩

theorem p56_j3 {P1 P2 P3 : Prop} {a1 b1 a2 b2 a3 b3 : Bool} (f1 : P1 → a1 = b1) (f2 : P2 → a2 = b2) (f3 : P3 → a3 = b3) (h : P1 ∧ P2 ∧ P3) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 :=
  ⟨f1 h.1, f2 h.2.1, f3 h.2.2⟩

theorem p56_j4 {P1 P2 P3 P4 : Prop} {a1 b1 a2 b2 a3 b3 a4 b4 : Bool} (f1 : P1 → a1 = b1) (f2 : P2 → a2 = b2) (f3 : P3 → a3 = b3) (f4 : P4 → a4 = b4) (h : P1 ∧ P2 ∧ P3 ∧ P4) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 :=
  ⟨f1 h.1, f2 h.2.1, f3 h.2.2.1, f4 h.2.2.2⟩

theorem p56_j5 {P1 P2 P3 P4 P5 : Prop} {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Bool} (f1 : P1 → a1 = b1) (f2 : P2 → a2 = b2) (f3 : P3 → a3 = b3) (f4 : P4 → a4 = b4) (f5 : P5 → a5 = b5) (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 :=
  ⟨f1 h.1, f2 h.2.1, f3 h.2.2.1, f4 h.2.2.2.1, f5 h.2.2.2.2⟩

theorem p56_j6 {P1 P2 P3 P4 P5 P6 : Prop} {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Bool} (f1 : P1 → a1 = b1) (f2 : P2 → a2 = b2) (f3 : P3 → a3 = b3) (f4 : P4 → a4 = b4) (f5 : P5 → a5 = b5) (f6 : P6 → a6 = b6) (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 :=
  ⟨f1 h.1, f2 h.2.1, f3 h.2.2.1, f4 h.2.2.2.1, f5 h.2.2.2.2.1, f6 h.2.2.2.2.2⟩

theorem p56_K {c l r d u v c' l' r' d' u' v' : Bool} (hc : c = c') (hl : l = l') (hr : r = r') (hd : d = d') (hu : u = u')
    (hv : v = v') (h : p56_stp c' l' r' d' u' = v') : p56_stp c l r d u = v := by
  subst hc hl hr hd hu hv
  exact h

theorem p56_S00000 : p56_stp false false false false false = true := by decide

theorem p56_S00001 : p56_stp false false false false true = false := by decide

theorem p56_S00010 : p56_stp false false false true false = false := by decide

theorem p56_S00011 : p56_stp false false false true true = false := by decide

theorem p56_S00100 : p56_stp false false true false false = false := by decide

theorem p56_S00101 : p56_stp false false true false true = false := by decide

theorem p56_S00110 : p56_stp false false true true false = false := by decide

theorem p56_S00111 : p56_stp false false true true true = true := by decide

theorem p56_S01000 : p56_stp false true false false false = false := by decide

theorem p56_S01001 : p56_stp false true false false true = false := by decide

theorem p56_S01010 : p56_stp false true false true false = false := by decide

theorem p56_S01011 : p56_stp false true false true true = true := by decide

theorem p56_S01100 : p56_stp false true true false false = false := by decide

theorem p56_S01101 : p56_stp false true true false true = true := by decide

theorem p56_S01110 : p56_stp false true true true false = true := by decide

theorem p56_S01111 : p56_stp false true true true true = true := by decide

theorem p56_S10000 : p56_stp true false false false false = true := by decide

theorem p56_S10001 : p56_stp true false false false true = true := by decide

theorem p56_S10010 : p56_stp true false false true false = true := by decide

theorem p56_S10011 : p56_stp true false false true true = true := by decide

theorem p56_S10100 : p56_stp true false true false false = true := by decide

theorem p56_S10101 : p56_stp true false true false true = true := by decide

theorem p56_S10110 : p56_stp true false true true false = true := by decide

theorem p56_S10111 : p56_stp true false true true true = true := by decide

theorem p56_S11000 : p56_stp true true false false false = true := by decide

theorem p56_S11001 : p56_stp true true false false true = true := by decide

theorem p56_S11010 : p56_stp true true false true false = true := by decide

theorem p56_S11011 : p56_stp true true false true true = true := by decide

theorem p56_S11100 : p56_stp true true true false false = true := by decide

theorem p56_S11101 : p56_stp true true true false true = true := by decide

theorem p56_S11110 : p56_stp true true true true false = true := by decide

theorem p56_S11111 : p56_stp true true true true true = false := by decide

/-- The x-axis: at even stages every cell with `0 ≤ e ≤ T` is ON; at odd stages the cell `T - 1` and the
even cells from 2 to `T - 5` (`T ≡ 3 mod 4`) or `T - 7` (`T ≡ 1 mod 4`). -/
def p56_Ax (T e : ℤ) : Prop :=
  T % 2 = 0 ∨ (T % 2 = 1 ∧ (e = T - 1 ∨ (e % 2 = 0 ∧ 2 ≤ e ∧ ((T % 4 = 3 ∧ e ≤ T - 5) ∨ (T % 4 = 1 ∧ e ≤ T - 7)))))

instance (T e : ℤ) : Decidable (p56_Ax T e) := by
  delta p56_Ax
  infer_instance

theorem p56_winO : ∀ t : ℕ, t < 53 →
    p56_stp (p56_pat t (0 : ℤ) (0 : ℤ)) (p56_pat t (1 : ℤ) (0 : ℤ)) (p56_pat t (1 : ℤ) (0 : ℤ)) (p56_pat t (1 : ℤ) (0 : ℤ)) (p56_pat t (1 : ℤ) (0 : ℤ)) = p56_pat ((t : ℤ) + 1) (0 : ℤ) (0 : ℤ) := by
  decide +kernel

theorem p56_winA : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → 0 < x →
    p56_stp (p56_pat t x (0 : ℤ)) (p56_pat t ((x : ℤ) - 1) (0 : ℤ)) (p56_pat t ((x : ℤ) + 1) (0 : ℤ)) (p56_pat t x (1 : ℤ)) (p56_pat t x (1 : ℤ)) = p56_pat ((t : ℤ) + 1) x (0 : ℤ) := by
  decide +kernel

theorem p56_winD : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → 0 < x →
    p56_stp (p56_pat t x x) (p56_pat t x ((x : ℤ) - 1)) (p56_pat t ((x : ℤ) + 1) x) (p56_pat t x ((x : ℤ) - 1)) (p56_pat t ((x : ℤ) + 1) x) = p56_pat ((t : ℤ) + 1) x x := by
  decide +kernel

theorem p56_winI0 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 0) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI1 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 1) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI2 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 2) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI3 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 3) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI4 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 4) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI5 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 5) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI6 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 6) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI7 : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → ((0 < y ∧ y < x) ∧ t / 7 = 7) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  decide +kernel

theorem p56_winI : ∀ t : ℕ, t < 53 → ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → (0 < y ∧ y < x) →
    p56_stp (p56_pat t x y) (p56_pat t ((x : ℤ) - 1) y) (p56_pat t ((x : ℤ) + 1) y) (p56_pat t x ((y : ℤ) - 1)) (p56_pat t x ((y : ℤ) + 1)) = p56_pat ((t : ℤ) + 1) x y := by
  intro t ht x hx y hy h
  rcases (by omega : t / 7 = 0 ∨ t / 7 = 1 ∨ t / 7 = 2 ∨ t / 7 = 3 ∨ t / 7 = 4 ∨ t / 7 = 5 ∨ t / 7 = 6 ∨ t / 7 = 7) with hc | hc | hc | hc | hc | hc | hc | hc
  · exact p56_winI0 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI1 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI2 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI3 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI4 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI5 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI6 t ht x hx y hy ⟨h, hc⟩
  · exact p56_winI7 t ht x hx y hy ⟨h, hc⟩

theorem p56_k0 : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 → y ≤ x →
    p56_pat 0 x y = decide ((x : ℤ) = 0 ∧ (y : ℤ) = 0) := by
  decide +kernel

theorem p56_kax : ∀ t : ℕ, t < 26 → ∀ e : ℕ, e < 7 → 2 ≤ t → e ≤ t →
    p56_pat t e 0 = decide (p56_Ax t e) := by
  decide +kernel

theorem p56_C1 {T x y : ℤ} (h : ¬(x = y) ∧ T % 2 = 0 ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ y = 0 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inr o5), o6, o7⟩)))), (Or.inl ⟨o8, (Or.inl o5)⟩)⟩)⟩)

theorem p56_C2 {T x y : ℤ} (h : ¬(T % 2 = 1) ∧ ¬(x % 2 = 1) ∧ ¬(2 ≤ y) ∧ y ≠ 0 ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o7⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2) (not_or_intro o2 o3)) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))))))))

theorem p56_C3 {T x y : ℤ} (h : ¬(x = y) ∧ y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6 ∧ x % 2 = 0 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inl ⟨o5, o6, o7⟩), (Or.inl ⟨o5, (Or.inr o8)⟩)⟩)⟩)

theorem p56_C4 {T x y : ℤ} (h : ¬(x = y) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ y = 1 ∧ x % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inl ⟨o7, (Or.inr o8)⟩))⟩)⟩)

theorem p56_C5 {T x y : ℤ} (h : ¬(x % 2 = 0) ∧ y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6 := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o5, o6, o7⟩ := h
  have o1 : ¬(T % 2 = 0) := by lia
  have o3 : ¬(y = 1) := by lia
  have o4 : ¬(2 ≤ y) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o1 o2)) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro (Or.inl ⟨o5, o6, o7⟩))))))

theorem p56_C6 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inl o8)⟩)⟩)⟩)⟩)

theorem p56_C7 {T x y : ℤ} (h : y = 0 ∧ T % 4 = 1 ∧ x - T = -5 := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inl ⟨o1, o2, o3⟩))))

theorem p56_C8 {T x y : ℤ} (h : ¬(x - T ≤ -6) ∧ ¬(T % 4 = 3) ∧ ¬(x - y = 1) ∧ ¬(y ≠ 0) ∧ ¬(T % 2 = 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 ≤ 1) ∧ ¬((T - x - y) % 12 = 5) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o9, o10⟩ := h
  have o7 : ¬(T % 4 = 0) := by lia
  have o8 : ¬((T - x - y) = 1) := by lia
  have o11 : ¬((T - x - y) % 12 = 7) := by lia
  have o12 : ¬(9 ≤ (T - x - y) % 12) := by lia
  have o13 : ¬(T % 4 = 2) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) (not_or_intro o4 o5))))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (not_or_intro o11 o12)))))) (not_or_intro (mt (fun h => h.1) o13) (mt (fun h => h.1) o2))))))))))

theorem p56_C9 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬(T % 2 = 1) ∧ ¬(0 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o4, o5, o6⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6))))))

theorem p56_C10 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬(T % 2 = 1) ∧ ¬(0 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.1) o5))))))

theorem p56_C11 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(y ≠ 0) ∧ T % 4 = 1 ∧ (T - x - y) = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o7, o10, o11⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o5 : ¬(x - T ≤ -6) := by lia
  have o6 : ¬(x - y = 1) := by lia
  have o8 : ¬(T % 2 = 0) := by lia
  have o9 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.2) o5) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.1) (not_or_intro o7 o8)))))), (Or.inr ⟨o9, (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C12 {T x y : ℤ} (h : ¬(T % 4 = 3) ∧ ¬(x - y = 1) ∧ ¬(y ≠ 0) ∧ ¬(T % 2 = 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) = 1) ∧ ¬(2 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o8, o9⟩ := h
  have o1 : ¬(x - T ≤ -6) := by lia
  have o7 : ¬(T % 4 = 0) := by lia
  have o10 : ¬(T % 4 = 2) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) (not_or_intro o4 o5))))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.1) o9))) (not_or_intro (mt (fun h => h.1) o10) (mt (fun h => h.1) o2))))))))))

theorem p56_C13 {T x y : ℤ} (h : ¬(T % 4 = 3) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(y ≠ 0) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o6, o7, o9, o10⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o3 : ¬(y = 2) := by lia
  have o5 : ¬(x - T ≤ -6) := by lia
  have o8 : ¬(T % 2 = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.2) o5) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.1) (not_or_intro o7 o8)))))), (Or.inl ⟨o9, o10⟩)⟩)⟩)

theorem p56_C14 {T x y : ℤ} (h : ¬(x = y) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩))⟩)⟩)

theorem p56_C15 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) % 12 ≤ 1) ∧ ¬((T - x - y) % 12 = 5) ∧ ¬((T - x - y) % 12 = 7) ∧ ¬(9 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o7, o8, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o6 : ¬((T - x - y) = 1) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.2) (not_or_intro o6 (mt (fun h => h.2) (not_or_intro o7 (not_or_intro o8 (not_or_intro o9 o10)))))) (not_or_intro (mt (fun h => h.1) o11) (mt (fun h => h.1) o12))))))))))

theorem p56_C16 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ (T - x - y) = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩))⟩)⟩)⟩)

theorem p56_C17 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) = 1) ∧ ¬(2 ≤ (T - x - y)) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.2) (not_or_intro o6 (mt (fun h => h.1) o7))) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9))))))))))

theorem p56_C18 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inl ⟨o6, o7⟩)⟩)⟩)

theorem p56_C19 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inl o9)⟩)))⟩)⟩)⟩)

theorem p56_C20 {T x y : ℤ} (h : ¬(x = y) ∧ y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4 ∧ x % 2 = 0 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inl ⟨o5, o6, o7⟩)), (Or.inl ⟨o5, (Or.inr o8)⟩)⟩)⟩)

theorem p56_C21 {T x y : ℤ} (h : ¬(x % 2 = 0) ∧ y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4 := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o5, o6, o7⟩ := h
  have o1 : ¬(T % 2 = 0) := by lia
  have o3 : ¬(y = 1) := by lia
  have o4 : ¬(2 ≤ y) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o1 o2)) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inl ⟨o5, o6, o7⟩)))))))

theorem p56_C22 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := h
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C23 {T x y : ℤ} (h : y = 0 ∧ T % 4 = 3 ∧ x - T = -3 := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inl ⟨o1, o2, o3⟩)))))

theorem p56_C24 {T x y : ℤ} (h : ¬(T % 4 = 1) ∧ ¬(x - T ≤ -4) ∧ ¬(x - y = 1) ∧ ¬(y ≠ 0) ∧ ¬(T % 2 = 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 = 1) ∧ ¬(3 ≤ (T - x - y) % 12) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o9, o10⟩ := h
  have o7 : ¬(T % 4 = 0) := by lia
  have o8 : ¬(T % 4 = 2) := by lia
  have o11 : ¬((T - x - y) % 12 = 11) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) (not_or_intro o4 o5))))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.1) o10) o11))))))))))))

theorem p56_C25 {T x y : ℤ} (h : ¬(x - T ≤ -4) ∧ ¬(y ≠ 0) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o7, o9, o10, o11⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o6 : ¬(x - y = 1) := by lia
  have o8 : ¬(T % 2 = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.1) (not_or_intro o7 o8)))))), (Or.inr ⟨o9, (Or.inr (Or.inr (Or.inr ⟨o10, (Or.inl o11)⟩)))⟩)⟩)⟩)

theorem p56_C26 {T x y : ℤ} (h : ¬(T % 4 = 1) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(y ≠ 0) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o4, o6, o7, o9, o10⟩ := h
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o5 : ¬(x - T ≤ -4) := by lia
  have o8 : ¬(T % 2 = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.1) (not_or_intro o7 o8)))))), (Or.inl ⟨o9, o10⟩)⟩)⟩)

theorem p56_C27 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬((T - x - y) % 12 = 1) ∧ ¬(3 ≤ (T - x - y) % 12) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o10 : ¬((T - x - y) % 12 = 11) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.2) (not_or_intro o8 (not_or_intro (mt (fun h => h.1) o9) o10))))))))))))

theorem p56_C28 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C29 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬(T % 2 = 1) ∧ ¬(0 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o3, o4, o5, o6⟩ := h
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6))))))

theorem p56_C30 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := h
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C31 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ ¬(T % 2 = 1) ∧ ¬(0 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6))))))

theorem p56_C32 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬(T % 2 = 1) ∧ ¬(0 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6))))))

theorem p56_C33 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o7⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inl ⟨o6, o7⟩)⟩)⟩)

theorem p56_C34 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inl ⟨o8, (Or.inl o9)⟩)⟩)⟩)⟩)

theorem p56_C35 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inl ⟨o8, (Or.inl o9)⟩)⟩)⟩)⟩)

theorem p56_C36 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ (T - x - y) = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o6, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o5 : ¬(x - y = 1) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inl o9)⟩))⟩)⟩)⟩)

theorem p56_C37 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inl o8)⟩)⟩)⟩)⟩)

theorem p56_C38 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o4, o5, o6, o7, o8, o9⟩ := h
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.1) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inl ⟨o8, (Or.inl o9)⟩)⟩)⟩)⟩)

theorem p56_C39 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 ≤ 4) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o7 : ¬((T - x - y) % 12 = 8) := by lia
  have o8 : ¬((T - x - y) % 12 = 10) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o6 (not_or_intro o7 o8))) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o10) (mt (fun h => h.1) o11))))))))))

theorem p56_C40 {T x y : ℤ} (h : ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inl o10)⟩)⟩))⟩)⟩)⟩)

theorem p56_C41 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 ≤ 4) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o7 : ¬((T - x - y) % 12 = 8) := by lia
  have o8 : ¬((T - x - y) % 12 = 10) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o6 (not_or_intro o7 o8))) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o10) (mt (fun h => h.1) o11))))))))))

theorem p56_C42 {T x y : ℤ} (h : ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 5 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o5 : ¬(x - y = 1) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inl o10))⟩)⟩))⟩)⟩)⟩)

theorem p56_C43 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 ≤ 4) ∧ ¬((T - x - y) % 12 = 8) ∧ ¬((T - x - y) % 12 = 10) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o5 (not_or_intro o6 o7))) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10))))))))))

theorem p56_C44 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr (Or.inl o9)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C45 {T x y : ℤ} (h : ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 = 8 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o5 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inl ⟨o8, (Or.inr (Or.inl o9))⟩)⟩)⟩)⟩)

theorem p56_C46 {T x y : ℤ} (h : ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ 9 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr (Or.inr o10)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C47 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 = 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inr (Or.inr o8))⟩)⟩)⟩)⟩)

theorem p56_C48 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ 9 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr (Or.inr o9)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C49 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ x = y := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o5 : y ≠ 0 := by lia
  have o6 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o8, o9⟩))))⟩)⟩)

theorem p56_C50 {T x y : ℤ} (h : x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0 ∧ 2 ≤ y ∧ (y + T) % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨o4, o5, o6⟩)))), (Or.inr (Or.inr (Or.inl ⟨o7, o4, o8⟩)))⟩)⟩)

theorem p56_C51 {T x y : ℤ} (h : ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 0 ∧ y ≠ 0 ∧ x + 4 * y - T ≤ -5 := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : ¬(2 ≤ x - y) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.1) o5)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inl ⟨o6, o7, (Or.inl o8), o9⟩))))))))

theorem p56_C52 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ x = y := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o7, o8⟩))))⟩)⟩)

theorem p56_C53 {T x y : ℤ} (h : x = y ∧ y % 2 = 0 ∧ T = 5 * y + 5 := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr ⟨o1, o2, (Or.inl o3)⟩))))))

theorem p56_C54 {T x y : ℤ} (h : x = y ∧ y % 2 = 0 ∧ T = 5 * y - 1 := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr ⟨o1, o2, (Or.inr o3)⟩))))))

theorem p56_C55 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o5, o6, o7, o8⟩ := h
  have o3 : ¬(x = y) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.1) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C56 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) = 1) ∧ ¬(2 ≤ (T - x - y)) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o4, o5, o7, o8, o10⟩ := h
  have o3 : ¬(y % 2 = 1) := by lia
  have o6 : ¬(T % 4 = 0) := by lia
  have o9 : ¬(T % 4 = 2) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.1) o8))) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10))))))))))

theorem p56_C57 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.1) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C58 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C59 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬(9 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o11, o12, o13⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o7 : ¬((T - x - y) = 1) := by lia
  have o8 : ¬((T - x - y) % 12 ≤ 1) := by lia
  have o9 : ¬((T - x - y) % 12 = 5) := by lia
  have o10 : ¬((T - x - y) % 12 = 7) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.2) (not_or_intro o8 (not_or_intro o9 (not_or_intro o10 o11)))))) (not_or_intro (mt (fun h => h.1) o12) (mt (fun h => h.1) o13))))))))))

theorem p56_C60 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 2 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o5 : ¬(x - y = 1) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inl o10)⟩)⟩)))⟩)⟩)⟩)

theorem p56_C61 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ -5) ∧ ¬(x - y ≠ 1) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o5 : ¬(y % 2 = 1) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.1) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inl o10)⟩)⟩))⟩)⟩)⟩)

theorem p56_C62 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) % 12 ≤ 1) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o8, o12, o13⟩ := h
  have o7 : ¬((T - x - y) = 1) := by lia
  have o9 : ¬((T - x - y) % 12 = 5) := by lia
  have o10 : ¬((T - x - y) % 12 = 7) := by lia
  have o11 : ¬(9 ≤ (T - x - y) % 12) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.2) (not_or_intro o8 (not_or_intro o9 (not_or_intro o10 o11)))))) (not_or_intro (mt (fun h => h.1) o12) (mt (fun h => h.1) o13))))))))))

theorem p56_C63 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inl o9))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C64 {T x y : ℤ} (h : ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr ⟨o10, o11⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C65 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr ⟨o9, o10⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C66 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ 9 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : ¬(y % 2 = 0) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr (Or.inr o10)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C67 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) ≤ 1) ∧ ¬((T - x - y) % 12 = 2) ∧ ¬((T - x - y) % 12 = 4) ∧ ¬(6 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o5, o6, o7, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬((T - x - y) < 0) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.2) (not_or_intro o8 (not_or_intro o9 (mt (fun h => h.1) o10)))))) (mt (fun h => h.1) o11))))))))))

theorem p56_C68 {T x y : ℤ} (h : ¬(y = 1) ∧ ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0 := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : ¬(2 ≤ x - y) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.1) o5)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inl ⟨o6, o7, o8⟩)))))))))

theorem p56_C69 {T x y : ℤ} (h : ¬(y = 2) ∧ x - y = 1 ∧ y % 2 = 0 ∧ x + 4 * y - T ≤ -5 ∧ 2 ≤ y ∧ (y + T) % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o6 : y ≠ 0 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨o4, o5, (Or.inl o6), o7⟩))), (Or.inr (Or.inr (Or.inl ⟨o8, o4, o9⟩)))⟩)⟩)

theorem p56_C70 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(x - y ≠ 1) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o4, o6, o7, o8, o9⟩ := h
  have o3 : ¬(x = y) := by lia
  have o5 : ¬(y % 2 = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.1) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inl o9)⟩)))⟩)⟩)⟩)

theorem p56_C71 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C72 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) ≤ 1) ∧ ¬((T - x - y) % 12 = 2) ∧ ¬(6 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o6, o8, o9, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o5 : ¬((T - x - y) < 0) := by lia
  have o7 : ¬(T % 4 = 1) := by lia
  have o10 : ¬((T - x - y) % 12 = 4) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (mt (fun h => h.1) o11)))))) (mt (fun h => h.1) o12))))))))))

theorem p56_C73 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inr ⟨o8, (Or.inr (Or.inl ⟨o9, o10⟩))⟩)))⟩)⟩)⟩)

theorem p56_C74 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) ≤ 1) ∧ ¬(6 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o6, o7, o8, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o5 : ¬((T - x - y) < 0) := by lia
  have o9 : ¬((T - x - y) % 12 = 2) := by lia
  have o10 : ¬((T - x - y) % 12 = 4) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (mt (fun h => h.1) o11)))))) (mt (fun h => h.1) o12))))))))))

theorem p56_C75 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) ≤ 1) ∧ ¬((T - x - y) % 12 ≤ 10) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o4, o6, o8, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y % 2 = 0) := by lia
  have o5 : ¬((T - x - y) < 0) := by lia
  have o7 : ¬(T % 4 = 1) := by lia
  have o9 : ¬((T - x - y) % 12 = 2) := by lia
  have o10 : ¬((T - x - y) % 12 = 4) := by lia
  have o12 : ¬(T % 4 = 3) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (mt (fun h => h.2) o11)))))) (mt (fun h => h.1) o12))))))))))

theorem p56_C76 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, o9⟩))⟩)))⟩)⟩)⟩)

theorem p56_C77 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr ⟨o10, o11⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C78 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o5, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  have o11 : (T - x - y) % 12 ≤ 10 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.1) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr ⟨o10, o11⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C79 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬((T - x - y) % 12 ≤ 7) ∧ ¬((T - x - y) % 12 = 11) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o8 : ¬((T - x - y) % 12 = 1) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.2) (not_or_intro o8 (not_or_intro (mt (fun h => h.2) o9) o10))))))))))))

theorem p56_C80 {T x y : ℤ} (h : ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 11 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o5 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inr ⟨o8, (Or.inr (Or.inr o9))⟩)))⟩)⟩)⟩)

theorem p56_C81 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) % 12 = 1) ∧ ¬(3 ≤ (T - x - y) % 12) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o7, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o6 : ¬(T % 4 = 0) := by lia
  have o8 : ¬(T % 4 = 2) := by lia
  have o11 : ¬((T - x - y) % 12 = 11) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.1) o10) o11))))))))))))

theorem p56_C82 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o4, o5, o6, o7, o8⟩ := h
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.1) o5) (mt (fun h => h.2.1) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C83 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) % 12 = 1) ∧ ¬(3 ≤ (T - x - y) % 12) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3, o4, o5, o7, o9, o10⟩ := h
  have o6 : ¬(T % 4 = 0) := by lia
  have o8 : ¬(T % 4 = 2) := by lia
  have o11 : ¬((T - x - y) % 12 = 11) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.1) o10) o11))))))))))))

theorem p56_C84 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inr ⟨o8, (Or.inr (Or.inl ⟨o9, o10⟩))⟩)))⟩)⟩)⟩)

theorem p56_C85 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o5, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.1) o5) (mt (fun h => h.2.1) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inr ⟨o8, (Or.inr (Or.inl ⟨o9, o10⟩))⟩)))⟩)⟩)⟩)

theorem p56_C86 {T x y : ℤ} (h : ¬(y % 2 = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) % 12 ≤ 7) ∧ ¬((T - x - y) % 12 = 11) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o8 : ¬(T % 4 = 2) := by lia
  have o9 : ¬((T - x - y) % 12 = 1) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.2) o10) o11))))))))))))

theorem p56_C87 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ -5) ∧ ¬(y % 2 = 1) ∧ ¬(x - y ≠ 1) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬((T - x - y) % 12 ≤ 7) ∧ ¬((T - x - y) % 12 = 11) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o4, o5, o7, o8, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o6 : ¬(T % 4 = 0) := by lia
  have o9 : ¬((T - x - y) % 12 = 1) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.2.1) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.2) o10) o11))))))))))))

theorem p56_C88 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬(T % 2 = 1) ∧ ¬(0 ≤ (T - x - y)) := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o3, o4, o5, o6⟩ := h
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6))))))

theorem p56_C89 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o3, o5, o6, o7, o8⟩ := h
  have o2 : ¬(T % 4 = 0) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C90 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o3, o4, o5, o6, o7⟩ := h
  have o2 : ¬(T % 4 = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inl ⟨o6, o7⟩)⟩)⟩)

theorem p56_C91 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2 ∧ T % 4 = 0 ∧ x = T - 10) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro o2 o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inl o8)⟩)⟩)⟩)⟩)

theorem p56_C92 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2 ∧ T % 4 = 0 ∧ x = T - 10) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro o2 (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inl o8)⟩)⟩)⟩)⟩)

theorem p56_C93 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) = 1) ∧ ¬(2 ≤ (T - x - y)) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o5, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o4 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.1) o8))) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10))))))))))

theorem p56_C94 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o6 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inl ⟨o8, (Or.inl o9)⟩)⟩)⟩)⟩)

theorem p56_C95 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inl o8)⟩)⟩)⟩)⟩)

theorem p56_C96 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬((T - x - y) % 12 ≤ 1) ∧ ¬((T - x - y) % 12 = 5) ∧ ¬((T - x - y) % 12 = 7) ∧ ¬(9 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o5, o6, o8, o9, o10, o11, o12, o13⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o4 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o7 : ¬((T - x - y) = 1) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.2) (not_or_intro o8 (not_or_intro o9 (not_or_intro o10 o11)))))) (not_or_intro (mt (fun h => h.1) o12) (mt (fun h => h.1) o13))))))))))

theorem p56_C97 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 ≤ 4) ∧ ¬((T - x - y) % 12 = 8) ∧ ¬((T - x - y) % 12 = 10) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o5, o6, o7, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o4 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o6 (not_or_intro o7 o8))) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o10) (mt (fun h => h.1) o11))))))))))

theorem p56_C98 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inl o9)⟩)⟩))⟩)⟩)⟩)

theorem p56_C99 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 5 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inl o9))⟩)⟩))⟩)⟩)⟩)

theorem p56_C100 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr (Or.inl o9)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C101 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 = 8 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inr (Or.inl o8))⟩)⟩)⟩)⟩)

theorem p56_C102 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 = 8 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inr (Or.inl o8))⟩)⟩)⟩)⟩)

theorem p56_C103 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ 9 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr (Or.inr o9)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C104 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 = 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inr (Or.inr o8))⟩)⟩)⟩)⟩)

theorem p56_C105 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 = 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inr (Or.inr o8))⟩)⟩)⟩)⟩)

theorem p56_C106 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ 9 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o6, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o5 : ¬(x + 4 * y - T ≤ 0) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr (Or.inr o10)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C107 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o6 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inl o10)⟩)⟩))⟩)⟩)⟩)

theorem p56_C108 {T x y : ℤ} (h : ¬(x = T - 10) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inl ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C109 {T x y : ℤ} (h : ¬(y = 1) ∧ ¬((x - y) % 4 ≠ 3) ∧ ¬(T % 2 = 1) ∧ y ≠ 0 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o5, o6, o7, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x - y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  have o8 : x - y ≠ 1 := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.1) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o7), o8, o9⟩)))))))))

theorem p56_C110 {T x y : ℤ} (h : y = 2 ∧ T % 4 = 0 ∧ x = T - 10 := by lia) : p56_ff T x y = false := by
  obtain ⟨o1, o2, o3⟩ := h
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inl ⟨o1, o2, o3⟩))))))

theorem p56_C111 {T x y : ℤ} (h : ¬(x = T - 10) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 0 ∧ (T - x - y) % 12 ≤ 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inl ⟨o7, (Or.inl o8)⟩)⟩)⟩)⟩)

theorem p56_C112 {T x y : ℤ} (h : ¬(y = 2) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inl ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C113 {T x y : ℤ} (h : x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 ∧ (x - y) % 4 ≠ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inr ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C114 {T x y : ℤ} (h : ¬(y = 1) ∧ ¬(T % 2 = 0) ∧ ¬((x - y) % 4 ≠ 1) ∧ y ≠ 0 ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x - y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.1) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) o6)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o7), o8, o9⟩)))))))))

theorem p56_C115 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ (T - x - y) = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩))⟩)⟩)⟩)

theorem p56_C116 {T x y : ℤ} (h : ¬(y = 2) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 ∧ (x - y) % 4 ≠ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inr ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C117 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o5, o6, o7, o8⟩ := h
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C118 {T x y : ℤ} (h : ¬(T % 4 = 3) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0 ∧ T % 4 = 1 ∧ x - T = -5) := by lia
  have o3 : ¬(T % 4 = 0) := by lia
  have o5 : ¬(y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro o1 (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro o5 (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2.2) o7))))), (Or.inl ⟨o8, o9⟩)⟩)⟩)

theorem p56_C119 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o4, o5, o6, o7⟩ := h
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inl ⟨o6, o7⟩)⟩)⟩)

theorem p56_C120 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o4, o5, o6, o7⟩ := h
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inl ⟨o6, o7⟩)⟩)⟩)

theorem p56_C121 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o3, o5, o6, o7, o8⟩ := h
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inl ⟨o7, o8⟩)⟩)⟩)

theorem p56_C122 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o3, o4, o5, o6, o7, o8⟩ := h
  have o2 : ¬(T % 4 = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C123 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ (T - x - y) = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o5, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩))⟩)⟩)⟩)

theorem p56_C124 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o6 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inl o9)⟩)))⟩)⟩)⟩)

theorem p56_C125 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 2 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inl o9)⟩)⟩)))⟩)⟩)⟩)

theorem p56_C126 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) ≤ 1) ∧ ¬((T - x - y) % 12 = 2) ∧ ¬((T - x - y) % 12 = 4) ∧ ¬(6 ≤ (T - x - y) % 12) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o6, o7, o8, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o4 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o5 : ¬((T - x - y) < 0) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (mt (fun h => h.1) o11)))))) (mt (fun h => h.1) o12))))))))))

theorem p56_C127 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inl o9)⟩)⟩))⟩)⟩)⟩)

theorem p56_C128 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ 9 ≤ (T - x - y) % 12 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr (Or.inr o9)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C129 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inl o9))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C130 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 5 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inl o9))⟩)⟩))⟩)⟩)⟩)

theorem p56_C131 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr ⟨o9, o10⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C132 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 1 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr (Or.inl o9)))⟩)⟩))⟩)⟩)⟩)

theorem p56_C133 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o6 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o7 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inr ⟨o9, (Or.inr (Or.inr ⟨o10, o11⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C134 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) ≤ 1) ∧ ¬((T - x - y) % 12 ≤ 10) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o4, o6, o7, o8, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o3 : ¬(x + 4 * y - T ≤ 0) := by lia
  have o5 : ¬((T - x - y) < 0) := by lia
  have o9 : ¬((T - x - y) % 12 = 2) := by lia
  have o10 : ¬((T - x - y) % 12 = 4) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (mt (fun h => h.2) o11)))))) (mt (fun h => h.1) o12))))))))))

theorem p56_C135 {T x y : ℤ} (h : ¬(T % 4 = 0) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inl ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C136 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inl o9))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C137 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 2 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inl o9)⟩)⟩)))⟩)⟩)⟩)

theorem p56_C138 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬((T - x - y) ≤ 1) ∧ ¬((T - x - y) % 12 ≤ 10) ∧ ¬(T % 4 = 3) := by lia) : p56_ff T x y = false := by
  obtain ⟨o2, o3, o5, o6, o7, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬((T - x - y) < 0) := by lia
  have o8 : ¬((T - x - y) % 12 = 2) := by lia
  have o9 : ¬((T - x - y) % 12 = 4) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) o3)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.2) (not_or_intro o7 (mt (fun h => h.2) (not_or_intro o8 (not_or_intro o9 (mt (fun h => h.2) o10)))))) (mt (fun h => h.1) o11))))))))))

theorem p56_C139 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o4, o5, o6, o7, o8⟩ := h
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C140 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬((T - x - y) % 12 = 1) ∧ ¬(3 ≤ (T - x - y) % 12) := by lia) : p56_ff T x y = false := by
  obtain ⟨o4, o5, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o3 : ¬(x + 4 * y - T ≤ 0) := by lia
  have o11 : ¬((T - x - y) % 12 = 11) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.1) o10) o11))))))))))))

theorem p56_C141 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 2 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inl o9)⟩)⟩)))⟩)⟩)⟩)

theorem p56_C142 {T x y : ℤ} (h : ¬(y = 0) ∧ ¬(y = 2) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o2, o4, o5, o6, o7, o8⟩ := h
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C143 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, o9⟩))⟩)))⟩)⟩)⟩)

theorem p56_C144 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ (T - x - y) % 12 = 4 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o5, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inl o9))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C145 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x + 4 * y - T ≤ 0) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o3, o5, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o6 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o4) (not_or_intro (mt (fun h => h.2.2) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inr ⟨o8, (Or.inr (Or.inl ⟨o9, o10⟩))⟩)))⟩)⟩)⟩)

theorem p56_C146 {T x y : ℤ} (h : ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ T % 4 = 2 ∧ 2 ≤ (T - x - y) ∧ 6 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 10 := by lia) : p56_ff T x y = true := by
  obtain ⟨o4, o5, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o6 : 0 ≤ (T - x - y) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inl ⟨o7, (Or.inr ⟨o8, (Or.inr (Or.inr ⟨o9, o10⟩))⟩)⟩)))⟩)⟩)⟩)

theorem p56_C147 {T x y : ℤ} (h : ¬(x + 4 * y - T ≤ 0) ∧ ¬((T - x - y) < 0) ∧ ¬(T % 4 = 0) ∧ ¬(T % 4 = 1) ∧ ¬(T % 4 = 2) ∧ ¬((T - x - y) % 12 ≤ 7) ∧ ¬((T - x - y) % 12 = 11) := by lia) : p56_ff T x y = false := by
  obtain ⟨o3, o5, o6, o7, o8, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x + 4 * y - T ≤ -5) := by lia
  have o4 : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o9 : ¬((T - x - y) % 12 = 1) := by lia
  exact p56_ffF T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2.2) o2) (not_or_intro (mt (fun h => h.2.2) o3) (mt (fun h => h.2.2) o4)))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.2) o10) o11))))))))))))

theorem p56_C148 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 11 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inr (Or.inr o8))⟩)))⟩)⟩)⟩)

theorem p56_C149 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, o9⟩))⟩)))⟩)⟩)⟩)

theorem p56_C150 {T x y : ℤ} (h : ¬(x = y) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o3, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C151 {T x y : ℤ} (h : ¬(T % 4 = 1) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ (T - x - y) < 0 ∧ T % 2 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o1, o4, o6, o7, o8, o9⟩ := h
  have o2 : ¬(y = 0 ∧ T % 4 = 3 ∧ x - T = -3) := by lia
  have o3 : ¬(T % 4 = 0) := by lia
  have o5 : ¬(y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro o2 (not_or_intro (mt (fun h => h.2.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro o5 (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2.2) o7))))), (Or.inl ⟨o8, o9⟩)⟩)⟩)

theorem p56_C152 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 1 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inl o8)⟩)))⟩)⟩)⟩)

theorem p56_C153 {T x y : ℤ} (h : ¬(y = 2) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ 3 ≤ (T - x - y) % 12 ∧ (T - x - y) % 12 ≤ 7 := by lia) : p56_ff T x y = true := by
  obtain ⟨o2, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inr (Or.inl ⟨o8, o9⟩))⟩)))⟩)⟩)⟩)

theorem p56_C154 {T x y : ℤ} (h : ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 11 := by lia) : p56_ff T x y = true := by
  obtain ⟨o5, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y ∧ y % 2 = 0 ∧ (T = 5 * y + 5 ∨ T = 5 * y - 1)) := by lia
  have o4 : ¬(x - y = 1) := by lia
  exact p56_ffT T x y  (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) o3))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.2.2) o5))))), (Or.inr ⟨o6, (Or.inr (Or.inr (Or.inr ⟨o7, (Or.inr (Or.inr o8))⟩)))⟩)⟩)⟩)

theorem p56_C155 {T x y : ℤ} (h : 26 ≤ T ∧ T % 2 = 0 ∧ x = 0 ∧ y = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q2, o6, o9, o10⟩ := h
  have q1 : x ≤ 6 := by lia
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(T = 5 * y + 5) := by lia
  have o5 : ¬(T = 5 * y - 1) := by lia
  have o7 : x - y ≠ 1 := by lia
  have o8 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.2.2) (not_or_intro o4 o5))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inr o6), o7, o8⟩)))), (Or.inl ⟨(Or.inl ⟨o9, o10⟩), o6⟩)⟩)⟩)

theorem p56_C156 {T x y : ℤ} (h : 26 ≤ T ∧ x - y = 1 ∧ T % 2 = 0 ∧ y = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q2, o5, o7, o12⟩ := h
  have q1 : x ≤ 6 := by lia
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o6 : y % 2 = 0 := by lia
  have o8 : x + 4 * y - T ≤ -5 := by lia
  have o9 : ¬(x = 0) := by lia
  have o10 : ¬(x = 3) := by lia
  have o11 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨o5, o6, (Or.inr o7), o8⟩))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o10) (not_or_intro (mt (fun h => h.1) o10) (mt (fun h => h.1) o11)))), (Or.inl ⟨o12, (Or.inl o7)⟩)⟩)⟩)⟩)

theorem p56_C157 {T x y : ℤ} (h : 26 ≤ T ∧ ¬(T % 2 = 0) ∧ x = 0 ∧ y = 0 := by lia) : p56_pat T x y = false := by
  obtain ⟨q2, o1, o2, o3⟩ := h
  have q1 : x ≤ 6 := by lia
  have o4 : (y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o1) (mt (fun h => h.1) (not_not_intro (Or.inl ⟨o2, o3⟩))))) (mt (fun h => h.1) (not_not_intro o4)))))

theorem p56_C158 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 3) ∧ ¬(T % 2 = 0) ∧ ¬(x % 2 = 0) ∧ ¬(y = 1) ∧ ¬(2 ≤ y) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o2, o4, o5, o6, o7⟩ := h
  have o1 : ¬(x = 0) := by lia
  have o3 : ¬(x = 6) := by lia
  have o8 : (y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o4 o5)) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.1) o7)))))))) (mt (fun h => h.1) (not_not_intro o8)))))

theorem p56_C159 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ T % 2 = 0 ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ y = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o5, o6, o8, o9, o10, o11⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o7 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inr o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10)))), (Or.inl ⟨o11, (Or.inl o5)⟩)⟩)⟩)⟩)

theorem p56_C160 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 3) ∧ y = 1 ∧ x % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o8, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(y % 2 = 0) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o9 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inr o11)⟩))⟩)⟩)⟩)

theorem p56_C161 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ ¬(x = 6) ∧ y = 0 ∧ x % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o6, o8, o9, o10⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : (y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o7 : ¬(x = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨o5, (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.1) o8)))), (Or.inl ⟨o9, (Or.inr o10)⟩)⟩)⟩)⟩)

theorem p56_C162 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o5, o7, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(y % 2 = 0) := by lia
  have o4 : y ≠ 0 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C163 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ T % 2 = 0 ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 6) ∧ y = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o5, o6, o8, o10, o11⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o7 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o9 : ¬(y = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inr o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.2) o9) (not_or_intro (mt (fun h => h.2) o3) (mt (fun h => h.1) o10)))), (Or.inl ⟨o11, (Or.inl o5)⟩)⟩)⟩)⟩)

theorem p56_C164 {T x y : ℤ} (h : 26 ≤ T ∧ ¬(x = 0) ∧ ¬(T % 2 = 1) ∧ ¬(2 ≤ y) ∧ x - y = 1 ∧ y % 2 = 1 := by lia) : p56_pat T x y = false := by
  obtain ⟨q2, o1, o5, o7, o8, o9⟩ := h
  have q1 : x ≤ 6 := by lia
  have o2 : ¬(x = 3) := by lia
  have o3 : ¬(x = 6) := by lia
  have o4 : ¬(y = 0) := by lia
  have o6 : ¬(x % 2 = 1) := by lia
  have o10 : x + 4 * y - T ≤ 0 := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.2) (not_or_intro o5 o6)) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.1) o7)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inl ⟨o8, o9, o10⟩)))))))))

theorem p56_C165 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(T % 2 = 0) ∧ ¬(x % 2 = 0) ∧ ¬(y = 1) ∧ ¬(2 ≤ y) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o5, o6, o7, o8⟩ := h
  have o1 : ¬(x = 0) := by lia
  have o2 : ¬(y = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = 6) := by lia
  have o9 : (y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2) o2) (not_or_intro (mt (fun h => h.2) o3) (mt (fun h => h.1) o4))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o5 o6)) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o8)))))))) (mt (fun h => h.1) (not_not_intro o9)))))

theorem p56_C166 {T x y : ℤ} (h : 26 ≤ T ∧ x - y = 1 ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q2, o4, o10, o11⟩ := h
  have q1 : x ≤ 6 := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o5 : y % 2 = 1 := by lia
  have o6 : x + 4 * y - T ≤ 0 := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o9 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨o4, o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C167 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = y) ∧ y = 1 ∧ x % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o3, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(y = 3) := by lia
  have o9 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) o8) (not_or_intro (mt (fun h => h.2) o2) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inr o11)⟩))⟩)⟩)⟩)

theorem p56_C168 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = y) ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 6) ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o3, o5, o7, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o8 : ¬(y = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) o8) (not_or_intro (mt (fun h => h.2) o2) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C169 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ ¬(x = 6) ∧ ¬(T % 2 = 1) ∧ ¬(x % 2 = 1) ∧ ¬(2 ≤ y) ∧ y ≠ 0 ∧ x - y ≠ 1 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o1, o3, o5, o6, o7, o8, o9⟩ := h
  have o2 : ¬(x = 3) := by lia
  have o4 : ¬(y = 0) := by lia
  have o10 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.2) (not_or_intro o5 o6)) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.1) o7)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o8), o9, o10⟩)))))))))

theorem p56_C170 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = y) ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o3, o5, o7, o8, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C171 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ T % 2 = 0 ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 3) ∧ y = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o5, o6, o8, o9, o11⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o7 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o10 : ¬(y = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inr o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.2) o10)))), (Or.inl ⟨o11, (Or.inl o5)⟩)⟩)⟩)⟩)

theorem p56_C172 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = y) ∧ ¬(x = 3) ∧ y = 1 ∧ x % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o3, o8, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o9 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inr o11)⟩))⟩)⟩)⟩)

theorem p56_C173 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ y = 0 ∧ x % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o6, o9, o10⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : (y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4)) := by lia
  have o7 : ¬(x = 3) := by lia
  have o8 : ¬(y = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨o5, (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.2) o8)))), (Or.inl ⟨o9, (Or.inr o10)⟩)⟩)⟩)⟩)

theorem p56_C174 {T x y : ℤ} (h : 7 ≤ x ∧ T % 2 = 0 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ y = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o5, o7, o8⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o6 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inr o5), o6, o7⟩)))), (Or.inl ⟨o8, (Or.inl o5)⟩)⟩)⟩)

theorem p56_C175 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ ¬(T % 2 = 1) ∧ ¬(x % 2 = 1) ∧ ¬(2 ≤ y) ∧ y ≠ 0 ∧ x - y ≠ 1 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o1, o5, o6, o7, o8, o9⟩ := h
  have o2 : ¬(x = 3) := by lia
  have o3 : ¬(y = 3) := by lia
  have o4 : ¬(y = 0) := by lia
  have o10 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.2) (not_or_intro o5 o6)) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o7) (mt (fun h => h.1) o7)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o8), o9, o10⟩)))))))))

theorem p56_C176 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(T % 2 = 0) ∧ ¬(x % 2 = 0) ∧ ¬(y = 1) ∧ ¬(2 ≤ y) ∧ ((y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4))) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o1, o2, o3, o4, o5⟩ := h
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o1 o2)) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro o5)))))

theorem p56_C177 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = y) ∧ x - y ≠ 1 ∧ ¬(x = 0) ∧ ¬(x = 3) ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o3, o5, o7, o8, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o9 : ¬(y = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) o9)))), (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C178 {T x y : ℤ} (h : 7 ≤ x ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ y = 1 ∧ x % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inl ⟨o7, (Or.inr o8)⟩))⟩)⟩)

theorem p56_C179 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(x - T = -5) ∧ ((y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6) ∨ (y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4) ∨ (x - y = 1 ∧ y % 2 = 0 ∧ (y ≠ 0 ∨ T % 2 = 0) ∧ x + 4 * y - T ≤ -5) ∨ (x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0) ∨ ((y ≠ 0 ∨ T % 2 = 0) ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4))) ∧ y = 0 ∧ x % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o1, o5, o6, o7⟩ := h
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨o5, (Or.inl ⟨o6, (Or.inr o7)⟩)⟩)⟩)

theorem p56_C180 {T x y : ℤ} (h : 7 ≤ x ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ y = 1 ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inl ⟨o7, (Or.inl o8)⟩))⟩)⟩)

theorem p56_C181 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(T % 2 = 1) ∧ ¬(x % 2 = 1) ∧ ¬(2 ≤ y) ∧ y ≠ 0 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o2, o3, o4, o5, o7⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o6 : x - y ≠ 1 := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2) (not_or_intro o2 o3)) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))))))))

theorem p56_C182 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(T = 5 * y + 5) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ 2 ≤ y ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o3, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x = T - 10) := by lia
  have o4 : ¬(T = 5 * y - 1) := by lia
  have o5 : y ≠ 0 := by lia
  have o6 : x - y ≠ 1 := by lia
  have o7 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o8 : ¬(x = 0) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o11, o12⟩))))⟩)⟩)⟩)

theorem p56_C183 {T x y : ℤ} (h : 26 ≤ T ∧ x = 3 ∧ y = 2 ∧ T % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q2, o8, o9, o10⟩ := h
  have q1 : x ≤ 6 := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x = T - 10) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : x - y = 1 := by lia
  have o5 : y % 2 = 0 := by lia
  have o6 : y ≠ 0 := by lia
  have o7 : x + 4 * y - T ≤ -5 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨o4, o5, (Or.inl o6), o7⟩))), (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨o8, o9⟩))), o10⟩)⟩)⟩)

theorem p56_C184 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(T % 4 = 0) ∧ ¬(T = 5 * y + 5) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ 2 ≤ y ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o3, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(T = 5 * y - 1) := by lia
  have o5 : y ≠ 0 := by lia
  have o6 : x - y ≠ 1 := by lia
  have o7 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o8 : ¬(x = 0) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o11, o12⟩))))⟩)⟩)⟩)

theorem p56_C185 {T x y : ℤ} (h : 26 ≤ T ∧ ¬(T % 2 = 0) ∧ y = 2 ∧ x - y = 1 := by lia) : p56_pat T x y = false := by
  obtain ⟨q2, o1, o3, o4⟩ := h
  have q1 : x ≤ 6 := by lia
  have o2 : x = 3 := by lia
  have o5 : y % 2 = 0 := by lia
  have o6 : y ≠ 0 := by lia
  have o7 : x + 4 * y - T ≤ -5 := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o1) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inl ⟨o2, o3⟩))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inl ⟨o4, o5, (Or.inl o6), o7⟩))))))))

theorem p56_C186 {T x y : ℤ} (h : 26 ≤ T ∧ x = 3 ∧ y = 3 ∧ T % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q2, o7, o8, o9⟩ := h
  have q1 : x ≤ 6 := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(y % 2 = 0) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inl ⟨(Or.inr (Or.inl ⟨o7, o8⟩)), o9⟩)⟩)⟩)

theorem p56_C187 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ x - y = 1 ∧ y % 2 = 1 ∧ ¬(x = 6) ∧ 2 ≤ y ∧ (y + T) % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o4, o5, o9, o10, o11⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o6 : x + 4 * y - T ≤ 0 := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨o4, o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inr (Or.inl ⟨o10, o4, o11⟩)))⟩)⟩)⟩)

theorem p56_C188 {T x y : ℤ} (h : 26 ≤ T ∧ ¬(T % 2 = 0) ∧ x = 3 ∧ y = 3 := by lia) : p56_pat T x y = false := by
  obtain ⟨q2, o1, o2, o3⟩ := h
  have q1 : x ≤ 6 := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o1) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inl ⟨o2, o3⟩)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))))))))

theorem p56_C189 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ ¬(x = 6) ∧ ¬(y = 1) ∧ ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 1 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o1, o3, o5, o6, o9, o10⟩ := h
  have o2 : ¬(x = 3) := by lia
  have o4 : ¬(y = 0) := by lia
  have o7 : ¬(x = y) := by lia
  have o8 : ¬(2 ≤ x - y) := by lia
  have o11 : x + 4 * y - T ≤ 0 := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.2.2) o6) (not_or_intro (mt (fun h => h.2) o7) (mt (fun h => h.2.1) o8)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inl ⟨o9, o10, o11⟩)))))))))

theorem p56_C190 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ 2 ≤ y ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o3, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o4 : ¬(T = 5 * y - 1) := by lia
  have o5 : y ≠ 0 := by lia
  have o6 : x - y ≠ 1 := by lia
  have o7 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o8 : ¬(x = 0) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o11, o12⟩))))⟩)⟩)⟩)

theorem p56_C191 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 3) ∧ ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 0 ∧ y ≠ 0 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o2, o6, o9, o10, o11⟩ := h
  have o1 : ¬(x = 0) := by lia
  have o3 : ¬(x = 6) := by lia
  have o4 : ¬(y = 0) := by lia
  have o5 : ¬(y = 1) := by lia
  have o7 : ¬(x = y) := by lia
  have o8 : ¬(2 ≤ x - y) := by lia
  have o12 : x + 4 * y - T ≤ -5 := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.2.2) o6) (not_or_intro (mt (fun h => h.2) o7) (mt (fun h => h.2.1) o8)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inl ⟨o9, o10, (Or.inl o11), o12⟩))))))))

theorem p56_C192 {T x y : ℤ} (h : x ≤ 6 ∧ x - y = 1 ∧ y % 2 = 0 ∧ x + 4 * y - T ≤ -5 ∧ ¬(x = 3) ∧ 2 ≤ y ∧ (y + T) % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o4, o5, o7, o9, o11, o12⟩ := h
  have q2 : 26 ≤ T := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o6 : y ≠ 0 := by lia
  have o8 : ¬(x = 0) := by lia
  have o10 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨o4, o5, (Or.inl o6), o7⟩))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.1) o10)))), (Or.inr (Or.inr (Or.inl ⟨o11, o4, o12⟩)))⟩)⟩)⟩)

theorem p56_C193 {T x y : ℤ} (h : x ≤ 6 ∧ ¬(y % 2 = 0) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ ¬(x = 3) ∧ 2 ≤ y ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o3, o6, o8, o10, o11⟩ := h
  have q2 : 26 ≤ T := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o7 : ¬(x = 0) := by lia
  have o9 : ¬(x = 6) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o10, o11⟩))))⟩)⟩)⟩)

theorem p56_C194 {T x y : ℤ} (h : x ≤ 6 ∧ x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0 ∧ ¬(y = 3) ∧ 2 ≤ y ∧ (y + T) % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o4, o5, o6, o9, o10, o11⟩ := h
  have q2 : 26 ≤ T := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨o4, o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) o9)))), (Or.inr (Or.inr (Or.inl ⟨o10, o4, o11⟩)))⟩)⟩)⟩)

theorem p56_C195 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ ¬(y = 3) ∧ ¬(y = 1) ∧ ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 1 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o1, o3, o5, o6, o9, o10⟩ := h
  have o2 : ¬(x = 3) := by lia
  have o4 : ¬(y = 0) := by lia
  have o7 : ¬(x = y) := by lia
  have o8 : ¬(2 ≤ x - y) := by lia
  have o11 : x + 4 * y - T ≤ 0 := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.2.2) o6) (not_or_intro (mt (fun h => h.2) o7) (mt (fun h => h.2.1) o8)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inl ⟨o9, o10, o11⟩)))))))))

theorem p56_C196 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 2) ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ ¬(y = 3) ∧ 2 ≤ y ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o3, o4, o7, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o5 : y ≠ 0 := by lia
  have o6 : x - y ≠ 1 := by lia
  have o8 : ¬(x = 0) := by lia
  have o9 : ¬(x = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o9) (not_or_intro (mt (fun h => h.1) o9) (mt (fun h => h.2) o10)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o11, o12⟩))))⟩)⟩)⟩)

theorem p56_C197 {T x y : ℤ} (h : 7 ≤ x ∧ ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 0 ∧ x + 4 * y - T ≤ -5 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o3, o6, o7, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : ¬(2 ≤ x - y) := by lia
  have o8 : y ≠ 0 := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.1) o5)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inl ⟨o6, o7, (Or.inl o8), o9⟩))))))))

theorem p56_C198 {T x y : ℤ} (h : 7 ≤ x ∧ x - y = 1 ∧ y % 2 = 0 ∧ x + 4 * y - T ≤ -5 ∧ (y + T) % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o4, o5, o7, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o6 : y ≠ 0 := by lia
  have o8 : 2 ≤ y := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨o4, o5, (Or.inl o6), o7⟩))), (Or.inr (Or.inr (Or.inl ⟨o8, o4, o9⟩)))⟩)⟩)

theorem p56_C199 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y % 2 = 0) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o3, o6, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o7 : 2 ≤ y := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o7, o8⟩))))⟩)⟩)

theorem p56_C200 {T x y : ℤ} (h : 7 ≤ x ∧ x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0 ∧ (y + T) % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o4, o5, o6, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o7 : 2 ≤ y := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨o4, o5, o6⟩)))), (Or.inr (Or.inr (Or.inl ⟨o7, o4, o8⟩)))⟩)⟩)

theorem p56_C201 {T x y : ℤ} (h : 7 ≤ x ∧ ¬((y + T) % 2 = 1) ∧ x - y = 1 ∧ y % 2 = 1 ∧ x + 4 * y - T ≤ 0 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o3, o6, o7, o8⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : ¬(2 ≤ x - y) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.2) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.1) o5)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inl ⟨o6, o7, o8⟩)))))))))

theorem p56_C202 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(T = 5 * y + 5) ∧ ¬(T = 5 * y - 1) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ x = y := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o3, o4, o7, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o5 : y ≠ 0 := by lia
  have o6 : x - y ≠ 1 := by lia
  have o8 : 2 ≤ y := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.2.2) (not_or_intro o3 o4))))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o5), o6, o7⟩)))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨o8, o9⟩))))⟩)⟩)

theorem p56_C203 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 6) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o9, o10, o11, o12, o13⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x = T - 10) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inl ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C204 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 6) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o13 : (x - y) % 4 ≠ 1 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inr ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C205 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(x = 0) ∧ ¬(x = 3) ∧ ¬(x = 6) ∧ ¬(y = 1) ∧ ¬((x - y) % 4 ≠ 3) ∧ ¬(T % 2 = 1) ∧ y ≠ 0 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, q2, o1, o2, o3, o5, o8, o9, o10, o12⟩ := h
  have o4 : ¬(y = 0) := by lia
  have o6 : ¬(x - y = 1) := by lia
  have o7 : ¬(x = y) := by lia
  have o11 : x - y ≠ 1 := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.2.1) o6) (not_or_intro (mt (fun h => h.2) o7) (mt (fun h => h.2.2) (not_or_intro (mt (fun h => h.2) o8) (mt (fun h => h.1) o9)))))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o10), o11, o12⟩)))))))))

theorem p56_C206 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 2) ∧ ¬(x = 6) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o13 : (x - y) % 4 ≠ 3 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inl ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C207 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 2) ∧ ¬(x = 6) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o13 : (x - y) % 4 ≠ 1 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.1) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inr ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C208 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 3) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o9, o10, o11, o12, o13⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(x = T - 10) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inl ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C209 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 3) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o13 : (x - y) % 4 ≠ 1 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inr ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C210 {T x y : ℤ} (h : 26 ≤ T ∧ x = 6 ∧ y = 3 ∧ T % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q2, o7, o8, o9⟩ := h
  have q1 : x ≤ 6 := by lia
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(y = 2) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr ⟨o7, o8⟩))), o9⟩)⟩)⟩)

theorem p56_C211 {T x y : ℤ} (h : 26 ≤ T ∧ ¬(T % 2 = 0) ∧ x = 6 ∧ y = 3 := by lia) : p56_pat T x y = false := by
  obtain ⟨q2, o1, o2, o3⟩ := h
  have q1 : x ≤ 6 := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  exact p56_pwF T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) o1) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr ⟨o2, o3⟩))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))))))))

theorem p56_C212 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 2) ∧ ¬(y = 3) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o13 : (x - y) % 4 ≠ 3 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inl ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C213 {T x y : ℤ} (h : x ≤ 6 ∧ 26 ≤ T ∧ ¬(y = 2) ∧ ¬(y = 3) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, q2, o2, o9, o10, o11, o12⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  have o6 : x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia
  have o7 : ¬(x = 0) := by lia
  have o8 : ¬(x = 3) := by lia
  have o13 : (x - y) % 4 ≠ 1 := by lia
  exact p56_pwT T x y q1 q2 (by
    delta p56_WF p56_TexW p56_PEc p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o8) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) o9)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o10, o11, (Or.inr ⟨o12, o13⟩)⟩))))⟩)⟩)⟩)

theorem p56_C214 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(x = T - 10) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inl ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C215 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y = 1) ∧ ¬(T % 2 = 0) ∧ ¬((x - y) % 4 ≠ 1) ∧ y ≠ 0 ∧ x - y ≠ 1 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o2, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x - y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.1) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.2) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2) o6)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o7), o8, o9⟩)))))))))

theorem p56_C216 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y = 2) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 0 ∧ (x - y) % 4 ≠ 3 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inl ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C217 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y = 2) ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 ∧ (x - y) % 4 ≠ 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o2, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inr ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C218 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y = 1) ∧ ¬((x - y) % 4 ≠ 3) ∧ ¬(T % 2 = 1) ∧ y ≠ 0 ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o2, o5, o6, o7, o9⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o3 : ¬(x - y = 1) := by lia
  have o4 : ¬(x = y) := by lia
  have o8 : x - y ≠ 1 := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o2) (not_or_intro (mt (fun h => h.2.1) o3) (not_or_intro (mt (fun h => h.2) o4) (mt (fun h => h.2.2) (not_or_intro (mt (fun h => h.2) o5) (mt (fun h => h.1) o6)))))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o7), o8, o9⟩)))))))))

theorem p56_C219 {T x y : ℤ} (h : 7 ≤ x ∧ x + 5 * y ≤ 4 * ((y + T + 1) / 4) ∧ 2 ≤ y ∧ 2 ≤ x - y ∧ T % 2 = 1 ∧ (x - y) % 4 ≠ 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o6, o7, o8, o9, o10⟩ := h
  have o1 : ¬(y = 0) := by lia
  have o2 : ¬(T % 4 = 0) := by lia
  have o3 : ¬(x = y) := by lia
  have o4 : y ≠ 0 := by lia
  have o5 : x - y ≠ 1 := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (mt (fun h => h.1) o3)))), (Or.inl ⟨(Or.inr (Or.inr (Or.inr (Or.inr ⟨(Or.inl o4), o5, o6⟩)))), (Or.inr (Or.inr (Or.inr (Or.inr ⟨o7, o8, (Or.inr ⟨o9, o10⟩)⟩))))⟩)⟩)

theorem p56_C220 {T x y : ℤ} (h : 7 ≤ x ∧ y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6 ∧ x % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o5, o6, o7, o8⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inl ⟨o5, o6, o7⟩), (Or.inl ⟨o5, (Or.inr o8)⟩)⟩)⟩)

theorem p56_C221 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(x % 2 = 0) ∧ y = 0 ∧ T % 4 = 1 ∧ x - T ≤ -6 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o2, o5, o6, o7⟩ := h
  have o1 : ¬(T % 2 = 0) := by lia
  have o3 : ¬(y = 1) := by lia
  have o4 : ¬(2 ≤ y) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o1 o2)) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro (Or.inl ⟨o5, o6, o7⟩))))))

theorem p56_C222 {T x y : ℤ} (h : 7 ≤ x ∧ y = 0 ∧ T % 4 = 1 ∧ x - T = -5 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o1, o2, o3⟩ := h
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inl ⟨o1, o2, o3⟩))))

theorem p56_C223 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(x - T ≤ -6) ∧ ¬(T % 4 = 3) ∧ ¬(y ≠ 0) ∧ ¬(T % 2 = 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 ≤ 1) ∧ ¬((T - x - y) % 12 = 5) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o1, o2, o4, o5, o6, o9, o10⟩ := h
  have o3 : ¬(x - y = 1) := by lia
  have o7 : ¬(T % 4 = 0) := by lia
  have o8 : ¬((T - x - y) = 1) := by lia
  have o11 : ¬((T - x - y) % 12 = 7) := by lia
  have o12 : ¬(9 ≤ (T - x - y) % 12) := by lia
  have o13 : ¬(T % 4 = 2) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) (not_or_intro o4 o5))))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.2) (not_or_intro o9 (not_or_intro o10 (not_or_intro o11 o12)))))) (not_or_intro (mt (fun h => h.1) o13) (mt (fun h => h.1) o2))))))))))

theorem p56_C224 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y ≠ 0) ∧ T % 4 = 1 ∧ (T - x - y) = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o7, o10, o11⟩ := h
  have o1 : ¬(x - T = -5) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o5 : ¬(x - T ≤ -6) := by lia
  have o6 : ¬(x - y = 1) := by lia
  have o8 : ¬(T % 2 = 0) := by lia
  have o9 : 0 ≤ (T - x - y) := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.2) o5) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.1) (not_or_intro o7 o8)))))), (Or.inr ⟨o9, (Or.inr (Or.inl ⟨o10, (Or.inl o11)⟩))⟩)⟩)⟩)

theorem p56_C225 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(T % 4 = 3) ∧ ¬(y ≠ 0) ∧ ¬(T % 2 = 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) = 1) ∧ ¬(2 ≤ (T - x - y)) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o2, o4, o5, o6, o8, o9⟩ := h
  have o1 : ¬(x - T ≤ -6) := by lia
  have o3 : ¬(x - y = 1) := by lia
  have o7 : ¬(T % 4 = 0) := by lia
  have o10 : ¬(T % 4 = 2) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.2) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) (not_or_intro o4 o5))))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.2) (not_or_intro o8 (mt (fun h => h.1) o9))) (not_or_intro (mt (fun h => h.1) o10) (mt (fun h => h.1) o2))))))))))

theorem p56_C226 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(y = 2) ∧ ¬(x = y) ∧ ¬(x - y = 1) ∧ ¬(x + 5 * y ≤ 4 * ((y + T + 1) / 4)) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 2 ∧ (T - x - y) ≤ 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o3, o4, o5, o6, o7, o8, o9⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(T % 4 = 3) := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.1) o2) (not_or_intro (mt (fun h => h.1) o5) (not_or_intro (mt (fun h => h.1) o5) (mt (fun h => h.2.2) o6))))), (Or.inr ⟨o7, (Or.inr (Or.inr (Or.inl ⟨o8, (Or.inl o9)⟩)))⟩)⟩)⟩)

theorem p56_C227 {T x y : ℤ} (h : 7 ≤ x ∧ y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4 ∧ x % 2 = 0 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o5, o6, o7, o8⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inl ⟨(Or.inr (Or.inl ⟨o5, o6, o7⟩)), (Or.inl ⟨o5, (Or.inr o8)⟩)⟩)⟩)

theorem p56_C228 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(x % 2 = 0) ∧ y = 0 ∧ T % 4 = 3 ∧ x - T ≤ -4 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o2, o5, o6, o7⟩ := h
  have o1 : ¬(T % 2 = 0) := by lia
  have o3 : ¬(y = 1) := by lia
  have o4 : ¬(2 ≤ y) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro (mt (fun h => h.2) (not_or_intro o1 o2)) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o4) (not_or_intro (mt (fun h => h.1) o4) (mt (fun h => h.1) o4)))))) (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inl ⟨o5, o6, o7⟩)))))))

theorem p56_C229 {T x y : ℤ} (h : 7 ≤ x ∧ y = 0 ∧ T % 4 = 3 ∧ x - T = -3 := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o1, o2, o3⟩ := h
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.1) (not_not_intro (Or.inr (Or.inl ⟨o1, o2, o3⟩)))))

theorem p56_C230 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(T % 4 = 1) ∧ ¬(x - T ≤ -4) ∧ ¬(y ≠ 0) ∧ ¬(T % 2 = 0) ∧ ¬((T - x - y) < 0) ∧ ¬((T - x - y) % 12 = 1) ∧ ¬(3 ≤ (T - x - y) % 12) := by lia) : p56_pat T x y = false := by
  obtain ⟨q1, o1, o2, o4, o5, o6, o9, o10⟩ := h
  have o3 : ¬(x - y = 1) := by lia
  have o7 : ¬(T % 4 = 0) := by lia
  have o8 : ¬(T % 4 = 2) := by lia
  have o11 : ¬((T - x - y) % 12 = 11) := by lia
  exact p56_pfF T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) (not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) (not_or_intro o4 o5))))))) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.2) (not_or_intro (mt (fun h => h.1) o7) (not_or_intro (mt (fun h => h.1) o1) (not_or_intro (mt (fun h => h.1) o8) (mt (fun h => h.2) (not_or_intro o9 (not_or_intro (mt (fun h => h.1) o10) o11))))))))))))

theorem p56_C231 {T x y : ℤ} (h : 7 ≤ x ∧ ¬(x - T ≤ -4) ∧ ¬(y ≠ 0) ∧ 0 ≤ (T - x - y) ∧ T % 4 = 3 ∧ (T - x - y) % 12 = 1 := by lia) : p56_pat T x y = true := by
  obtain ⟨q1, o5, o7, o9, o10, o11⟩ := h
  have o1 : ¬(T % 4 = 1) := by lia
  have o2 : ¬(x - T = -3) := by lia
  have o3 : ¬(y = 2) := by lia
  have o4 : ¬(x = y) := by lia
  have o6 : ¬(x - y = 1) := by lia
  have o8 : ¬(T % 2 = 0) := by lia
  exact p56_pfT T x y q1 (by
    delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
    exact ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o2) (not_or_intro (mt (fun h => h.1) o3) (mt (fun h => h.1) o4)))), (Or.inr ⟨(not_or_intro (mt (fun h => h.2.1) o1) (not_or_intro (mt (fun h => h.2.2) o5) (not_or_intro (mt (fun h => h.1) o6) (not_or_intro (mt (fun h => h.1) o6) (mt (fun h => h.1) (not_or_intro o7 o8)))))), (Or.inr ⟨o9, (Or.inr (Or.inr (Or.inr ⟨o10, (Or.inl o11)⟩)))⟩)⟩)⟩)

set_option maxHeartbeats 4000000 in
theorem p56_R1 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) :
    p56_stp (p56_ff T x (0 : ℤ)) (p56_ff T (x - 1) (0 : ℤ)) (p56_ff T (x + 1) (0 : ℤ)) (p56_ff T x (1 : ℤ)) (p56_ff T x (1 : ℤ)) = p56_ff (T + 1) x (0 : ℤ) := by
  rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0 ∨ x + 4 * (0 : ℤ) - T = 1 ∨ x + 4 * (0 : ℤ) - T = 2 ∨ 3 ≤ x + 4 * (0 : ℤ) - T) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h3 | h3
    · have e1 := @p56_C2 T x (1 : ℤ) (by lia)
      exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C3 p56_S11100
    · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
      exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C5 p56_S11111
  · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C5 p56_S11111
  · have e1 := @p56_C2 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C3 p56_S11100
  · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C5 p56_S11111
  · have e1 := @p56_C6 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C7 p56_S11111
  · have e1 := @p56_C6 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C8 p56_S11111
  · have e1 := @p56_C6 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C8 p56_S11111
  · have e1 := @p56_C6 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C8 p56_S11111
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C9 e1 e1 p56_C11 p56_S11000
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C9 p56_C1 p56_C9 e1 e1 p56_C12 p56_S01000
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C9 p56_C9 p56_C9 e1 e1 p56_C13 p56_S00000
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C9 p56_C9 p56_C9 e1 e1 p56_C13 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R2 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) :
    p56_stp (p56_ff T x (0 : ℤ)) (p56_ff T (x - 1) (0 : ℤ)) (p56_ff T (x + 1) (0 : ℤ)) (p56_ff T x (1 : ℤ)) (p56_ff T x (1 : ℤ)) = p56_ff (T + 1) x (0 : ℤ) := by
  rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0 ∨ x + 4 * (0 : ℤ) - T = 1 ∨ x + 4 * (0 : ℤ) - T = 2 ∨ 3 ≤ x + 4 * (0 : ℤ) - T) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h3 | h3
    · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
      exact p56_K p56_C3 p56_C5 p56_C5 e1 e1 p56_C1 p56_S10011
    · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
      exact p56_K p56_C5 p56_C3 p56_C3 e1 e1 p56_C1 p56_S01111
  · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
    exact p56_K p56_C3 p56_C5 p56_C5 e1 e1 p56_C1 p56_S10011
  · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
    exact p56_K p56_C5 p56_C3 p56_C7 e1 e1 p56_C1 p56_S01011
  · have e1 := @p56_C15 T x (1 : ℤ) (by lia)
    exact p56_K p56_C7 p56_C5 p56_C8 e1 e1 p56_C1 p56_S00000
  · have e1 := @p56_C15 T x (1 : ℤ) (by lia)
    exact p56_K p56_C8 p56_C7 p56_C8 e1 e1 p56_C1 p56_S00000
  · have e1 := @p56_C15 T x (1 : ℤ) (by lia)
    exact p56_K p56_C8 p56_C8 p56_C8 e1 e1 p56_C1 p56_S00000
  · have e1 := @p56_C16 T x (1 : ℤ) (by lia)
    exact p56_K p56_C8 p56_C8 p56_C11 e1 e1 p56_C1 p56_S00111
  · have e1 := @p56_C17 T x (1 : ℤ) (by lia)
    exact p56_K p56_C11 p56_C8 p56_C12 e1 e1 p56_C1 p56_S10000
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C12 p56_C11 p56_C13 e1 e1 p56_C19 p56_S01111
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C13 p56_C12 p56_C13 e1 e1 p56_C19 p56_S10111
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C13 p56_C13 p56_C13 e1 e1 p56_C9 p56_S11111
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C13 p56_C13 p56_C13 e1 e1 p56_C9 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R3 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) :
    p56_stp (p56_ff T x (0 : ℤ)) (p56_ff T (x - 1) (0 : ℤ)) (p56_ff T (x + 1) (0 : ℤ)) (p56_ff T x (1 : ℤ)) (p56_ff T x (1 : ℤ)) = p56_ff (T + 1) x (0 : ℤ) := by
  rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0 ∨ x + 4 * (0 : ℤ) - T = 1 ∨ x + 4 * (0 : ℤ) - T = 2 ∨ 3 ≤ x + 4 * (0 : ℤ) - T) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h3 | h3
    · have e1 := @p56_C2 T x (1 : ℤ) (by lia)
      exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C20 p56_S11100
    · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
      exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C21 p56_S11111
  · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C21 p56_S11111
  · have e1 := @p56_C2 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C20 p56_S11100
  · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C21 p56_S11111
  · have e1 := @p56_C2 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C20 p56_S11100
  · have e1 := @p56_C4 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C1 e1 e1 p56_C21 p56_S11111
  · have e1 := @p56_C22 T x (1 : ℤ) (by lia)
    exact p56_K p56_C1 p56_C1 p56_C19 e1 e1 p56_C23 p56_S11111
  · have e1 := @p56_C22 T x (1 : ℤ) (by lia)
    exact p56_K p56_C19 p56_C1 p56_C19 e1 e1 p56_C24 p56_S11111
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C19 p56_C19 p56_C9 e1 e1 p56_C25 p56_S11000
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C9 p56_C19 p56_C9 e1 e1 p56_C24 p56_S01000
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C9 p56_C9 p56_C9 e1 e1 p56_C26 p56_S00000
  · have e1 := @p56_C10 T x (1 : ℤ) (by lia)
    exact p56_K p56_C9 p56_C9 p56_C9 e1 e1 p56_C26 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R4 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) :
    p56_stp (p56_ff T x (0 : ℤ)) (p56_ff T (x - 1) (0 : ℤ)) (p56_ff T (x + 1) (0 : ℤ)) (p56_ff T x (1 : ℤ)) (p56_ff T x (1 : ℤ)) = p56_ff (T + 1) x (0 : ℤ) := by
  rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0 ∨ x + 4 * (0 : ℤ) - T = 1 ∨ x + 4 * (0 : ℤ) - T = 2 ∨ 3 ≤ x + 4 * (0 : ℤ) - T) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h3 | h3
    · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
      exact p56_K p56_C20 p56_C21 p56_C21 e1 e1 p56_C1 p56_S10011
    · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
      exact p56_K p56_C21 p56_C20 p56_C20 e1 e1 p56_C1 p56_S01111
  · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
    exact p56_K p56_C20 p56_C21 p56_C21 e1 e1 p56_C1 p56_S10011
  · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
    exact p56_K p56_C21 p56_C20 p56_C20 e1 e1 p56_C1 p56_S01111
  · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
    exact p56_K p56_C20 p56_C21 p56_C21 e1 e1 p56_C1 p56_S10011
  · have e1 := @p56_C14 T x (1 : ℤ) (by lia)
    exact p56_K p56_C21 p56_C20 p56_C23 e1 e1 p56_C1 p56_S01011
  · have e1 := @p56_C27 T x (1 : ℤ) (by lia)
    exact p56_K p56_C23 p56_C21 p56_C24 e1 e1 p56_C1 p56_S00000
  · have e1 := @p56_C28 T x (1 : ℤ) (by lia)
    exact p56_K p56_C24 p56_C23 p56_C25 e1 e1 p56_C1 p56_S00111
  · have e1 := @p56_C27 T x (1 : ℤ) (by lia)
    exact p56_K p56_C25 p56_C24 p56_C24 e1 e1 p56_C1 p56_S10000
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C24 p56_C25 p56_C26 e1 e1 p56_C1 p56_S01111
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C26 p56_C24 p56_C26 e1 e1 p56_C1 p56_S10111
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C26 p56_C26 p56_C26 e1 e1 p56_C9 p56_S11111
  · have e1 := @p56_C18 T x (1 : ℤ) (by lia)
    exact p56_K p56_C26 p56_C26 p56_C26 e1 e1 p56_C9 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_farA (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) :
    p56_stp (p56_ff T x (0 : ℤ)) (p56_ff T (x - 1) (0 : ℤ)) (p56_ff T (x + 1) (0 : ℤ)) (p56_ff T x (1 : ℤ)) (p56_ff T x (1 : ℤ)) = p56_ff (T + 1) x (0 : ℤ) := by
  rcases (by omega : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3) with h1 | h1 | h1 | h1
  · exact p56_R1 T x hT hx0 hx h1
  · exact p56_R2 T x hT hx0 hx h1
  · exact p56_R3 T x hT hx0 hx h1
  · exact p56_R4 T x hT hx0 hx h1

set_option maxHeartbeats 4000000 in
theorem p56_R5 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : 7 ≤ x + 4 * x - T) (h3 : 3 ≤ T - x - x) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : (T - x - x) % 12 = 0 ∨ (T - x - x) % 12 = 2 ∨ (T - x - x) % 12 = 4 ∨ (T - x - x) % 12 = 6 ∨ (T - x - x) % 12 = 8 ∨ (T - x - x) % 12 = 10) with h4 | h4 | h4 | h4 | h4 | h4
  · have e1 := @p56_C35 T x (x - 1) (by lia)
    have e2 := @p56_C39 T (x + 1) x (by lia)
    exact p56_K p56_C34 e1 e2 e1 e2 p56_C40 p56_S11010
  · have e1 := @p56_C38 T x (x - 1) (by lia)
    have e2 := @p56_C35 T (x + 1) x (by lia)
    exact p56_K p56_C37 e1 e2 e1 e2 p56_C15 p56_S11111
  · have e1 := @p56_C41 T x (x - 1) (by lia)
    have e2 := @p56_C38 T (x + 1) x (by lia)
    exact p56_K p56_C34 e1 e2 e1 e2 p56_C42 p56_S10101
  · have e1 := @p56_C39 T x (x - 1) (by lia)
    have e2 := @p56_C41 T (x + 1) x (by lia)
    exact p56_K p56_C43 e1 e2 e1 e2 p56_C44 p56_S00000
  · have e1 := @p56_C41 T x (x - 1) (by lia)
    have e2 := @p56_C39 T (x + 1) x (by lia)
    exact p56_K p56_C45 e1 e2 e1 e2 p56_C46 p56_S10000
  · have e1 := @p56_C39 T x (x - 1) (by lia)
    have e2 := @p56_C41 T (x + 1) x (by lia)
    exact p56_K p56_C47 e1 e2 e1 e2 p56_C48 p56_S10000

set_option maxHeartbeats 4000000 in
theorem p56_R6 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : 7 ≤ x + 4 * x - T) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : T - x - x ≤ -3 ∨ T - x - x = -2 ∨ T - x - x = 0 ∨ T - x - x = 2 ∨ 3 ≤ T - x - x) with h3 | h3 | h3 | h3 | h3
  · have e1 := @p56_C29 T x (x - 1) (by lia)
    have e2 := @p56_C29 T (x + 1) x (by lia)
    exact p56_K p56_C10 e1 e2 e1 e2 p56_C30 p56_S00000
  · have e1 := @p56_C31 T x (x - 1) (by lia)
    have e2 := @p56_C32 T (x + 1) x (by lia)
    exact p56_K p56_C10 e1 e2 e1 e2 p56_C33 p56_S00000
  · have e1 := @p56_C35 T x (x - 1) (by lia)
    have e2 := @p56_C31 T (x + 1) x (by lia)
    exact p56_K p56_C34 e1 e2 e1 e2 p56_C36 p56_S11010
  · have e1 := @p56_C38 T x (x - 1) (by lia)
    have e2 := @p56_C35 T (x + 1) x (by lia)
    exact p56_K p56_C37 e1 e2 e1 e2 p56_C15 p56_S11111
  · exact p56_R5 T x hT hx0 hx h1 h2 h3

set_option maxHeartbeats 4000000 in
theorem p56_R7 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * x - T ≤ 6) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : x + 4 * x - T ≤ -7 ∨ x + 4 * x - T = -6 ∨ x + 4 * x - T = -5 ∨ x + 4 * x - T = -4 ∨ x + 4 * x - T = -3 ∨ x + 4 * x - T = -2 ∨ x + 4 * x - T = -1 ∨ x + 4 * x - T = 0 ∨ x + 4 * x - T = 1 ∨ x + 4 * x - T = 2 ∨ x + 4 * x - T = 3 ∨ x + 4 * x - T = 4 ∨ x + 4 * x - T = 5 ∨ x + 4 * x - T = 6) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h4 | h4
    · have e1 := @p56_C50 T x (x - 1) (by lia)
      have e2 := @p56_C51 T (x + 1) x (by lia)
      exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
    · have e1 := @p56_C51 T x (x - 1) (by lia)
      have e2 := @p56_C50 T (x + 1) x (by lia)
      exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C51 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
  · have e1 := @p56_C51 T x (x - 1) (by lia)
    have e2 := @p56_C50 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C38 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C53 p56_S11111
  · have e1 := @p56_C51 T x (x - 1) (by lia)
    have e2 := @p56_C50 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C39 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
  · have e1 := @p56_C51 T x (x - 1) (by lia)
    have e2 := @p56_C50 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C39 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
  · have e1 := @p56_C38 T x (x - 1) (by lia)
    have e2 := @p56_C35 T (x + 1) x (by lia)
    exact p56_K p56_C37 e1 e2 e1 e2 p56_C15 p56_S11111
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C38 T (x + 1) x (by lia)
    exact p56_K p56_C34 e1 e2 e1 e2 p56_C54 p56_S11111
  · have e1 := @p56_C39 T x (x - 1) (by lia)
    have e2 := @p56_C41 T (x + 1) x (by lia)
    exact p56_K p56_C43 e1 e2 e1 e2 p56_C44 p56_S00000
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C39 T (x + 1) x (by lia)
    exact p56_K p56_C45 e1 e2 e1 e2 p56_C46 p56_S11010
  · have e1 := @p56_C39 T x (x - 1) (by lia)
    have e2 := @p56_C41 T (x + 1) x (by lia)
    exact p56_K p56_C47 e1 e2 e1 e2 p56_C48 p56_S10000
  · have e1 := @p56_C35 T x (x - 1) (by lia)
    have e2 := @p56_C39 T (x + 1) x (by lia)
    exact p56_K p56_C34 e1 e2 e1 e2 p56_C40 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R8 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : 7 ≤ x + 4 * x - T) (h3 : 3 ≤ T - x - x) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : (T - x - x) % 12 = 1 ∨ (T - x - x) % 12 = 3 ∨ (T - x - x) % 12 = 5 ∨ (T - x - x) % 12 = 7 ∨ (T - x - x) % 12 = 9 ∨ (T - x - x) % 12 = 11) with h4 | h4 | h4 | h4 | h4 | h4
  · have e1 := @p56_C59 T x (x - 1) (by lia)
    have e2 := @p56_C61 T (x + 1) x (by lia)
    exact p56_K p56_C40 e1 e2 e1 e2 p56_C60 p56_S10101
  · have e1 := @p56_C62 T x (x - 1) (by lia)
    have e2 := @p56_C59 T (x + 1) x (by lia)
    exact p56_K p56_C15 e1 e2 e1 e2 p56_C63 p56_S00000
  · have e1 := @p56_C59 T x (x - 1) (by lia)
    have e2 := @p56_C62 T (x + 1) x (by lia)
    exact p56_K p56_C42 e1 e2 e1 e2 p56_C64 p56_S10000
  · have e1 := @p56_C62 T x (x - 1) (by lia)
    have e2 := @p56_C59 T (x + 1) x (by lia)
    exact p56_K p56_C44 e1 e2 e1 e2 p56_C65 p56_S10000
  · have e1 := @p56_C66 T x (x - 1) (by lia)
    have e2 := @p56_C62 T (x + 1) x (by lia)
    exact p56_K p56_C46 e1 e2 e1 e2 p56_C64 p56_S11010
  · have e1 := @p56_C61 T x (x - 1) (by lia)
    have e2 := @p56_C66 T (x + 1) x (by lia)
    exact p56_K p56_C48 e1 e2 e1 e2 p56_C67 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R9 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : 7 ≤ x + 4 * x - T) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : T - x - x ≤ -3 ∨ T - x - x = -1 ∨ T - x - x = 1 ∨ 3 ≤ T - x - x) with h3 | h3 | h3 | h3
  · have e1 := @p56_C55 T x (x - 1) (by lia)
    have e2 := @p56_C55 T (x + 1) x (by lia)
    exact p56_K p56_C30 e1 e2 e1 e2 p56_C10 p56_S11111
  · have e1 := @p56_C56 T x (x - 1) (by lia)
    have e2 := @p56_C57 T (x + 1) x (by lia)
    exact p56_K p56_C33 e1 e2 e1 e2 p56_C58 p56_S10101
  · have e1 := @p56_C59 T x (x - 1) (by lia)
    have e2 := @p56_C56 T (x + 1) x (by lia)
    exact p56_K p56_C36 e1 e2 e1 e2 p56_C60 p56_S10000
  · exact p56_R8 T x hT hx0 hx h1 h2 h3

set_option maxHeartbeats 4000000 in
theorem p56_R10 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * x - T ≤ 6) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : x + 4 * x - T ≤ -7 ∨ x + 4 * x - T = -6 ∨ x + 4 * x - T = -5 ∨ x + 4 * x - T = -4 ∨ x + 4 * x - T = -3 ∨ x + 4 * x - T = -2 ∨ x + 4 * x - T = -1 ∨ x + 4 * x - T = 0 ∨ x + 4 * x - T = 1 ∨ x + 4 * x - T = 2 ∨ x + 4 * x - T = 3 ∨ x + 4 * x - T = 4 ∨ x + 4 * x - T = 5 ∨ x + 4 * x - T = 6) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h4 | h4
    · have e1 := @p56_C68 T x (x - 1) (by lia)
      have e2 := @p56_C69 T (x + 1) x (by lia)
      exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S10101
    · have e1 := @p56_C69 T x (x - 1) (by lia)
      have e2 := @p56_C68 T (x + 1) x (by lia)
      exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C69 T x (x - 1) (by lia)
    have e2 := @p56_C68 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C62 T (x + 1) x (by lia)
    exact p56_K p56_C53 e1 e2 e1 e2 p56_C49 p56_S00000
  · have e1 := @p56_C69 T x (x - 1) (by lia)
    have e2 := @p56_C68 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C62 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S10000
  · have e1 := @p56_C69 T x (x - 1) (by lia)
    have e2 := @p56_C68 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C61 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S10101
  · have e1 := @p56_C62 T x (x - 1) (by lia)
    have e2 := @p56_C59 T (x + 1) x (by lia)
    exact p56_K p56_C15 e1 e2 e1 e2 p56_C52 p56_S00000
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C62 T (x + 1) x (by lia)
    exact p56_K p56_C54 e1 e2 e1 e2 p56_C49 p56_S00000
  · have e1 := @p56_C62 T x (x - 1) (by lia)
    have e2 := @p56_C59 T (x + 1) x (by lia)
    exact p56_K p56_C44 e1 e2 e1 e2 p56_C65 p56_S10000
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C62 T (x + 1) x (by lia)
    exact p56_K p56_C46 e1 e2 e1 e2 p56_C64 p56_S10000
  · have e1 := @p56_C61 T x (x - 1) (by lia)
    have e2 := @p56_C66 T (x + 1) x (by lia)
    exact p56_K p56_C48 e1 e2 e1 e2 p56_C67 p56_S11111
  · have e1 := @p56_C59 T x (x - 1) (by lia)
    have e2 := @p56_C61 T (x + 1) x (by lia)
    exact p56_K p56_C40 e1 e2 e1 e2 p56_C60 p56_S10101
  · have e1 := @p56_C62 T x (x - 1) (by lia)
    have e2 := @p56_C59 T (x + 1) x (by lia)
    exact p56_K p56_C15 e1 e2 e1 e2 p56_C63 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R11 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : 7 ≤ x + 4 * x - T) (h3 : 3 ≤ T - x - x) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : (T - x - x) % 12 = 0 ∨ (T - x - x) % 12 = 2 ∨ (T - x - x) % 12 = 4 ∨ (T - x - x) % 12 = 6 ∨ (T - x - x) % 12 = 8 ∨ (T - x - x) % 12 = 10) with h4 | h4 | h4 | h4 | h4 | h4
  · have e1 := @p56_C74 T x (x - 1) (by lia)
    have e2 := @p56_C75 T (x + 1) x (by lia)
    exact p56_K p56_C67 e1 e2 e1 e2 p56_C71 p56_S00000
  · have e1 := @p56_C72 T x (x - 1) (by lia)
    have e2 := @p56_C74 T (x + 1) x (by lia)
    exact p56_K p56_C60 e1 e2 e1 e2 p56_C73 p56_S10000
  · have e1 := @p56_C74 T x (x - 1) (by lia)
    have e2 := @p56_C72 T (x + 1) x (by lia)
    exact p56_K p56_C63 e1 e2 e1 e2 p56_C76 p56_S10000
  · have e1 := @p56_C77 T x (x - 1) (by lia)
    have e2 := @p56_C74 T (x + 1) x (by lia)
    exact p56_K p56_C64 e1 e2 e1 e2 p56_C73 p56_S11010
  · have e1 := @p56_C78 T x (x - 1) (by lia)
    have e2 := @p56_C77 T (x + 1) x (by lia)
    exact p56_K p56_C65 e1 e2 e1 e2 p56_C79 p56_S11111
  · have e1 := @p56_C75 T x (x - 1) (by lia)
    have e2 := @p56_C78 T (x + 1) x (by lia)
    exact p56_K p56_C64 e1 e2 e1 e2 p56_C80 p56_S10101

set_option maxHeartbeats 4000000 in
theorem p56_R12 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : 7 ≤ x + 4 * x - T) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : T - x - x ≤ -3 ∨ T - x - x = -2 ∨ T - x - x = 0 ∨ T - x - x = 2 ∨ 3 ≤ T - x - x) with h3 | h3 | h3 | h3 | h3
  · have e1 := @p56_C29 T x (x - 1) (by lia)
    have e2 := @p56_C29 T (x + 1) x (by lia)
    exact p56_K p56_C10 e1 e2 e1 e2 p56_C30 p56_S00000
  · have e1 := @p56_C32 T x (x - 1) (by lia)
    have e2 := @p56_C31 T (x + 1) x (by lia)
    exact p56_K p56_C10 e1 e2 e1 e2 p56_C30 p56_S00000
  · have e1 := @p56_C70 T x (x - 1) (by lia)
    have e2 := @p56_C32 T (x + 1) x (by lia)
    exact p56_K p56_C58 e1 e2 e1 e2 p56_C71 p56_S11010
  · have e1 := @p56_C72 T x (x - 1) (by lia)
    have e2 := @p56_C70 T (x + 1) x (by lia)
    exact p56_K p56_C60 e1 e2 e1 e2 p56_C73 p56_S10101
  · exact p56_R11 T x hT hx0 hx h1 h2 h3

set_option maxHeartbeats 4000000 in
theorem p56_R13 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * x - T ≤ 6) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : x + 4 * x - T ≤ -7 ∨ x + 4 * x - T = -6 ∨ x + 4 * x - T = -5 ∨ x + 4 * x - T = -4 ∨ x + 4 * x - T = -3 ∨ x + 4 * x - T = -2 ∨ x + 4 * x - T = -1 ∨ x + 4 * x - T = 0 ∨ x + 4 * x - T = 1 ∨ x + 4 * x - T = 2 ∨ x + 4 * x - T = 3 ∨ x + 4 * x - T = 4 ∨ x + 4 * x - T = 5 ∨ x + 4 * x - T = 6) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h4 | h4
    · have e1 := @p56_C50 T x (x - 1) (by lia)
      have e2 := @p56_C51 T (x + 1) x (by lia)
      exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
    · have e1 := @p56_C51 T x (x - 1) (by lia)
      have e2 := @p56_C50 T (x + 1) x (by lia)
      exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C51 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
  · have e1 := @p56_C51 T x (x - 1) (by lia)
    have e2 := @p56_C50 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C78 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C53 p56_S11111
  · have e1 := @p56_C51 T x (x - 1) (by lia)
    have e2 := @p56_C50 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C74 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
  · have e1 := @p56_C51 T x (x - 1) (by lia)
    have e2 := @p56_C50 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S10101
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C74 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S11010
  · have e1 := @p56_C78 T x (x - 1) (by lia)
    have e2 := @p56_C77 T (x + 1) x (by lia)
    exact p56_K p56_C65 e1 e2 e1 e2 p56_C79 p56_S11111
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C78 T (x + 1) x (by lia)
    exact p56_K p56_C64 e1 e2 e1 e2 p56_C54 p56_S11111
  · have e1 := @p56_C74 T x (x - 1) (by lia)
    have e2 := @p56_C75 T (x + 1) x (by lia)
    exact p56_K p56_C67 e1 e2 e1 e2 p56_C71 p56_S00000
  · have e1 := @p56_C50 T x (x - 1) (by lia)
    have e2 := @p56_C74 T (x + 1) x (by lia)
    exact p56_K p56_C60 e1 e2 e1 e2 p56_C73 p56_S11010
  · have e1 := @p56_C74 T x (x - 1) (by lia)
    have e2 := @p56_C72 T (x + 1) x (by lia)
    exact p56_K p56_C63 e1 e2 e1 e2 p56_C76 p56_S10000
  · have e1 := @p56_C77 T x (x - 1) (by lia)
    have e2 := @p56_C74 T (x + 1) x (by lia)
    exact p56_K p56_C64 e1 e2 e1 e2 p56_C73 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R14 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : 7 ≤ x + 4 * x - T) (h3 : 3 ≤ T - x - x) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : (T - x - x) % 12 = 1 ∨ (T - x - x) % 12 = 3 ∨ (T - x - x) % 12 = 5 ∨ (T - x - x) % 12 = 7 ∨ (T - x - x) % 12 = 9 ∨ (T - x - x) % 12 = 11) with h4 | h4 | h4 | h4 | h4 | h4
  · have e1 := @p56_C83 T x (x - 1) (by lia)
    have e2 := @p56_C81 T (x + 1) x (by lia)
    exact p56_K p56_C71 e1 e2 e1 e2 p56_C37 p56_S10000
  · have e1 := @p56_C84 T x (x - 1) (by lia)
    have e2 := @p56_C83 T (x + 1) x (by lia)
    exact p56_K p56_C73 e1 e2 e1 e2 p56_C34 p56_S11010
  · have e1 := @p56_C85 T x (x - 1) (by lia)
    have e2 := @p56_C84 T (x + 1) x (by lia)
    exact p56_K p56_C76 e1 e2 e1 e2 p56_C43 p56_S11111
  · have e1 := @p56_C86 T x (x - 1) (by lia)
    have e2 := @p56_C85 T (x + 1) x (by lia)
    exact p56_K p56_C73 e1 e2 e1 e2 p56_C45 p56_S10101
  · have e1 := @p56_C87 T x (x - 1) (by lia)
    have e2 := @p56_C86 T (x + 1) x (by lia)
    exact p56_K p56_C79 e1 e2 e1 e2 p56_C47 p56_S00000
  · have e1 := @p56_C81 T x (x - 1) (by lia)
    have e2 := @p56_C87 T (x + 1) x (by lia)
    exact p56_K p56_C80 e1 e2 e1 e2 p56_C34 p56_S10000

set_option maxHeartbeats 4000000 in
theorem p56_R15 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : 7 ≤ x + 4 * x - T) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : T - x - x ≤ -3 ∨ T - x - x = -1 ∨ T - x - x = 1 ∨ 3 ≤ T - x - x) with h3 | h3 | h3 | h3
  · have e1 := @p56_C55 T x (x - 1) (by lia)
    have e2 := @p56_C55 T (x + 1) x (by lia)
    exact p56_K p56_C30 e1 e2 e1 e2 p56_C10 p56_S11111
  · have e1 := @p56_C81 T x (x - 1) (by lia)
    have e2 := @p56_C82 T (x + 1) x (by lia)
    exact p56_K p56_C30 e1 e2 e1 e2 p56_C34 p56_S10101
  · have e1 := @p56_C83 T x (x - 1) (by lia)
    have e2 := @p56_C81 T (x + 1) x (by lia)
    exact p56_K p56_C71 e1 e2 e1 e2 p56_C37 p56_S10000
  · exact p56_R14 T x hT hx0 hx h1 h2 h3

set_option maxHeartbeats 4000000 in
theorem p56_R16 (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * x - T ≤ 6) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : x + 4 * x - T ≤ -7 ∨ x + 4 * x - T = -6 ∨ x + 4 * x - T = -5 ∨ x + 4 * x - T = -4 ∨ x + 4 * x - T = -3 ∨ x + 4 * x - T = -2 ∨ x + 4 * x - T = -1 ∨ x + 4 * x - T = 0 ∨ x + 4 * x - T = 1 ∨ x + 4 * x - T = 2 ∨ x + 4 * x - T = 3 ∨ x + 4 * x - T = 4 ∨ x + 4 * x - T = 5 ∨ x + 4 * x - T = 6) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h4 | h4
    · have e1 := @p56_C68 T x (x - 1) (by lia)
      have e2 := @p56_C69 T (x + 1) x (by lia)
      exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S10101
    · have e1 := @p56_C69 T x (x - 1) (by lia)
      have e2 := @p56_C68 T (x + 1) x (by lia)
      exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C69 T x (x - 1) (by lia)
    have e2 := @p56_C68 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C87 T (x + 1) x (by lia)
    exact p56_K p56_C53 e1 e2 e1 e2 p56_C49 p56_S00000
  · have e1 := @p56_C69 T x (x - 1) (by lia)
    have e2 := @p56_C68 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C83 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S10000
  · have e1 := @p56_C69 T x (x - 1) (by lia)
    have e2 := @p56_C68 T (x + 1) x (by lia)
    exact p56_K p56_C52 e1 e2 e1 e2 p56_C52 p56_S11010
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C85 T (x + 1) x (by lia)
    exact p56_K p56_C49 e1 e2 e1 e2 p56_C49 p56_S10101
  · have e1 := @p56_C87 T x (x - 1) (by lia)
    have e2 := @p56_C86 T (x + 1) x (by lia)
    exact p56_K p56_C79 e1 e2 e1 e2 p56_C52 p56_S00000
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C87 T (x + 1) x (by lia)
    exact p56_K p56_C54 e1 e2 e1 e2 p56_C49 p56_S00000
  · have e1 := @p56_C83 T x (x - 1) (by lia)
    have e2 := @p56_C81 T (x + 1) x (by lia)
    exact p56_K p56_C71 e1 e2 e1 e2 p56_C37 p56_S10000
  · have e1 := @p56_C68 T x (x - 1) (by lia)
    have e2 := @p56_C83 T (x + 1) x (by lia)
    exact p56_K p56_C73 e1 e2 e1 e2 p56_C34 p56_S10000
  · have e1 := @p56_C85 T x (x - 1) (by lia)
    have e2 := @p56_C84 T (x + 1) x (by lia)
    exact p56_K p56_C76 e1 e2 e1 e2 p56_C43 p56_S11111
  · have e1 := @p56_C86 T x (x - 1) (by lia)
    have e2 := @p56_C85 T (x + 1) x (by lia)
    exact p56_K p56_C73 e1 e2 e1 e2 p56_C45 p56_S10101
  · have e1 := @p56_C87 T x (x - 1) (by lia)
    have e2 := @p56_C86 T (x + 1) x (by lia)
    exact p56_K p56_C79 e1 e2 e1 e2 p56_C47 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_farD (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hx : 9 ≤ x) :
    p56_stp (p56_ff T x x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) (p56_ff T x (x - 1)) (p56_ff T (x + 1) x) = p56_ff (T + 1) x x := by
  rcases (by omega : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3) with h1 | h1 | h1 | h1
  · rcases (by omega : 7 ≤ x + 4 * x - T ∨ x + 4 * x - T ≤ 6) with h2 | h2
    · exact p56_R6 T x hT hx0 hx h1 h2
    · exact p56_R7 T x hT hx0 hx h1 h2
  · rcases (by omega : 7 ≤ x + 4 * x - T ∨ x + 4 * x - T ≤ 6) with h2 | h2
    · exact p56_R9 T x hT hx0 hx h1 h2
    · exact p56_R10 T x hT hx0 hx h1 h2
  · rcases (by omega : 7 ≤ x + 4 * x - T ∨ x + 4 * x - T ≤ 6) with h2 | h2
    · exact p56_R12 T x hT hx0 hx h1 h2
    · exact p56_R13 T x hT hx0 hx h1 h2
  · rcases (by omega : 7 ≤ x + 4 * x - T ∨ x + 4 * x - T ≤ 6) with h2 | h2
    · exact p56_R15 T x hT hx0 hx h1 h2
    · exact p56_R16 T x hT hx0 hx h1 h2

set_option maxHeartbeats 4000000 in
theorem p56_R17 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : 7 ≤ x + 4 * y - T) (h3 : 3 ≤ T - x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : (T - x - y) % 12 = 0 ∨ (T - x - y) % 12 = 1 ∨ (T - x - y) % 12 = 2 ∨ (T - x - y) % 12 = 3 ∨ (T - x - y) % 12 = 4 ∨ (T - x - y) % 12 = 5 ∨ (T - x - y) % 12 = 6 ∨ (T - x - y) % 12 = 7 ∨ (T - x - y) % 12 = 8 ∨ (T - x - y) % 12 = 9 ∨ (T - x - y) % 12 = 10 ∨ (T - x - y) % 12 = 11) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · exact p56_K p56_C6 p56_C94 p56_C43 p56_C6 p56_C97 p56_C98 p56_S11010
  · exact p56_K p56_C94 p56_C95 p56_C6 p56_C6 p56_C95 p56_C96 p56_S11111
  · exact p56_K p56_C6 p56_C94 p56_C6 p56_C6 p56_C94 p56_C15 p56_S11111
  · exact p56_K p56_C94 p56_C95 p56_C6 p56_C6 p56_C95 p56_C96 p56_S11111
  · exact p56_K p56_C6 p56_C97 p56_C6 p56_C43 p56_C94 p56_C99 p56_S10101
  · exact p56_K p56_C97 p56_C43 p56_C6 p56_C43 p56_C95 p56_C96 p56_S00101
  · exact p56_K p56_C43 p56_C97 p56_C43 p56_C43 p56_C97 p56_C100 p56_S00000
  · exact p56_K p56_C97 p56_C101 p56_C43 p56_C102 p56_C43 p56_C96 p56_S01010
  · exact p56_K p56_C102 p56_C97 p56_C43 p56_C43 p56_C97 p56_C103 p56_S10000
  · exact p56_K p56_C97 p56_C104 p56_C102 p56_C105 p56_C101 p56_C106 p56_S01111
  · exact p56_K p56_C105 p56_C97 p56_C43 p56_C43 p56_C97 p56_C103 p56_S10000
  · exact p56_K p56_C97 p56_C95 p56_C105 p56_C6 p56_C104 p56_C107 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R18 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C108 p56_C14 p56_S01111
    · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C109 p56_C14 p56_S10010
    · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C108 p56_C14 p56_S01111
    · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C108 p56_C14 p56_S10011
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C110 p56_C14 p56_S01110
  · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C43 p56_C14 p56_S10010
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C43 p56_C14 p56_S01110
  · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C43 p56_C14 p56_S10010
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C111 p56_C14 p56_S01111
  · exact p56_K p56_C4 p56_C2 p56_C6 p56_C1 p56_C111 p56_C14 p56_S10111
  · exact p56_K p56_C6 p56_C4 p56_C6 p56_C1 p56_C111 p56_C15 p56_S11111
  · exact p56_K p56_C6 p56_C6 p56_C6 p56_C1 p56_C111 p56_C15 p56_S11111
  · exact p56_K p56_C6 p56_C6 p56_C6 p56_C1 p56_C111 p56_C15 p56_S11111
  · exact p56_K p56_C6 p56_C6 p56_C10 p56_C1 p56_C10 p56_C16 p56_S11010
  · exact p56_K p56_C10 p56_C6 p56_C10 p56_C1 p56_C10 p56_C17 p56_S01010
  · exact p56_K p56_C10 p56_C10 p56_C10 p56_C9 p56_C10 p56_C18 p56_S00000
  · exact p56_K p56_C10 p56_C10 p56_C10 p56_C9 p56_C10 p56_C18 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R19 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C108 p56_C108 p56_C109 p56_C2 p56_C112 p56_C113 p56_S11001
    · exact p56_K p56_C109 p56_C108 p56_C108 p56_C4 p56_C112 p56_C113 p56_S01111
    · exact p56_K p56_C108 p56_C109 p56_C108 p56_C2 p56_C109 p56_C113 p56_S10100
    · exact p56_K p56_C108 p56_C108 p56_C108 p56_C4 p56_C112 p56_C114 p56_S11111
  · exact p56_K p56_C108 p56_C109 p56_C108 p56_C2 p56_C109 p56_C113 p56_S10100
  · exact p56_K p56_C108 p56_C108 p56_C108 p56_C4 p56_C112 p56_C114 p56_S11111
  · exact p56_K p56_C108 p56_C108 p56_C109 p56_C2 p56_C112 p56_C113 p56_S11001
  · exact p56_K p56_C109 p56_C108 p56_C110 p56_C4 p56_C112 p56_C113 p56_S01011
  · exact p56_K p56_C110 p56_C109 p56_C43 p56_C2 p56_C43 p56_C113 p56_S00000
  · exact p56_K p56_C43 p56_C110 p56_C43 p56_C4 p56_C43 p56_C114 p56_S00010
  · exact p56_K p56_C43 p56_C43 p56_C43 p56_C2 p56_C43 p56_C113 p56_S00000
  · exact p56_K p56_C43 p56_C43 p56_C111 p56_C4 p56_C6 p56_C113 p56_S00111
  · exact p56_K p56_C111 p56_C43 p56_C111 p56_C2 p56_C6 p56_C113 p56_S10101
  · exact p56_K p56_C111 p56_C111 p56_C111 p56_C4 p56_C6 p56_C15 p56_S11111
  · exact p56_K p56_C111 p56_C111 p56_C111 p56_C6 p56_C6 p56_C15 p56_S11111
  · exact p56_K p56_C111 p56_C111 p56_C111 p56_C6 p56_C6 p56_C15 p56_S11111
  · exact p56_K p56_C111 p56_C111 p56_C10 p56_C6 p56_C10 p56_C115 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R20 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 3) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C108 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C108 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C108 p56_C109 p56_C116 p56_S10110
  · exact p56_K p56_C109 p56_C112 p56_C112 p56_C108 p56_C112 p56_C116 p56_S01111
  · exact p56_K p56_C112 p56_C109 p56_C112 p56_C108 p56_C109 p56_C116 p56_S10110
  · exact p56_K p56_C112 p56_C112 p56_C112 p56_C108 p56_C112 p56_C114 p56_S11111
  · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C43 p56_C116 p56_S11000
  · exact p56_K p56_C109 p56_C112 p56_C112 p56_C108 p56_C105 p56_C116 p56_S01111
  · exact p56_K p56_C112 p56_C109 p56_C112 p56_C108 p56_C43 p56_C116 p56_S10110
  · exact p56_K p56_C112 p56_C112 p56_C112 p56_C108 p56_C102 p56_C114 p56_S11111
  · exact p56_K p56_C112 p56_C112 p56_C43 p56_C109 p56_C43 p56_C116 p56_S11000
  · exact p56_K p56_C43 p56_C112 p56_C43 p56_C110 p56_C43 p56_C15 p56_S01000
  · exact p56_K p56_C43 p56_C43 p56_C43 p56_C43 p56_C43 p56_C100 p56_S00000
  · exact p56_K p56_C43 p56_C43 p56_C6 p56_C43 p56_C6 p56_C15 p56_S00101
  · exact p56_K p56_C6 p56_C43 p56_C6 p56_C43 p56_C6 p56_C99 p56_S10101
  · exact p56_K p56_C6 p56_C6 p56_C6 p56_C111 p56_C6 p56_C15 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R21 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -10 ∨ x + 4 * y - T = -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
    · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C38 p56_C49 p56_C112 p56_C112 p56_C37 p56_C62 p56_S11111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C34 p56_C68 p56_S11111
  · exact p56_K p56_C39 p56_C49 p56_C43 p56_C112 p56_C43 p56_C62 p56_S01010
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C45 p56_C68 p56_S11111
  · exact p56_K p56_C39 p56_C49 p56_C105 p56_C112 p56_C47 p56_C61 p56_S01111
  · exact p56_K p56_C35 p56_C37 p56_C6 p56_C112 p56_C34 p56_C59 p56_S11111
  · exact p56_K p56_C38 p56_C34 p56_C6 p56_C112 p56_C37 p56_C62 p56_S11111
  · exact p56_K p56_C41 p56_C43 p56_C6 p56_C43 p56_C34 p56_C59 p56_S00101
  · exact p56_K p56_C39 p56_C45 p56_C43 p56_C112 p56_C43 p56_C62 p56_S01010
  · exact p56_K p56_C41 p56_C47 p56_C102 p56_C105 p56_C45 p56_C66 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R22 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
    · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C51 p56_C116 p56_S11000
  · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
  · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C38 p56_C116 p56_S11001
  · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
  · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C39 p56_C116 p56_S11000
  · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
  · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C39 p56_C116 p56_S11000
  · exact p56_K p56_C112 p56_C38 p56_C109 p56_C109 p56_C35 p56_C116 p56_S11001
  · exact p56_K p56_C112 p56_C50 p56_C6 p56_C109 p56_C38 p56_C116 p56_S11101
  · exact p56_K p56_C43 p56_C39 p56_C43 p56_C109 p56_C41 p56_C116 p56_S00000
  · exact p56_K p56_C112 p56_C50 p56_C43 p56_C109 p56_C39 p56_C116 p56_S11000
  · exact p56_K p56_C105 p56_C39 p56_C43 p56_C109 p56_C41 p56_C103 p56_S10000
  · exact p56_K p56_C6 p56_C35 p56_C43 p56_C109 p56_C39 p56_C98 p56_S11000
  · exact p56_K p56_C6 p56_C38 p56_C6 p56_C6 p56_C35 p56_C15 p56_S11111
  · exact p56_K p56_C6 p56_C41 p56_C6 p56_C43 p56_C38 p56_C99 p56_S10101
  · exact p56_K p56_C43 p56_C39 p56_C43 p56_C43 p56_C41 p56_C100 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R23 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) (h5 : x + 4 * y - T ≤ -6) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110

set_option maxHeartbeats 4000000 in
theorem p56_R24 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · exact p56_R23 T x y hT hy hyx hx h1 h2 h3 h4 h5
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C43 p56_C116 p56_S11000
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C6 p56_C116 p56_S10111
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C43 p56_C116 p56_S01110
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C6 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C43 p56_C116 p56_S10110
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C43 p56_C116 p56_S11000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C6 p56_C116 p56_S11001
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C6 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C43 p56_C112 p56_C43 p56_C116 p56_S10010
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C105 p56_C116 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C6 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C6 p56_C109 p56_C6 p56_C116 p56_S11101
    · exact p56_K p56_C43 p56_C112 p56_C43 p56_C112 p56_C43 p56_C114 p56_S01010
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C43 p56_C116 p56_S10110
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C109 p56_C43 p56_C112 p56_C43 p56_C116 p56_S10010
    · exact p56_K p56_C6 p56_C112 p56_C6 p56_C112 p56_C6 p56_C15 p56_S11111
    · exact p56_K p56_C43 p56_C43 p56_C43 p56_C109 p56_C43 p56_C116 p56_S00000
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C102 p56_C114 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C43 p56_C112 p56_C105 p56_C112 p56_C105 p56_C98 p56_S01111
    · exact p56_K p56_C6 p56_C6 p56_C6 p56_C112 p56_C6 p56_C15 p56_S11111
    · exact p56_K p56_C43 p56_C43 p56_C6 p56_C112 p56_C6 p56_C116 p56_S00111
    · exact p56_K p56_C112 p56_C112 p56_C43 p56_C109 p56_C43 p56_C116 p56_S11000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C105 p56_C43 p56_C43 p56_C109 p56_C43 p56_C103 p56_S10000
    · exact p56_K p56_C6 p56_C6 p56_C6 p56_C112 p56_C6 p56_C15 p56_S11111
    · exact p56_K p56_C6 p56_C43 p56_C6 p56_C112 p56_C6 p56_C116 p56_S10111
    · exact p56_K p56_C43 p56_C112 p56_C43 p56_C112 p56_C43 p56_C15 p56_S01010
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C43 p56_C105 p56_C102 p56_C112 p56_C102 p56_C103 p56_S01111
    · exact p56_K p56_C6 p56_C6 p56_C43 p56_C109 p56_C43 p56_C98 p56_S11000
    · exact p56_K p56_C6 p56_C6 p56_C6 p56_C112 p56_C6 p56_C15 p56_S11111
    · exact p56_K p56_C43 p56_C43 p56_C43 p56_C43 p56_C43 p56_C100 p56_S00000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C102 p56_C43 p56_C43 p56_C112 p56_C43 p56_C103 p56_S10010
    · exact p56_K p56_C43 p56_C6 p56_C105 p56_C112 p56_C105 p56_C98 p56_S01111
    · exact p56_K p56_C6 p56_C6 p56_C6 p56_C6 p56_C6 p56_C15 p56_S11111
    · exact p56_K p56_C43 p56_C43 p56_C6 p56_C43 p56_C6 p56_C15 p56_S00101
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C43 p56_C102 p56_C43 p56_C112 p56_C43 p56_C15 p56_S01010
    · exact p56_K p56_C105 p56_C43 p56_C43 p56_C43 p56_C43 p56_C103 p56_S10000
    · exact p56_K p56_C6 p56_C6 p56_C6 p56_C6 p56_C6 p56_C15 p56_S11111
    · exact p56_K p56_C6 p56_C43 p56_C6 p56_C43 p56_C6 p56_C99 p56_S10101
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C43 p56_C43 p56_C43 p56_C43 p56_C43 p56_C100 p56_S00000
    · exact p56_K p56_C43 p56_C105 p56_C102 p56_C105 p56_C102 p56_C103 p56_S01111
    · exact p56_K p56_C6 p56_C6 p56_C43 p56_C6 p56_C43 p56_C98 p56_S11010
    · exact p56_K p56_C6 p56_C6 p56_C6 p56_C6 p56_C6 p56_C15 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R25 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 0) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : 7 ≤ x + 4 * y - T ∨ x + 4 * y - T ≤ 6) with h2 | h2
  · rcases (by omega : T - x - y ≤ -3 ∨ T - x - y = -2 ∨ T - x - y = -1 ∨ T - x - y = 0 ∨ T - x - y = 1 ∨ T - x - y = 2 ∨ 3 ≤ T - x - y) with h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact p56_K p56_C88 p56_C88 p56_C10 p56_C9 p56_C88 p56_C89 p56_S00000
    · exact p56_K p56_C10 p56_C88 p56_C10 p56_C10 p56_C88 p56_C90 p56_S00000
    · exact p56_K p56_C88 p56_C91 p56_C10 p56_C92 p56_C10 p56_C93 p56_S01010
    · exact p56_K p56_C6 p56_C94 p56_C10 p56_C92 p56_C88 p56_C16 p56_S11010
    · exact p56_K p56_C94 p56_C95 p56_C6 p56_C92 p56_C95 p56_C96 p56_S11111
    · exact p56_K p56_C6 p56_C94 p56_C6 p56_C92 p56_C94 p56_C15 p56_S11111
    · exact p56_R17 T x y hT hy hyx hx h1 h2 h3
  · rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ 4 ≤ y) with h3 | h3 | h3 | h3
    · exact p56_R18 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R19 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R20 T x y hT hy hyx hx h1 h2 h3
    · rcases (by omega : x - y = 1 ∨ x - y = 2 ∨ 3 ≤ x - y) with h4 | h4 | h4
      · exact p56_R21 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R22 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R24 T x y hT hy hyx hx h1 h2 h3 h4

set_option maxHeartbeats 4000000 in
theorem p56_R26 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : 7 ≤ x + 4 * y - T) (h3 : 3 ≤ T - x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : (T - x - y) % 12 = 0 ∨ (T - x - y) % 12 = 1 ∨ (T - x - y) % 12 = 2 ∨ (T - x - y) % 12 = 3 ∨ (T - x - y) % 12 = 4 ∨ (T - x - y) % 12 = 5 ∨ (T - x - y) % 12 = 6 ∨ (T - x - y) % 12 = 7 ∨ (T - x - y) % 12 = 8 ∨ (T - x - y) % 12 = 9 ∨ (T - x - y) % 12 = 10 ∨ (T - x - y) % 12 = 11) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · exact p56_K p56_C107 p56_C127 p56_C103 p56_C98 p56_C128 p56_C126 p56_S11111
  · exact p56_K p56_C98 p56_C96 p56_C98 p56_C15 p56_C107 p56_C125 p56_S10101
  · exact p56_K p56_C96 p56_C15 p56_C98 p56_C15 p56_C127 p56_C126 p56_S00101
  · exact p56_K p56_C15 p56_C96 p56_C15 p56_C15 p56_C96 p56_C129 p56_S00000
  · exact p56_K p56_C96 p56_C130 p56_C15 p56_C99 p56_C15 p56_C126 p56_S01010
  · exact p56_K p56_C99 p56_C96 p56_C15 p56_C15 p56_C96 p56_C131 p56_S10000
  · exact p56_K p56_C96 p56_C132 p56_C99 p56_C100 p56_C130 p56_C133 p56_S01111
  · exact p56_K p56_C100 p56_C96 p56_C15 p56_C15 p56_C96 p56_C131 p56_S10000
  · exact p56_K p56_C96 p56_C128 p56_C100 p56_C103 p56_C132 p56_C133 p56_S01111
  · exact p56_K p56_C103 p56_C106 p56_C15 p56_C103 p56_C96 p56_C131 p56_S11010
  · exact p56_K p56_C106 p56_C128 p56_C103 p56_C103 p56_C128 p56_C134 p56_S11111
  · exact p56_K p56_C103 p56_C107 p56_C103 p56_C98 p56_C106 p56_C67 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R27 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C3 p56_C113 p56_C2 p56_S11111
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C5 p56_C113 p56_C4 p56_S11101
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C3 p56_C113 p56_C2 p56_S11111
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C5 p56_C114 p56_C4 p56_S11100
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C5 p56_C114 p56_C4 p56_S11100
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C3 p56_C113 p56_C2 p56_S11111
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C5 p56_C113 p56_C4 p56_S11101
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C3 p56_C113 p56_C2 p56_S11111
  · exact p56_K p56_C14 p56_C14 p56_C15 p56_C5 p56_C15 p56_C4 p56_S11000
  · exact p56_K p56_C15 p56_C14 p56_C15 p56_C7 p56_C15 p56_C2 p56_S01000
  · exact p56_K p56_C15 p56_C15 p56_C15 p56_C8 p56_C15 p56_C4 p56_S00000
  · exact p56_K p56_C15 p56_C15 p56_C16 p56_C8 p56_C115 p56_C2 p56_S00101
  · exact p56_K p56_C16 p56_C15 p56_C17 p56_C8 p56_C17 p56_C4 p56_S10000
  · exact p56_K p56_C17 p56_C16 p56_C18 p56_C11 p56_C90 p56_C22 p56_S01111
  · exact p56_K p56_C18 p56_C17 p56_C18 p56_C12 p56_C90 p56_C22 p56_S10101
  · exact p56_K p56_C18 p56_C18 p56_C18 p56_C13 p56_C90 p56_C10 p56_S11111
  · exact p56_K p56_C18 p56_C18 p56_C18 p56_C13 p56_C90 p56_C10 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R28 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C113 p56_C114 p56_C113 p56_C14 p56_C114 p56_C135 p56_S10110
    · exact p56_K p56_C113 p56_C113 p56_C113 p56_C14 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C113 p56_C113 p56_C114 p56_C14 p56_C116 p56_C135 p56_S11011
    · exact p56_K p56_C114 p56_C113 p56_C113 p56_C14 p56_C116 p56_C135 p56_S01111
  · exact p56_K p56_C114 p56_C113 p56_C113 p56_C14 p56_C116 p56_C135 p56_S01111
  · exact p56_K p56_C113 p56_C114 p56_C113 p56_C14 p56_C114 p56_C135 p56_S10110
  · exact p56_K p56_C113 p56_C113 p56_C113 p56_C14 p56_C116 p56_C109 p56_S11111
  · exact p56_K p56_C113 p56_C113 p56_C114 p56_C14 p56_C15 p56_C135 p56_S11010
  · exact p56_K p56_C114 p56_C113 p56_C113 p56_C14 p56_C100 p56_C135 p56_S01111
  · exact p56_K p56_C113 p56_C114 p56_C113 p56_C14 p56_C15 p56_C135 p56_S10110
  · exact p56_K p56_C113 p56_C113 p56_C113 p56_C14 p56_C99 p56_C109 p56_S11111
  · exact p56_K p56_C113 p56_C113 p56_C15 p56_C14 p56_C15 p56_C135 p56_S11010
  · exact p56_K p56_C15 p56_C113 p56_C15 p56_C14 p56_C15 p56_C67 p56_S01010
  · exact p56_K p56_C15 p56_C15 p56_C15 p56_C15 p56_C15 p56_C136 p56_S00000
  · exact p56_K p56_C15 p56_C15 p56_C115 p56_C15 p56_C16 p56_C67 p56_S00101
  · exact p56_K p56_C115 p56_C15 p56_C17 p56_C15 p56_C17 p56_C137 p56_S10000
  · exact p56_K p56_C17 p56_C115 p56_C90 p56_C16 p56_C18 p56_C122 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R29 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 3) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C113 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C113 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C113 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
  · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
  · exact p56_K p56_C114 p56_C116 p56_C116 p56_C113 p56_C116 p56_C112 p56_S01111
  · exact p56_K p56_C116 p56_C114 p56_C116 p56_C113 p56_C98 p56_C112 p56_S10111
  · exact p56_K p56_C116 p56_C116 p56_C116 p56_C113 p56_C103 p56_C109 p56_S11111
  · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C103 p56_C112 p56_S11001
  · exact p56_K p56_C114 p56_C116 p56_C116 p56_C113 p56_C103 p56_C112 p56_S01111
  · exact p56_K p56_C116 p56_C114 p56_C15 p56_C113 p56_C15 p56_C112 p56_S10010
  · exact p56_K p56_C15 p56_C116 p56_C100 p56_C113 p56_C100 p56_C131 p56_S01111
  · exact p56_K p56_C100 p56_C15 p56_C15 p56_C114 p56_C15 p56_C131 p56_S10000
  · exact p56_K p56_C15 p56_C100 p56_C99 p56_C113 p56_C99 p56_C131 p56_S01111
  · exact p56_K p56_C99 p56_C15 p56_C15 p56_C113 p56_C15 p56_C131 p56_S10010
  · exact p56_K p56_C15 p56_C99 p56_C15 p56_C113 p56_C15 p56_C67 p56_S01010
  · exact p56_K p56_C15 p56_C15 p56_C15 p56_C15 p56_C15 p56_C129 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R30 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -10 ∨ x + 4 * y - T = -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C69 p56_C49 p56_C116 p56_C116 p56_C52 p56_C51 p56_S11111
    · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C49 p56_C50 p56_S01111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C53 p56_C50 p56_S01110
  · exact p56_K p56_C69 p56_C49 p56_C116 p56_C116 p56_C52 p56_C51 p56_S11111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C49 p56_C50 p56_S01111
  · exact p56_K p56_C69 p56_C49 p56_C116 p56_C116 p56_C52 p56_C51 p56_S11111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C49 p56_C50 p56_S01111
  · exact p56_K p56_C62 p56_C53 p56_C116 p56_C116 p56_C15 p56_C51 p56_S00110
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C54 p56_C50 p56_S01110
  · exact p56_K p56_C62 p56_C49 p56_C116 p56_C116 p56_C44 p56_C78 p56_S01111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C46 p56_C50 p56_S01111
  · exact p56_K p56_C61 p56_C49 p56_C103 p56_C116 p56_C48 p56_C74 p56_S11111
  · exact p56_K p56_C59 p56_C15 p56_C98 p56_C116 p56_C40 p56_C50 p56_S00111
  · exact p56_K p56_C62 p56_C54 p56_C15 p56_C116 p56_C15 p56_C74 p56_S00010
  · exact p56_K p56_C59 p56_C44 p56_C99 p56_C116 p56_C42 p56_C77 p56_S01111
  · exact p56_K p56_C62 p56_C46 p56_C100 p56_C116 p56_C44 p56_C78 p56_S01111
  · exact p56_K p56_C66 p56_C48 p56_C103 p56_C103 p56_C46 p56_C75 p56_S11111
  · exact p56_K p56_C61 p56_C40 p56_C103 p56_C98 p56_C48 p56_C74 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R31 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C116 p56_C69 p56_C116 p56_C116 p56_C68 p56_C112 p56_S11110
    · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C69 p56_C112 p56_S10111
  · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C62 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C69 p56_C116 p56_C116 p56_C68 p56_C112 p56_S11110
  · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C62 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C69 p56_C116 p56_C116 p56_C68 p56_C112 p56_S11110
  · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C61 p56_C112 p56_S10111
  · exact p56_K p56_C116 p56_C62 p56_C116 p56_C116 p56_C59 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C68 p56_C15 p56_C116 p56_C62 p56_C112 p56_S10010
  · exact p56_K p56_C116 p56_C62 p56_C116 p56_C116 p56_C59 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C68 p56_C15 p56_C116 p56_C62 p56_C112 p56_S10010
  · exact p56_K p56_C103 p56_C61 p56_C103 p56_C116 p56_C66 p56_C67 p56_S11111
  · exact p56_K p56_C98 p56_C59 p56_C98 p56_C116 p56_C61 p56_C112 p56_S10111
  · exact p56_K p56_C15 p56_C62 p56_C15 p56_C15 p56_C59 p56_C129 p56_S00000
  · exact p56_K p56_C99 p56_C59 p56_C15 p56_C116 p56_C62 p56_C131 p56_S10010
  · exact p56_K p56_C100 p56_C62 p56_C15 p56_C15 p56_C59 p56_C131 p56_S10000
  · exact p56_K p56_C103 p56_C66 p56_C15 p56_C103 p56_C62 p56_C131 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R32 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) (h5 : x + 4 * y - T ≤ -6) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001

set_option maxHeartbeats 4000000 in
theorem p56_R33 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · exact p56_R32 T x y hT hy hyx hx h1 h2 h3 h4 h5
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C15 p56_C112 p56_S11000
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C15 p56_C112 p56_S01110
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C98 p56_C112 p56_S10111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C15 p56_C112 p56_S10110
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C15 p56_C112 p56_S11000
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C103 p56_C109 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C98 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C15 p56_C116 p56_C15 p56_C112 p56_S10010
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C100 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C103 p56_C112 p56_S11001
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C98 p56_C114 p56_C98 p56_C112 p56_S11101
    · exact p56_K p56_C15 p56_C116 p56_C15 p56_C116 p56_C15 p56_C109 p56_S01010
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C15 p56_C112 p56_S10110
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C103 p56_C112 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C98 p56_C116 p56_C103 p56_C116 p56_C103 p56_C67 p56_S11111
    · exact p56_K p56_C15 p56_C15 p56_C15 p56_C114 p56_C15 p56_C112 p56_S00000
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C99 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C15 p56_C116 p56_C15 p56_C112 p56_S10010
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C103 p56_C98 p56_C103 p56_C116 p56_C103 p56_C67 p56_S11111
    · exact p56_K p56_C15 p56_C15 p56_C98 p56_C116 p56_C98 p56_C112 p56_S00111
    · exact p56_K p56_C116 p56_C116 p56_C15 p56_C114 p56_C15 p56_C112 p56_S11000
    · exact p56_K p56_C15 p56_C116 p56_C100 p56_C116 p56_C100 p56_C131 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C103 p56_C103 p56_C103 p56_C116 p56_C103 p56_C138 p56_S11111
    · exact p56_K p56_C98 p56_C15 p56_C98 p56_C116 p56_C98 p56_C112 p56_S10111
    · exact p56_K p56_C15 p56_C116 p56_C15 p56_C116 p56_C15 p56_C67 p56_S01010
    · exact p56_K p56_C100 p56_C15 p56_C15 p56_C114 p56_C15 p56_C131 p56_S10000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C103 p56_C103 p56_C15 p56_C114 p56_C15 p56_C131 p56_S11000
    · exact p56_K p56_C98 p56_C98 p56_C103 p56_C116 p56_C103 p56_C67 p56_S11111
    · exact p56_K p56_C15 p56_C15 p56_C15 p56_C15 p56_C15 p56_C129 p56_S00000
    · exact p56_K p56_C15 p56_C100 p56_C99 p56_C116 p56_C99 p56_C131 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C15 p56_C103 p56_C100 p56_C116 p56_C100 p56_C131 p56_S01111
    · exact p56_K p56_C103 p56_C98 p56_C103 p56_C98 p56_C103 p56_C67 p56_S11111
    · exact p56_K p56_C15 p56_C15 p56_C98 p56_C15 p56_C98 p56_C67 p56_S00101
    · exact p56_K p56_C99 p56_C15 p56_C15 p56_C116 p56_C15 p56_C131 p56_S10010
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C100 p56_C15 p56_C15 p56_C15 p56_C15 p56_C131 p56_S10000
    · exact p56_K p56_C103 p56_C103 p56_C103 p56_C103 p56_C103 p56_C138 p56_S11111
    · exact p56_K p56_C98 p56_C15 p56_C98 p56_C15 p56_C98 p56_C125 p56_S10101
    · exact p56_K p56_C15 p56_C99 p56_C15 p56_C116 p56_C15 p56_C67 p56_S01010
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C15 p56_C100 p56_C99 p56_C100 p56_C99 p56_C131 p56_S01111
    · exact p56_K p56_C103 p56_C103 p56_C15 p56_C103 p56_C15 p56_C131 p56_S11010
    · exact p56_K p56_C98 p56_C98 p56_C103 p56_C98 p56_C103 p56_C67 p56_S11111
    · exact p56_K p56_C15 p56_C15 p56_C15 p56_C15 p56_C15 p56_C129 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R34 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : 7 ≤ x + 4 * y - T ∨ x + 4 * y - T ≤ 6) with h2 | h2
  · rcases (by omega : T - x - y ≤ -3 ∨ T - x - y = -2 ∨ T - x - y = -1 ∨ T - x - y = 0 ∨ T - x - y = 1 ∨ T - x - y = 2 ∨ 3 ≤ T - x - y) with h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact p56_K p56_C89 p56_C117 p56_C90 p56_C118 p56_C117 p56_C88 p56_S11111
    · exact p56_K p56_C89 p56_C119 p56_C90 p56_C90 p56_C120 p56_C88 p56_S11111
    · exact p56_K p56_C90 p56_C93 p56_C90 p56_C17 p56_C121 p56_C122 p56_S10101
    · exact p56_K p56_C93 p56_C123 p56_C18 p56_C115 p56_C120 p56_C124 p56_S01111
    · exact p56_K p56_C16 p56_C96 p56_C17 p56_C15 p56_C93 p56_C125 p56_S10000
    · exact p56_K p56_C96 p56_C15 p56_C16 p56_C15 p56_C123 p56_C126 p56_S00101
    · exact p56_R26 T x y hT hy hyx hx h1 h2 h3
  · rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ 4 ≤ y) with h3 | h3 | h3 | h3
    · exact p56_R27 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R28 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R29 T x y hT hy hyx hx h1 h2 h3
    · rcases (by omega : x - y = 1 ∨ x - y = 2 ∨ 3 ≤ x - y) with h4 | h4 | h4
      · exact p56_R30 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R31 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R33 T x y hT hy hyx hx h1 h2 h3 h4

set_option maxHeartbeats 4000000 in
theorem p56_R35 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : 7 ≤ x + 4 * y - T) (h3 : 3 ≤ T - x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : (T - x - y) % 12 = 0 ∨ (T - x - y) % 12 = 1 ∨ (T - x - y) % 12 = 2 ∨ (T - x - y) % 12 = 3 ∨ (T - x - y) % 12 = 4 ∨ (T - x - y) % 12 = 5 ∨ (T - x - y) % 12 = 6 ∨ (T - x - y) % 12 = 7 ∨ (T - x - y) % 12 = 8 ∨ (T - x - y) % 12 = 9 ∨ (T - x - y) % 12 = 10 ∨ (T - x - y) % 12 = 11) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · exact p56_K p56_C67 p56_C126 p56_C138 p56_C67 p56_C134 p56_C28 p56_S00000
  · exact p56_K p56_C126 p56_C141 p56_C67 p56_C125 p56_C67 p56_C140 p56_S01010
  · exact p56_K p56_C125 p56_C126 p56_C67 p56_C67 p56_C126 p56_C143 p56_S10000
  · exact p56_K p56_C126 p56_C144 p56_C125 p56_C129 p56_C141 p56_C145 p56_S01111
  · exact p56_K p56_C129 p56_C126 p56_C67 p56_C67 p56_C126 p56_C143 p56_S10000
  · exact p56_K p56_C126 p56_C146 p56_C129 p56_C131 p56_C144 p56_C145 p56_S01111
  · exact p56_K p56_C131 p56_C133 p56_C67 p56_C131 p56_C126 p56_C143 p56_S11010
  · exact p56_K p56_C133 p56_C146 p56_C131 p56_C131 p56_C146 p56_C147 p56_S11111
  · exact p56_K p56_C131 p56_C133 p56_C131 p56_C131 p56_C133 p56_C79 p56_S11111
  · exact p56_K p56_C133 p56_C146 p56_C131 p56_C131 p56_C146 p56_C147 p56_S11111
  · exact p56_K p56_C131 p56_C134 p56_C131 p56_C138 p56_C133 p56_C148 p56_S10101
  · exact p56_K p56_C134 p56_C67 p56_C131 p56_C67 p56_C146 p56_C140 p56_S00101

set_option maxHeartbeats 4000000 in
theorem p56_R36 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C135 p56_C14 p56_S01111
    · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C109 p56_C14 p56_S10010
    · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C135 p56_C14 p56_S01111
    · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C135 p56_C14 p56_S10011
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C135 p56_C14 p56_S01111
  · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C109 p56_C14 p56_S10010
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C135 p56_C14 p56_S01111
  · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C67 p56_C14 p56_S10010
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C136 p56_C14 p56_S01111
  · exact p56_K p56_C4 p56_C2 p56_C2 p56_C1 p56_C67 p56_C14 p56_S10010
  · exact p56_K p56_C2 p56_C4 p56_C4 p56_C1 p56_C137 p56_C14 p56_S01111
  · exact p56_K p56_C4 p56_C2 p56_C22 p56_C1 p56_C122 p56_C14 p56_S10111
  · exact p56_K p56_C22 p56_C4 p56_C22 p56_C1 p56_C122 p56_C27 p56_S11111
  · exact p56_K p56_C22 p56_C22 p56_C10 p56_C19 p56_C10 p56_C28 p56_S11010
  · exact p56_K p56_C10 p56_C22 p56_C10 p56_C19 p56_C10 p56_C27 p56_S01010
  · exact p56_K p56_C10 p56_C10 p56_C10 p56_C9 p56_C10 p56_C18 p56_S00000
  · exact p56_K p56_C10 p56_C10 p56_C10 p56_C9 p56_C10 p56_C18 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R37 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C135 p56_C135 p56_C109 p56_C2 p56_C112 p56_C113 p56_S11001
    · exact p56_K p56_C109 p56_C135 p56_C135 p56_C4 p56_C112 p56_C113 p56_S01111
    · exact p56_K p56_C135 p56_C109 p56_C135 p56_C2 p56_C109 p56_C113 p56_S10100
    · exact p56_K p56_C135 p56_C135 p56_C135 p56_C4 p56_C112 p56_C114 p56_S11111
  · exact p56_K p56_C135 p56_C135 p56_C109 p56_C2 p56_C112 p56_C113 p56_S11001
  · exact p56_K p56_C109 p56_C135 p56_C135 p56_C4 p56_C112 p56_C113 p56_S01111
  · exact p56_K p56_C135 p56_C109 p56_C135 p56_C2 p56_C131 p56_C113 p56_S10101
  · exact p56_K p56_C135 p56_C135 p56_C135 p56_C4 p56_C131 p56_C114 p56_S11111
  · exact p56_K p56_C135 p56_C135 p56_C109 p56_C2 p56_C131 p56_C113 p56_S11001
  · exact p56_K p56_C109 p56_C135 p56_C135 p56_C4 p56_C131 p56_C113 p56_S01111
  · exact p56_K p56_C135 p56_C109 p56_C67 p56_C2 p56_C67 p56_C113 p56_S10000
  · exact p56_K p56_C67 p56_C135 p56_C136 p56_C4 p56_C129 p56_C149 p56_S01111
  · exact p56_K p56_C136 p56_C67 p56_C67 p56_C2 p56_C67 p56_C149 p56_S10000
  · exact p56_K p56_C67 p56_C136 p56_C137 p56_C4 p56_C125 p56_C149 p56_S01111
  · exact p56_K p56_C137 p56_C67 p56_C122 p56_C2 p56_C22 p56_C149 p56_S10101
  · exact p56_K p56_C122 p56_C137 p56_C122 p56_C4 p56_C22 p56_C27 p56_S11111
  · exact p56_K p56_C122 p56_C122 p56_C10 p56_C22 p56_C10 p56_C150 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R38 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 3) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C135 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C135 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C135 p56_C109 p56_C116 p56_S10110
  · exact p56_K p56_C112 p56_C112 p56_C112 p56_C135 p56_C112 p56_C114 p56_S11111
  · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C67 p56_C116 p56_S11000
  · exact p56_K p56_C109 p56_C112 p56_C112 p56_C135 p56_C67 p56_C116 p56_S01110
  · exact p56_K p56_C112 p56_C109 p56_C112 p56_C135 p56_C138 p56_C116 p56_S10110
  · exact p56_K p56_C112 p56_C112 p56_C112 p56_C135 p56_C131 p56_C114 p56_S11111
  · exact p56_K p56_C112 p56_C112 p56_C131 p56_C109 p56_C131 p56_C116 p56_S11101
  · exact p56_K p56_C131 p56_C112 p56_C131 p56_C135 p56_C131 p56_C79 p56_S11111
  · exact p56_K p56_C131 p56_C131 p56_C131 p56_C135 p56_C131 p56_C79 p56_S11111
  · exact p56_K p56_C131 p56_C131 p56_C131 p56_C135 p56_C131 p56_C79 p56_S11111
  · exact p56_K p56_C131 p56_C131 p56_C67 p56_C109 p56_C67 p56_C143 p56_S11000
  · exact p56_K p56_C67 p56_C131 p56_C129 p56_C135 p56_C129 p56_C143 p56_S01111
  · exact p56_K p56_C129 p56_C67 p56_C67 p56_C67 p56_C67 p56_C143 p56_S10000
  · exact p56_K p56_C67 p56_C129 p56_C125 p56_C136 p56_C125 p56_C143 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R39 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -10 ∨ x + 4 * y - T = -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
    · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C51 p56_C49 p56_C112 p56_C112 p56_C52 p56_C69 p56_S01111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C49 p56_C68 p56_S11111
  · exact p56_K p56_C78 p56_C49 p56_C112 p56_C112 p56_C65 p56_C87 p56_S11111
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C64 p56_C68 p56_S11111
  · exact p56_K p56_C74 p56_C49 p56_C67 p56_C112 p56_C67 p56_C83 p56_S01010
  · exact p56_K p56_C50 p56_C52 p56_C112 p56_C112 p56_C60 p56_C68 p56_S11111
  · exact p56_K p56_C74 p56_C49 p56_C129 p56_C112 p56_C63 p56_C85 p56_S01111
  · exact p56_K p56_C77 p56_C65 p56_C131 p56_C112 p56_C64 p56_C86 p56_S11111
  · exact p56_K p56_C78 p56_C64 p56_C131 p56_C112 p56_C65 p56_C87 p56_S11111
  · exact p56_K p56_C75 p56_C67 p56_C131 p56_C67 p56_C64 p56_C81 p56_S00101
  · exact p56_K p56_C74 p56_C60 p56_C67 p56_C112 p56_C67 p56_C83 p56_S01010
  · exact p56_K p56_C72 p56_C63 p56_C125 p56_C129 p56_C60 p56_C84 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R40 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
    · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C51 p56_C116 p56_S11000
  · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
  · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C78 p56_C116 p56_S11001
  · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
  · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C74 p56_C116 p56_S11000
  · exact p56_K p56_C112 p56_C51 p56_C109 p56_C109 p56_C50 p56_C116 p56_S10001
  · exact p56_K p56_C112 p56_C50 p56_C109 p56_C109 p56_C74 p56_C116 p56_S11000
  · exact p56_K p56_C112 p56_C78 p56_C109 p56_C109 p56_C77 p56_C116 p56_S11001
  · exact p56_K p56_C112 p56_C50 p56_C131 p56_C109 p56_C78 p56_C116 p56_S11101
  · exact p56_K p56_C67 p56_C74 p56_C138 p56_C109 p56_C75 p56_C116 p56_S00000
  · exact p56_K p56_C112 p56_C50 p56_C67 p56_C109 p56_C74 p56_C116 p56_S11000
  · exact p56_K p56_C129 p56_C74 p56_C67 p56_C109 p56_C72 p56_C143 p56_S10000
  · exact p56_K p56_C131 p56_C77 p56_C67 p56_C109 p56_C74 p56_C143 p56_S11000
  · exact p56_K p56_C131 p56_C78 p56_C131 p56_C131 p56_C77 p56_C79 p56_S11111
  · exact p56_K p56_C131 p56_C75 p56_C131 p56_C138 p56_C78 p56_C148 p56_S10101
  · exact p56_K p56_C67 p56_C74 p56_C138 p56_C67 p56_C75 p56_C28 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_R41 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) (h5 : x + 4 * y - T ≤ -6) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110

set_option maxHeartbeats 4000000 in
theorem p56_R42 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · exact p56_R41 T x y hT hy hyx hx h1 h2 h3 h4 h5
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C109 p56_C116 p56_S10110
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C67 p56_C116 p56_S11000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C112 p56_C116 p56_S11001
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C112 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C131 p56_C116 p56_S10111
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C67 p56_C116 p56_S01110
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C112 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C67 p56_C116 p56_S11000
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C131 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C138 p56_C116 p56_S10110
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C112 p56_C109 p56_C67 p56_C112 p56_C67 p56_C116 p56_S10010
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C129 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C109 p56_C109 p56_C131 p56_C116 p56_S11001
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C131 p56_C114 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C67 p56_C112 p56_C67 p56_C112 p56_C67 p56_C114 p56_S01010
    · exact p56_K p56_C112 p56_C109 p56_C112 p56_C112 p56_C67 p56_C116 p56_S10110
    · exact p56_K p56_C109 p56_C112 p56_C112 p56_C112 p56_C131 p56_C116 p56_S01111
    · exact p56_K p56_C112 p56_C112 p56_C131 p56_C109 p56_C131 p56_C116 p56_S11101
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C67 p56_C67 p56_C138 p56_C109 p56_C138 p56_C116 p56_S00000
    · exact p56_K p56_C112 p56_C112 p56_C112 p56_C112 p56_C125 p56_C114 p56_S11111
    · exact p56_K p56_C112 p56_C109 p56_C67 p56_C112 p56_C67 p56_C116 p56_S10010
    · exact p56_K p56_C131 p56_C112 p56_C131 p56_C112 p56_C131 p56_C79 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C138 p56_C67 p56_C131 p56_C112 p56_C131 p56_C116 p56_S00111
    · exact p56_K p56_C112 p56_C112 p56_C67 p56_C109 p56_C67 p56_C116 p56_S11000
    · exact p56_K p56_C67 p56_C112 p56_C129 p56_C112 p56_C129 p56_C143 p56_S01111
    · exact p56_K p56_C131 p56_C131 p56_C131 p56_C112 p56_C131 p56_C79 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C131 p56_C138 p56_C131 p56_C112 p56_C131 p56_C116 p56_S10111
    · exact p56_K p56_C67 p56_C112 p56_C67 p56_C112 p56_C67 p56_C27 p56_S01010
    · exact p56_K p56_C129 p56_C67 p56_C67 p56_C109 p56_C67 p56_C143 p56_S10000
    · exact p56_K p56_C131 p56_C131 p56_C131 p56_C112 p56_C131 p56_C79 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C131 p56_C131 p56_C131 p56_C112 p56_C131 p56_C79 p56_S11111
    · exact p56_K p56_C67 p56_C67 p56_C138 p56_C67 p56_C138 p56_C28 p56_S00000
    · exact p56_K p56_C67 p56_C129 p56_C125 p56_C112 p56_C125 p56_C143 p56_S01111
    · exact p56_K p56_C131 p56_C131 p56_C67 p56_C109 p56_C67 p56_C143 p56_S11000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C131 p56_C131 p56_C131 p56_C131 p56_C131 p56_C79 p56_S11111
    · exact p56_K p56_C138 p56_C67 p56_C131 p56_C67 p56_C131 p56_C27 p56_S00101
    · exact p56_K p56_C125 p56_C67 p56_C67 p56_C112 p56_C67 p56_C143 p56_S10010
    · exact p56_K p56_C67 p56_C131 p56_C129 p56_C112 p56_C129 p56_C143 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C131 p56_C131 p56_C131 p56_C131 p56_C131 p56_C79 p56_S11111
    · exact p56_K p56_C131 p56_C138 p56_C131 p56_C138 p56_C131 p56_C148 p56_S10101
    · exact p56_K p56_C67 p56_C125 p56_C67 p56_C112 p56_C67 p56_C27 p56_S01010
    · exact p56_K p56_C129 p56_C67 p56_C67 p56_C67 p56_C67 p56_C143 p56_S10000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C131 p56_C131 p56_C67 p56_C131 p56_C67 p56_C143 p56_S11010
    · exact p56_K p56_C131 p56_C131 p56_C131 p56_C131 p56_C131 p56_C79 p56_S11111
    · exact p56_K p56_C67 p56_C67 p56_C138 p56_C67 p56_C138 p56_C28 p56_S00000
    · exact p56_K p56_C67 p56_C129 p56_C125 p56_C129 p56_C125 p56_C143 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R43 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : 7 ≤ x + 4 * y - T ∨ x + 4 * y - T ≤ 6) with h2 | h2
  · rcases (by omega : T - x - y ≤ -3 ∨ T - x - y = -2 ∨ T - x - y = -1 ∨ T - x - y = 0 ∨ T - x - y = 1 ∨ T - x - y = 2 ∨ 3 ≤ T - x - y) with h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact p56_K p56_C88 p56_C88 p56_C10 p56_C9 p56_C88 p56_C89 p56_S00000
    · exact p56_K p56_C10 p56_C88 p56_C10 p56_C10 p56_C88 p56_C90 p56_S00000
    · exact p56_K p56_C88 p56_C139 p56_C10 p56_C122 p56_C10 p56_C140 p56_S01010
    · exact p56_K p56_C22 p56_C124 p56_C10 p56_C122 p56_C88 p56_C28 p56_S11010
    · exact p56_K p56_C124 p56_C141 p56_C22 p56_C137 p56_C142 p56_C140 p56_S11111
    · exact p56_K p56_C125 p56_C126 p56_C22 p56_C67 p56_C124 p56_C143 p56_S10101
    · exact p56_R35 T x y hT hy hyx hx h1 h2 h3
  · rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ 4 ≤ y) with h3 | h3 | h3 | h3
    · exact p56_R36 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R37 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R38 T x y hT hy hyx hx h1 h2 h3
    · rcases (by omega : x - y = 1 ∨ x - y = 2 ∨ 3 ≤ x - y) with h4 | h4 | h4
      · exact p56_R39 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R40 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R42 T x y hT hy hyx hx h1 h2 h3 h4

set_option maxHeartbeats 4000000 in
theorem p56_R44 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : 7 ≤ x + 4 * y - T) (h3 : 3 ≤ T - x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : (T - x - y) % 12 = 0 ∨ (T - x - y) % 12 = 1 ∨ (T - x - y) % 12 = 2 ∨ (T - x - y) % 12 = 3 ∨ (T - x - y) % 12 = 4 ∨ (T - x - y) % 12 = 5 ∨ (T - x - y) % 12 = 6 ∨ (T - x - y) % 12 = 7 ∨ (T - x - y) % 12 = 8 ∨ (T - x - y) % 12 = 9 ∨ (T - x - y) % 12 = 10 ∨ (T - x - y) % 12 = 11) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · exact p56_K p56_C140 p56_C152 p56_C148 p56_C28 p56_C154 p56_C94 p56_S01111
  · exact p56_K p56_C28 p56_C140 p56_C27 p56_C27 p56_C140 p56_C6 p56_S10000
  · exact p56_K p56_C140 p56_C153 p56_C28 p56_C143 p56_C152 p56_C94 p56_S01111
  · exact p56_K p56_C143 p56_C145 p56_C27 p56_C143 p56_C140 p56_C6 p56_S11010
  · exact p56_K p56_C145 p56_C153 p56_C143 p56_C143 p56_C153 p56_C97 p56_S11111
  · exact p56_K p56_C143 p56_C145 p56_C143 p56_C143 p56_C145 p56_C43 p56_S11111
  · exact p56_K p56_C145 p56_C153 p56_C143 p56_C143 p56_C153 p56_C97 p56_S11111
  · exact p56_K p56_C143 p56_C147 p56_C143 p56_C79 p56_C145 p56_C102 p56_S10101
  · exact p56_K p56_C147 p56_C79 p56_C143 p56_C79 p56_C153 p56_C97 p56_S00101
  · exact p56_K p56_C79 p56_C147 p56_C79 p56_C79 p56_C147 p56_C105 p56_S00000
  · exact p56_K p56_C147 p56_C154 p56_C79 p56_C148 p56_C79 p56_C97 p56_S01010
  · exact p56_K p56_C148 p56_C140 p56_C79 p56_C27 p56_C147 p56_C6 p56_S10000

set_option maxHeartbeats 4000000 in
theorem p56_R45 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C20 p56_C113 p56_C2 p56_S11111
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C21 p56_C113 p56_C4 p56_S11101
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C20 p56_C113 p56_C2 p56_S11111
    · exact p56_K p56_C14 p56_C14 p56_C14 p56_C21 p56_C114 p56_C4 p56_S11100
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C21 p56_C113 p56_C4 p56_S11101
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C20 p56_C113 p56_C2 p56_S11111
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C21 p56_C149 p56_C4 p56_S11101
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C20 p56_C149 p56_C2 p56_S11111
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C21 p56_C149 p56_C4 p56_S11101
  · exact p56_K p56_C14 p56_C14 p56_C14 p56_C20 p56_C149 p56_C2 p56_S11111
  · exact p56_K p56_C14 p56_C14 p56_C27 p56_C21 p56_C27 p56_C4 p56_S11000
  · exact p56_K p56_C27 p56_C14 p56_C28 p56_C23 p56_C150 p56_C6 p56_S01101
  · exact p56_K p56_C28 p56_C27 p56_C27 p56_C24 p56_C27 p56_C6 p56_S10000
  · exact p56_K p56_C27 p56_C28 p56_C18 p56_C25 p56_C90 p56_C6 p56_S01111
  · exact p56_K p56_C18 p56_C27 p56_C18 p56_C24 p56_C90 p56_C6 p56_S10101
  · exact p56_K p56_C18 p56_C18 p56_C18 p56_C26 p56_C90 p56_C10 p56_S11111
  · exact p56_K p56_C18 p56_C18 p56_C18 p56_C26 p56_C90 p56_C10 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R46 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C113 p56_C114 p56_C113 p56_C14 p56_C114 p56_C108 p56_S10110
    · exact p56_K p56_C113 p56_C113 p56_C113 p56_C14 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C113 p56_C113 p56_C114 p56_C14 p56_C116 p56_C108 p56_S11011
    · exact p56_K p56_C114 p56_C113 p56_C113 p56_C14 p56_C116 p56_C108 p56_S01111
  · exact p56_K p56_C113 p56_C113 p56_C113 p56_C14 p56_C116 p56_C109 p56_S11111
  · exact p56_K p56_C113 p56_C113 p56_C114 p56_C14 p56_C79 p56_C108 p56_S11010
  · exact p56_K p56_C114 p56_C113 p56_C113 p56_C14 p56_C79 p56_C108 p56_S01110
  · exact p56_K p56_C113 p56_C114 p56_C113 p56_C14 p56_C79 p56_C108 p56_S10110
  · exact p56_K p56_C113 p56_C113 p56_C113 p56_C14 p56_C143 p56_C109 p56_S11111
  · exact p56_K p56_C113 p56_C113 p56_C149 p56_C14 p56_C143 p56_C110 p56_S11111
  · exact p56_K p56_C149 p56_C113 p56_C149 p56_C14 p56_C143 p56_C43 p56_S11111
  · exact p56_K p56_C149 p56_C149 p56_C149 p56_C14 p56_C143 p56_C43 p56_S11111
  · exact p56_K p56_C149 p56_C149 p56_C149 p56_C14 p56_C143 p56_C43 p56_S11111
  · exact p56_K p56_C149 p56_C149 p56_C27 p56_C14 p56_C27 p56_C111 p56_S11010
  · exact p56_K p56_C27 p56_C149 p56_C150 p56_C14 p56_C28 p56_C111 p56_S01111
  · exact p56_K p56_C150 p56_C27 p56_C27 p56_C27 p56_C27 p56_C111 p56_S10000
  · exact p56_K p56_C27 p56_C150 p56_C90 p56_C28 p56_C18 p56_C111 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R47 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : y = 3) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h5 | h5 | h5 | h5
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C113 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C113 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C113 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
  · exact p56_K p56_C116 p56_C114 p56_C116 p56_C113 p56_C114 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C116 p56_C116 p56_C113 p56_C116 p56_C109 p56_S11111
  · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
  · exact p56_K p56_C114 p56_C116 p56_C116 p56_C113 p56_C116 p56_C112 p56_S01111
  · exact p56_K p56_C116 p56_C114 p56_C79 p56_C113 p56_C79 p56_C112 p56_S10010
  · exact p56_K p56_C79 p56_C116 p56_C79 p56_C113 p56_C79 p56_C109 p56_S01010
  · exact p56_K p56_C79 p56_C79 p56_C79 p56_C114 p56_C79 p56_C112 p56_S00000
  · exact p56_K p56_C79 p56_C79 p56_C143 p56_C113 p56_C143 p56_C112 p56_S00111
  · exact p56_K p56_C143 p56_C79 p56_C143 p56_C113 p56_C143 p56_C112 p56_S10111
  · exact p56_K p56_C143 p56_C143 p56_C143 p56_C113 p56_C143 p56_C43 p56_S11111
  · exact p56_K p56_C143 p56_C143 p56_C143 p56_C149 p56_C143 p56_C43 p56_S11111
  · exact p56_K p56_C143 p56_C143 p56_C143 p56_C149 p56_C143 p56_C43 p56_S11111
  · exact p56_K p56_C143 p56_C143 p56_C27 p56_C149 p56_C27 p56_C6 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R48 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 1) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -10 ∨ x + 4 * y - T = -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C69 p56_C49 p56_C116 p56_C116 p56_C52 p56_C51 p56_S11111
    · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C49 p56_C50 p56_S01111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C53 p56_C50 p56_S01110
  · exact p56_K p56_C69 p56_C49 p56_C116 p56_C116 p56_C52 p56_C51 p56_S11111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C49 p56_C50 p56_S01111
  · exact p56_K p56_C69 p56_C49 p56_C116 p56_C116 p56_C52 p56_C51 p56_S11111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C49 p56_C50 p56_S01111
  · exact p56_K p56_C87 p56_C53 p56_C116 p56_C116 p56_C79 p56_C51 p56_S00110
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C54 p56_C50 p56_S01110
  · exact p56_K p56_C83 p56_C49 p56_C116 p56_C116 p56_C71 p56_C38 p56_S01111
  · exact p56_K p56_C68 p56_C52 p56_C116 p56_C116 p56_C73 p56_C50 p56_S01111
  · exact p56_K p56_C85 p56_C49 p56_C143 p56_C116 p56_C76 p56_C39 p56_S11111
  · exact p56_K p56_C86 p56_C79 p56_C143 p56_C116 p56_C73 p56_C50 p56_S00111
  · exact p56_K p56_C87 p56_C54 p56_C79 p56_C116 p56_C79 p56_C39 p56_S00010
  · exact p56_K p56_C81 p56_C71 p56_C148 p56_C116 p56_C80 p56_C35 p56_S01111
  · exact p56_K p56_C83 p56_C73 p56_C28 p56_C116 p56_C71 p56_C38 p56_S01111
  · exact p56_K p56_C84 p56_C76 p56_C143 p56_C143 p56_C73 p56_C41 p56_S11111
  · exact p56_K p56_C85 p56_C73 p56_C143 p56_C143 p56_C76 p56_C39 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R49 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : x - y = 2) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -9 ∨ x + 4 * y - T = -8 ∨ x + 4 * y - T = -7 ∨ x + 4 * y - T = -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h6 | h6
    · exact p56_K p56_C116 p56_C69 p56_C116 p56_C116 p56_C68 p56_C112 p56_S11110
    · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C69 p56_C112 p56_S10111
  · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C87 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C69 p56_C116 p56_C116 p56_C68 p56_C112 p56_S11110
  · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C83 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C69 p56_C116 p56_C116 p56_C68 p56_C112 p56_S11110
  · exact p56_K p56_C116 p56_C68 p56_C116 p56_C116 p56_C85 p56_C112 p56_S10111
  · exact p56_K p56_C116 p56_C87 p56_C116 p56_C116 p56_C86 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C68 p56_C79 p56_C116 p56_C87 p56_C112 p56_S10010
  · exact p56_K p56_C116 p56_C83 p56_C116 p56_C116 p56_C81 p56_C112 p56_S10110
  · exact p56_K p56_C116 p56_C68 p56_C27 p56_C116 p56_C83 p56_C112 p56_S10010
  · exact p56_K p56_C143 p56_C85 p56_C143 p56_C116 p56_C84 p56_C43 p56_S11111
  · exact p56_K p56_C143 p56_C86 p56_C143 p56_C116 p56_C85 p56_C112 p56_S10111
  · exact p56_K p56_C79 p56_C87 p56_C79 p56_C79 p56_C86 p56_C105 p56_S00000
  · exact p56_K p56_C148 p56_C81 p56_C79 p56_C116 p56_C87 p56_C6 p56_S10010
  · exact p56_K p56_C28 p56_C83 p56_C27 p56_C27 p56_C81 p56_C6 p56_S10000
  · exact p56_K p56_C143 p56_C84 p56_C27 p56_C143 p56_C83 p56_C6 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R50 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) (h5 : x + 4 * y - T ≤ -6) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h7 | h7 | h7 | h7
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001

set_option maxHeartbeats 4000000 in
theorem p56_R51 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) (h2 : x + 4 * y - T ≤ 6) (h3 : 4 ≤ y) (h4 : 3 ≤ x - y) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : x + 4 * y - T ≤ -6 ∨ x + 4 * y - T = -5 ∨ x + 4 * y - T = -4 ∨ x + 4 * y - T = -3 ∨ x + 4 * y - T = -2 ∨ x + 4 * y - T = -1 ∨ x + 4 * y - T = 0 ∨ x + 4 * y - T = 1 ∨ x + 4 * y - T = 2 ∨ x + 4 * y - T = 3 ∨ x + 4 * y - T = 4 ∨ x + 4 * y - T = 5 ∨ x + 4 * y - T = 6) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · exact p56_R50 T x y hT hy hyx hx h1 h2 h3 h4 h5
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C114 p56_C112 p56_S10110
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C79 p56_C112 p56_S11000
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C116 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C143 p56_C112 p56_S10111
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C79 p56_C112 p56_S01110
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C116 p56_C112 p56_S11001
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C27 p56_C112 p56_S11000
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C143 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C79 p56_C112 p56_S10110
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C116 p56_C112 p56_S01111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C28 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C116 p56_C114 p56_C114 p56_C143 p56_C112 p56_S11001
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C143 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C79 p56_C116 p56_C79 p56_C112 p56_S10010
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C114 p56_C116 p56_C116 p56_C27 p56_C112 p56_S10110
    · exact p56_K p56_C114 p56_C116 p56_C116 p56_C116 p56_C143 p56_C112 p56_S01111
    · exact p56_K p56_C116 p56_C116 p56_C143 p56_C114 p56_C143 p56_C112 p56_S11101
    · exact p56_K p56_C79 p56_C116 p56_C79 p56_C116 p56_C79 p56_C109 p56_S01010
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C116 p56_C116 p56_C148 p56_C109 p56_S11111
    · exact p56_K p56_C116 p56_C114 p56_C27 p56_C116 p56_C27 p56_C112 p56_S10010
    · exact p56_K p56_C143 p56_C116 p56_C143 p56_C116 p56_C143 p56_C43 p56_S11111
    · exact p56_K p56_C79 p56_C79 p56_C79 p56_C114 p56_C79 p56_C112 p56_S00000
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C116 p56_C116 p56_C79 p56_C114 p56_C79 p56_C112 p56_S11000
    · exact p56_K p56_C27 p56_C116 p56_C28 p56_C116 p56_C28 p56_C6 p56_S01111
    · exact p56_K p56_C143 p56_C143 p56_C143 p56_C116 p56_C143 p56_C43 p56_S11111
    · exact p56_K p56_C79 p56_C79 p56_C143 p56_C116 p56_C143 p56_C112 p56_S00111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C79 p56_C116 p56_C79 p56_C116 p56_C79 p56_C43 p56_S01010
    · exact p56_K p56_C28 p56_C27 p56_C27 p56_C114 p56_C27 p56_C6 p56_S10000
    · exact p56_K p56_C143 p56_C143 p56_C143 p56_C116 p56_C143 p56_C43 p56_S11111
    · exact p56_K p56_C143 p56_C79 p56_C143 p56_C116 p56_C143 p56_C112 p56_S10111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C79 p56_C79 p56_C79 p56_C79 p56_C79 p56_C105 p56_S00000
    · exact p56_K p56_C27 p56_C28 p56_C148 p56_C116 p56_C148 p56_C6 p56_S01111
    · exact p56_K p56_C143 p56_C143 p56_C27 p56_C114 p56_C27 p56_C6 p56_S11000
    · exact p56_K p56_C143 p56_C143 p56_C143 p56_C116 p56_C143 p56_C43 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C79 p56_C79 p56_C143 p56_C79 p56_C143 p56_C43 p56_S00101
    · exact p56_K p56_C148 p56_C27 p56_C79 p56_C116 p56_C79 p56_C6 p56_S10010
    · exact p56_K p56_C27 p56_C143 p56_C28 p56_C116 p56_C28 p56_C6 p56_S01111
    · exact p56_K p56_C143 p56_C143 p56_C143 p56_C143 p56_C143 p56_C43 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C143 p56_C79 p56_C143 p56_C79 p56_C143 p56_C102 p56_S10101
    · exact p56_K p56_C79 p56_C148 p56_C79 p56_C116 p56_C79 p56_C43 p56_S01010
    · exact p56_K p56_C28 p56_C27 p56_C27 p56_C27 p56_C27 p56_C6 p56_S10000
    · exact p56_K p56_C143 p56_C143 p56_C143 p56_C143 p56_C143 p56_C43 p56_S11111
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h6 | h6 | h6 | h6
    · exact p56_K p56_C143 p56_C143 p56_C143 p56_C143 p56_C143 p56_C43 p56_S11111
    · exact p56_K p56_C79 p56_C79 p56_C79 p56_C79 p56_C79 p56_C105 p56_S00000
    · exact p56_K p56_C27 p56_C28 p56_C148 p56_C28 p56_C148 p56_C6 p56_S01111
    · exact p56_K p56_C143 p56_C143 p56_C27 p56_C143 p56_C27 p56_C6 p56_S11010

set_option maxHeartbeats 4000000 in
theorem p56_R52 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) (h1 : T % 4 = 3) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : 7 ≤ x + 4 * y - T ∨ x + 4 * y - T ≤ 6) with h2 | h2
  · rcases (by omega : T - x - y ≤ -3 ∨ T - x - y = -2 ∨ T - x - y = -1 ∨ T - x - y = 0 ∨ T - x - y = 1 ∨ T - x - y = 2 ∨ 3 ≤ T - x - y) with h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact p56_K p56_C89 p56_C117 p56_C90 p56_C151 p56_C117 p56_C88 p56_S11111
    · exact p56_K p56_C89 p56_C119 p56_C90 p56_C90 p56_C120 p56_C88 p56_S11111
    · exact p56_K p56_C90 p56_C140 p56_C90 p56_C27 p56_C121 p56_C92 p56_S10101
    · exact p56_K p56_C140 p56_C152 p56_C18 p56_C150 p56_C120 p56_C94 p56_S01111
    · exact p56_K p56_C28 p56_C140 p56_C27 p56_C27 p56_C140 p56_C6 p56_S10000
    · exact p56_K p56_C140 p56_C153 p56_C28 p56_C149 p56_C152 p56_C94 p56_S01111
    · exact p56_R44 T x y hT hy hyx hx h1 h2 h3
  · rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ 4 ≤ y) with h3 | h3 | h3 | h3
    · exact p56_R45 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R46 T x y hT hy hyx hx h1 h2 h3
    · exact p56_R47 T x y hT hy hyx hx h1 h2 h3
    · rcases (by omega : x - y = 1 ∨ x - y = 2 ∨ 3 ≤ x - y) with h4 | h4 | h4
      · exact p56_R48 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R49 T x y hT hy hyx hx h1 h2 h3 h4
      · exact p56_R51 T x y hT hy hyx hx h1 h2 h3 h4

set_option maxHeartbeats 4000000 in
theorem p56_farI (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hx : 9 ≤ x) :
    p56_stp (p56_ff T x y) (p56_ff T (x - 1) y) (p56_ff T (x + 1) y) (p56_ff T x (y - 1)) (p56_ff T x (y + 1)) = p56_ff (T + 1) x y := by
  rcases (by omega : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3) with h1 | h1 | h1 | h1
  · exact p56_R25 T x y hT hy hyx hx h1
  · exact p56_R34 T x y hT hy hyx hx h1
  · exact p56_R43 T x y hT hy hyx hx h1
  · exact p56_R52 T x y hT hy hyx hx h1

set_option maxHeartbeats 4000000 in
theorem p56_lateO (T : ℤ) (hT : 0 ≤ T) (hT1 : 53 ≤ T) :
    p56_stp (p56_pat T (0 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) = p56_pat (T + 1) (0 : ℤ) (0 : ℤ) := by
  rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h1 | h1
  · have e1 := @p56_C156 T (1 : ℤ) (0 : ℤ) (by lia)
    exact p56_K p56_C155 e1 e1 e1 e1 p56_C157 p56_S11111
  · have e1 := @p56_C158 T (1 : ℤ) (0 : ℤ) (by lia)
    exact p56_K p56_C157 e1 e1 e1 e1 p56_C155 p56_S00000

set_option maxHeartbeats 4000000 in
theorem p56_lateA (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) :
    p56_stp (p56_pat T x (0 : ℤ)) (p56_pat T (x - 1) (0 : ℤ)) (p56_pat T (x + 1) (0 : ℤ)) (p56_pat T x (1 : ℤ)) (p56_pat T x (1 : ℤ)) = p56_pat (T + 1) x (0 : ℤ) := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C160 T x (1 : ℤ) (by lia)
      exact p56_K p56_C156 p56_C155 p56_C159 e1 e1 p56_C158 p56_S11111
    · have e1 := @p56_C162 T x (1 : ℤ) (by lia)
      exact p56_K p56_C158 p56_C157 p56_C161 e1 e1 p56_C156 p56_S00111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C164 T x (1 : ℤ) (by lia)
      exact p56_K p56_C159 p56_C156 p56_C163 e1 e1 p56_C161 p56_S11100
    · have e1 := @p56_C166 T x (1 : ℤ) (by lia)
      exact p56_K p56_C161 p56_C158 p56_C165 e1 e1 p56_C159 p56_S10011
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C167 T x (1 : ℤ) (by lia)
      exact p56_K p56_C163 p56_C159 p56_C159 e1 e1 p56_C165 p56_S11111
    · have e1 := @p56_C168 T x (1 : ℤ) (by lia)
      exact p56_K p56_C165 p56_C161 p56_C161 e1 e1 p56_C163 p56_S01111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C169 T x (1 : ℤ) (by lia)
      exact p56_K p56_C159 p56_C163 p56_C159 e1 e1 p56_C161 p56_S11100
    · have e1 := @p56_C170 T x (1 : ℤ) (by lia)
      exact p56_K p56_C161 p56_C165 p56_C158 e1 e1 p56_C159 p56_S10011
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C172 T x (1 : ℤ) (by lia)
      exact p56_K p56_C159 p56_C159 p56_C171 e1 e1 p56_C158 p56_S11111
    · have e1 := @p56_C170 T x (1 : ℤ) (by lia)
      exact p56_K p56_C158 p56_C161 p56_C173 e1 e1 p56_C159 p56_S01111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C175 T x (1 : ℤ) (by lia)
      exact p56_K p56_C171 p56_C159 p56_C174 e1 e1 p56_C173 p56_S11100
    · have e1 := @p56_C177 T x (1 : ℤ) (by lia)
      exact p56_K p56_C173 p56_C158 p56_C176 e1 e1 p56_C171 p56_S10011
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C178 T x (1 : ℤ) (by lia)
      exact p56_K p56_C174 p56_C171 p56_C174 e1 e1 p56_C176 p56_S11111
    · have e1 := @p56_C180 T x (1 : ℤ) (by lia)
      exact p56_K p56_C176 p56_C173 p56_C179 e1 e1 p56_C174 p56_S01111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C181 T x (1 : ℤ) (by lia)
      exact p56_K p56_C174 p56_C174 p56_C174 e1 e1 p56_C179 p56_S11100
    · have e1 := @p56_C180 T x (1 : ℤ) (by lia)
      exact p56_K p56_C179 p56_C176 p56_C176 e1 e1 p56_C174 p56_S10011

set_option maxHeartbeats 4000000 in
theorem p56_lateD (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) :
    p56_stp (p56_pat T x x) (p56_pat T x (x - 1)) (p56_pat T (x + 1) x) (p56_pat T x (x - 1)) (p56_pat T (x + 1) x) = p56_pat (T + 1) x x := by
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C156 T x (x - 1) (by lia)
      have e2 := @p56_C164 T (x + 1) x (by lia)
      exact p56_K p56_C160 e1 e2 e1 e2 p56_C162 p56_S11010
    · have e1 := @p56_C158 T x (x - 1) (by lia)
      have e2 := @p56_C166 T (x + 1) x (by lia)
      exact p56_K p56_C162 e1 e2 e1 e2 p56_C160 p56_S10101
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C164 T x (x - 1) (by lia)
      have e2 := @p56_C183 T (x + 1) x (by lia)
      exact p56_K p56_C182 e1 e2 e1 e2 p56_C184 p56_S10101
    · have e1 := @p56_C166 T x (x - 1) (by lia)
      have e2 := @p56_C185 T (x + 1) x (by lia)
      exact p56_K p56_C184 e1 e2 e1 e2 p56_C182 p56_S11010
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C183 T x (x - 1) (by lia)
      have e2 := @p56_C187 T (x + 1) x (by lia)
      exact p56_K p56_C186 e1 e2 e1 e2 p56_C188 p56_S11111
    · have e1 := @p56_C185 T x (x - 1) (by lia)
      have e2 := @p56_C189 T (x + 1) x (by lia)
      exact p56_K p56_C188 e1 e2 e1 e2 p56_C186 p56_S00000
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C187 T x (x - 1) (by lia)
      have e2 := @p56_C191 T (x + 1) x (by lia)
      exact p56_K p56_C190 e1 e2 e1 e2 p56_C190 p56_S11010
    · have e1 := @p56_C189 T x (x - 1) (by lia)
      have e2 := @p56_C192 T (x + 1) x (by lia)
      exact p56_K p56_C190 e1 e2 e1 e2 p56_C190 p56_S10101
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C191 T x (x - 1) (by lia)
      have e2 := @p56_C194 T (x + 1) x (by lia)
      exact p56_K p56_C193 e1 e2 e1 e2 p56_C193 p56_S10101
    · have e1 := @p56_C192 T x (x - 1) (by lia)
      have e2 := @p56_C195 T (x + 1) x (by lia)
      exact p56_K p56_C193 e1 e2 e1 e2 p56_C193 p56_S11010
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C194 T x (x - 1) (by lia)
      have e2 := @p56_C197 T (x + 1) x (by lia)
      exact p56_K p56_C196 e1 e2 e1 e2 p56_C196 p56_S11010
    · have e1 := @p56_C195 T x (x - 1) (by lia)
      have e2 := @p56_C198 T (x + 1) x (by lia)
      exact p56_K p56_C196 e1 e2 e1 e2 p56_C196 p56_S10101
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C197 T x (x - 1) (by lia)
      have e2 := @p56_C200 T (x + 1) x (by lia)
      exact p56_K p56_C199 e1 e2 e1 e2 p56_C199 p56_S10101
    · have e1 := @p56_C198 T x (x - 1) (by lia)
      have e2 := @p56_C201 T (x + 1) x (by lia)
      exact p56_K p56_C199 e1 e2 e1 e2 p56_C199 p56_S11010
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · have e1 := @p56_C200 T x (x - 1) (by lia)
      have e2 := @p56_C197 T (x + 1) x (by lia)
      exact p56_K p56_C202 e1 e2 e1 e2 p56_C202 p56_S11010
    · have e1 := @p56_C201 T x (x - 1) (by lia)
      have e2 := @p56_C198 T (x + 1) x (by lia)
      exact p56_K p56_C202 e1 e2 e1 e2 p56_C202 p56_S10101

set_option maxHeartbeats 4000000 in
theorem p56_R53 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) (h1 : x = 5) :
    p56_stp (p56_pat T x y) (p56_pat T (x - 1) y) (p56_pat T (x + 1) y) (p56_pat T x (y - 1)) (p56_pat T x (y + 1)) = p56_pat (T + 1) x y := by
  rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) with h2 | h2 | h2 | h2
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C172 p56_C169 p56_C175 p56_C159 p56_C205 p56_C170 p56_S10010
    · exact p56_K p56_C170 p56_C170 p56_C177 p56_C158 p56_C204 p56_C172 p56_S11101
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C205 p56_C203 p56_C208 p56_C172 p56_C206 p56_C204 p56_S01111
    · exact p56_K p56_C204 p56_C204 p56_C209 p56_C170 p56_C207 p56_C205 p56_S11111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C206 p56_C187 p56_C210 p56_C205 p56_C191 p56_C207 p56_S11100
    · exact p56_K p56_C207 p56_C189 p56_C211 p56_C204 p56_C192 p56_C206 p56_S10011
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C191 p56_C190 p56_C212 p56_C206 p56_C193 p56_C192 p56_S01111
    · exact p56_K p56_C192 p56_C190 p56_C213 p56_C207 p56_C193 p56_C191 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R54 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) (h1 : x = 6) :
    p56_stp (p56_pat T x y) (p56_pat T (x - 1) y) (p56_pat T (x + 1) y) (p56_pat T x (y - 1)) (p56_pat T x (y + 1)) = p56_pat (T + 1) x y := by
  rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) with h2 | h2 | h2 | h2 | h2
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C175 p56_C172 p56_C178 p56_C171 p56_C208 p56_C177 p56_S01111
    · exact p56_K p56_C177 p56_C170 p56_C180 p56_C173 p56_C209 p56_C175 p56_S11111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C208 p56_C205 p56_C214 p56_C175 p56_C210 p56_C209 p56_S10101
    · exact p56_K p56_C209 p56_C204 p56_C215 p56_C177 p56_C211 p56_C208 p56_S11010
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C210 p56_C206 p56_C216 p56_C208 p56_C212 p56_C211 p56_S11111
    · exact p56_K p56_C211 p56_C207 p56_C217 p56_C209 p56_C213 p56_C210 p56_S01111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C212 p56_C191 p56_C218 p56_C210 p56_C194 p56_C213 p56_S10011
    · exact p56_K p56_C213 p56_C192 p56_C217 p56_C211 p56_C195 p56_C212 p56_S11100
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C194 p56_C193 p56_C216 p56_C212 p56_C196 p56_C195 p56_S11111
    · exact p56_K p56_C195 p56_C193 p56_C217 p56_C213 p56_C196 p56_C194 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_R55 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) (h1 : x = 7) :
    p56_stp (p56_pat T x y) (p56_pat T (x - 1) y) (p56_pat T (x + 1) y) (p56_pat T x (y - 1)) (p56_pat T x (y + 1)) = p56_pat (T + 1) x y := by
  rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6) with h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C178 p56_C175 p56_C181 p56_C174 p56_C214 p56_C180 p56_S10011
    · exact p56_K p56_C180 p56_C177 p56_C180 p56_C176 p56_C215 p56_C178 p56_S11100
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C214 p56_C208 p56_C214 p56_C178 p56_C216 p56_C215 p56_S11111
    · exact p56_K p56_C215 p56_C209 p56_C219 p56_C180 p56_C217 p56_C214 p56_S01111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C216 p56_C210 p56_C216 p56_C214 p56_C218 p56_C217 p56_S11110
    · exact p56_K p56_C217 p56_C211 p56_C215 p56_C215 p56_C217 p56_C216 p56_S10001
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C218 p56_C212 p56_C216 p56_C216 p56_C216 p56_C217 p56_S01111
    · exact p56_K p56_C217 p56_C213 p56_C217 p56_C217 p56_C217 p56_C218 p56_S11111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C216 p56_C194 p56_C218 p56_C218 p56_C197 p56_C217 p56_S11000
    · exact p56_K p56_C217 p56_C195 p56_C217 p56_C217 p56_C198 p56_C216 p56_S10111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C197 p56_C196 p56_C216 p56_C216 p56_C199 p56_C198 p56_S01111
    · exact p56_K p56_C198 p56_C196 p56_C217 p56_C217 p56_C199 p56_C197 p56_S11111

set_option maxHeartbeats 4000000 in
theorem p56_R56 (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) (h1 : x = 8) :
    p56_stp (p56_pat T x y) (p56_pat T (x - 1) y) (p56_pat T (x + 1) y) (p56_pat T x (y - 1)) (p56_pat T x (y + 1)) = p56_pat (T + 1) x y := by
  rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7) with h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C181 p56_C178 p56_C178 p56_C174 p56_C214 p56_C180 p56_S01111
    · exact p56_K p56_C180 p56_C180 p56_C180 p56_C179 p56_C219 p56_C181 p56_S11111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C214 p56_C214 p56_C218 p56_C181 p56_C216 p56_C219 p56_S11001
    · exact p56_K p56_C219 p56_C215 p56_C219 p56_C180 p56_C215 p56_C214 p56_S10110
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C216 p56_C216 p56_C216 p56_C214 p56_C216 p56_C215 p56_S11111
    · exact p56_K p56_C215 p56_C217 p56_C217 p56_C219 p56_C217 p56_C216 p56_S01111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C216 p56_C218 p56_C216 p56_C216 p56_C218 p56_C217 p56_S10110
    · exact p56_K p56_C217 p56_C217 p56_C215 p56_C215 p56_C217 p56_C216 p56_S11001
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C218 p56_C216 p56_C216 p56_C216 p56_C216 p56_C217 p56_S01111
    · exact p56_K p56_C217 p56_C217 p56_C217 p56_C217 p56_C217 p56_C218 p56_S11111
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C216 p56_C197 p56_C218 p56_C218 p56_C200 p56_C217 p56_S10001
    · exact p56_K p56_C217 p56_C198 p56_C217 p56_C217 p56_C201 p56_C216 p56_S11110
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C200 p56_C199 p56_C216 p56_C216 p56_C202 p56_C201 p56_S11111
    · exact p56_K p56_C201 p56_C199 p56_C217 p56_C217 p56_C202 p56_C200 p56_S01111

set_option maxHeartbeats 4000000 in
theorem p56_lateI (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) (hT1 : 53 ≤ T) (hx : x ≤ 8) :
    p56_stp (p56_pat T x y) (p56_pat T (x - 1) y) (p56_pat T (x + 1) y) (p56_pat T x (y - 1)) (p56_pat T x (y + 1)) = p56_pat (T + 1) x y := by
  rcases (by omega : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8) with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · have h2 : y = 1 := by omega
    rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
    · exact p56_K p56_C164 p56_C160 p56_C167 p56_C159 p56_C182 p56_C166 p56_S01111
    · exact p56_K p56_C166 p56_C162 p56_C168 p56_C161 p56_C184 p56_C164 p56_S11111
  · rcases (by omega : y = 1 ∨ y = 2) with h2 | h2
    · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
      · exact p56_K p56_C167 p56_C164 p56_C169 p56_C163 p56_C183 p56_C168 p56_S10011
      · exact p56_K p56_C168 p56_C166 p56_C170 p56_C165 p56_C185 p56_C167 p56_S11100
    · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
      · exact p56_K p56_C183 p56_C182 p56_C203 p56_C167 p56_C186 p56_C185 p56_S11111
      · exact p56_K p56_C185 p56_C184 p56_C204 p56_C168 p56_C188 p56_C183 p56_S01110
  · rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3) with h2 | h2 | h2
    · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
      · exact p56_K p56_C169 p56_C167 p56_C172 p56_C159 p56_C203 p56_C170 p56_S01111
      · exact p56_K p56_C170 p56_C168 p56_C170 p56_C161 p56_C204 p56_C169 p56_S11111
    · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
      · exact p56_K p56_C203 p56_C183 p56_C205 p56_C169 p56_C187 p56_C204 p56_S11001
      · exact p56_K p56_C204 p56_C185 p56_C204 p56_C170 p56_C189 p56_C203 p56_S10110
    · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h3 | h3
      · exact p56_K p56_C187 p56_C186 p56_C206 p56_C203 p56_C190 p56_C189 p56_S11111
      · exact p56_K p56_C189 p56_C188 p56_C207 p56_C204 p56_C190 p56_C187 p56_S00111
  · exact p56_R53 T x y hT hy hyx hT1 hx h1
  · exact p56_R54 T x y hT hy hyx hT1 hx h1
  · exact p56_R55 T x y hT hy hyx hT1 hx h1
  · exact p56_R56 T x y hT hy hyx hT1 hx h1

set_option maxHeartbeats 4000000 in
theorem p56_R57 (T x : ℤ) (hT2 : 2 ≤ T) (hx0 : 0 ≤ x) (hxT : x ≤ T) (hx : 7 ≤ x) (h1 : T % 4 = 1) :
    p56_pat T x (0 : ℤ) = decide (p56_Ax T x) := by
  rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h3 | h3
    · rw [@p56_C220 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C221 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C220 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C221 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C222 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C223 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C223 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C223 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C224 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C225 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]

set_option maxHeartbeats 4000000 in
theorem p56_R58 (T x : ℤ) (hT2 : 2 ≤ T) (hx0 : 0 ≤ x) (hxT : x ≤ T) (hx : 7 ≤ x) (h1 : T % 4 = 3) :
    p56_pat T x (0 : ℤ) = decide (p56_Ax T x) := by
  rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h3 | h3
    · rw [@p56_C227 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C228 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C227 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C228 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C227 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C228 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C229 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C230 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C231 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C230 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]

set_option maxHeartbeats 4000000 in
theorem p56_axF (T x : ℤ) (hT2 : 2 ≤ T) (hx0 : 0 ≤ x) (hxT : x ≤ T) (hx : 7 ≤ x) :
    p56_pat T x (0 : ℤ) = decide (p56_Ax T x) := by
  rcases (by omega : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3) with h1 | h1 | h1 | h1
  · rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · exact p56_R57 T x hT2 hx0 hxT hx h1
  · rcases (by omega : x + 4 * (0 : ℤ) - T ≤ -8 ∨ x + 4 * (0 : ℤ) - T = -7 ∨ x + 4 * (0 : ℤ) - T = -6 ∨ x + 4 * (0 : ℤ) - T = -5 ∨ x + 4 * (0 : ℤ) - T = -4 ∨ x + 4 * (0 : ℤ) - T = -3 ∨ x + 4 * (0 : ℤ) - T = -2 ∨ x + 4 * (0 : ℤ) - T = -1 ∨ x + 4 * (0 : ℤ) - T = 0) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C174 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C226 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C226 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · exact p56_R58 T x hT2 hx0 hxT hx h1

set_option maxHeartbeats 4000000 in
theorem p56_axW (T x : ℤ) (hT2 : 2 ≤ T) (hx0 : 0 ≤ x) (hxT : x ≤ T) (hx : x ≤ 6) (hT1 : 26 ≤ T) :
    p56_pat T x (0 : ℤ) = decide (p56_Ax T x) := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · rw [@p56_C155 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C157 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · rw [@p56_C156 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C158 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C161 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · rw [@p56_C163 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C165 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C161 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
  · rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h2 | h2
    · rw [@p56_C159 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]
    · rw [@p56_C158 T x (0 : ℤ) (by lia), decide_eq_false (show ¬p56_Ax T x from by delta p56_Ax; omega)]
  · rw [@p56_C173 T x (0 : ℤ) (by lia), decide_eq_true (show p56_Ax T x from by delta p56_Ax; omega)]

theorem p56_stepI (T x y : ℤ) (hT : 0 ≤ T) (hy : 0 < y) (hyx : y < x) :
    p56_stp (p56_pat T x y) (p56_pat T (x - 1) y) (p56_pat T (x + 1) y) (p56_pat T x (y - 1)) (p56_pat T x (y + 1)) = p56_pat (T + 1) x y := by
  rcases (by omega : x ≤ 8 ∨ 9 ≤ x) with h | h
  · rcases (by omega : T < 53 ∨ 53 ≤ T) with h2 | h2
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hT
      obtain ⟨xn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
      obtain ⟨yn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y)
      exact p56_winI t (by omega) xn (by omega) yn (by omega) ⟨by omega, by omega⟩
    · exact p56_lateI T x y hT hy hyx h2 h
  · rw [p56_far T x y (by omega), p56_far T (x - 1) y (by omega), p56_far T (x + 1) y (by omega), p56_far T x (y - 1) (by omega), p56_far T x (y + 1) (by omega), p56_far (T + 1) x y (by omega)]
    exact p56_farI T x y hT hy hyx h

theorem p56_stepA (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) :
    p56_stp (p56_pat T x (0 : ℤ)) (p56_pat T (x - 1) (0 : ℤ)) (p56_pat T (x + 1) (0 : ℤ)) (p56_pat T x (1 : ℤ)) (p56_pat T x (1 : ℤ)) = p56_pat (T + 1) x (0 : ℤ) := by
  rcases (by omega : x ≤ 8 ∨ 9 ≤ x) with h | h
  · rcases (by omega : T < 53 ∨ 53 ≤ T) with h2 | h2
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hT
      obtain ⟨xn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
      exact p56_winA t (by omega) xn (by omega) (by omega)
    · exact p56_lateA T x hT hx0 h2 h
  · rw [p56_far T x (0 : ℤ) (by omega), p56_far T (x - 1) (0 : ℤ) (by omega), p56_far T (x + 1) (0 : ℤ) (by omega), p56_far T x (1 : ℤ) (by omega), p56_far (T + 1) x (0 : ℤ) (by omega)]
    exact p56_farA T x hT hx0 h

theorem p56_stepD (T x : ℤ) (hT : 0 ≤ T) (hx0 : 0 < x) :
    p56_stp (p56_pat T x x) (p56_pat T x (x - 1)) (p56_pat T (x + 1) x) (p56_pat T x (x - 1)) (p56_pat T (x + 1) x) = p56_pat (T + 1) x x := by
  rcases (by omega : x ≤ 8 ∨ 9 ≤ x) with h | h
  · rcases (by omega : T < 53 ∨ 53 ≤ T) with h2 | h2
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hT
      obtain ⟨xn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
      exact p56_winD t (by omega) xn (by omega) (by omega)
    · exact p56_lateD T x hT hx0 h2 h
  · rw [p56_far T x x (by omega), p56_far T x (x - 1) (by omega), p56_far T (x + 1) x (by omega), p56_far (T + 1) x x (by omega)]
    exact p56_farD T x hT hx0 h

theorem p56_stepO (T : ℤ) (hT : 0 ≤ T) :
    p56_stp (p56_pat T (0 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) (p56_pat T (1 : ℤ) (0 : ℤ)) = p56_pat (T + 1) (0 : ℤ) (0 : ℤ) := by
  rcases (by omega : T < 53 ∨ 53 ≤ T) with h2 | h2
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hT
    exact p56_winO t (by omega)
  · exact p56_lateO T hT h2

theorem p56_succ (t : ℕ) (x y : ℤ) : state 491 (t + 1) x y =
    p56_stp (state 491 t x y) (state 491 t (x - 1) y) (state 491 t (x + 1) y) (state 491 t x (y - 1))
      (state 491 t x (y + 1)) := rfl

theorem p56_zero (x y : ℤ) : state 491 0 x y = decide (x = 0 ∧ y = 0) := rfl

theorem p56_ev (t : ℕ) (x y : ℤ) (c l r d u : Bool)
    (hc : state 491 t x y = c) (hl : state 491 t (x - 1) y = l) (hr : state 491 t (x + 1) y = r)
    (hd : state 491 t x (y - 1) = d) (hu : state 491 t x (y + 1) = u) :
    state 491 (t + 1) x y = p56_stp c l r d u := by
  subst hc hl hr hd hu
  rfl

theorem p56_slr : ∀ c l r d u : Bool, p56_stp c l r d u = p56_stp c r l d u := by decide

theorem p56_sdu : ∀ c l r d u : Bool, p56_stp c l r d u = p56_stp c l r u d := by decide

theorem p56_stt : ∀ c l r d u : Bool, p56_stp c l r d u = p56_stp c d u l r := by decide

/-- Reflection `y ↦ -y`. -/
theorem p56_symy (n : ℕ) : ∀ x y : ℤ, state 491 n x (-y) = state 491 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p56_zero, p56_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 491 n x (-y - 1) = state 491 n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state 491 n x (-y + 1) = state 491 n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [p56_succ, p56_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    exact p56_sdu _ _ _ _ _

/-- Reflection `x ↦ -x`. -/
theorem p56_symx (n : ℕ) : ∀ x y : ℤ, state 491 n (-x) y = state 491 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p56_zero, p56_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 491 n (-x - 1) y = state 491 n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state 491 n (-x + 1) y = state 491 n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [p56_succ, p56_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    exact p56_slr _ _ _ _ _

/-- Reflection in the diagonal. -/
theorem p56_symt (n : ℕ) : ∀ x y : ℤ, state 491 n y x = state 491 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p56_zero, p56_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    rw [p56_succ, p56_succ, ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
    exact p56_stt _ _ _ _ _

theorem p56_pat0 (x y : ℤ) (h0 : 0 ≤ y) (h1 : y ≤ x) : p56_pat 0 x y = decide (x = 0 ∧ y = 0) := by
  rcases (by omega : x ≤ 6 ∨ 7 ≤ x) with h | h
  · obtain ⟨xn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
    obtain ⟨yn, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact p56_k0 xn (by omega) yn (by omega) (by omega)
  · have e : p56_pat 0 x y = false := p56_pfF 0 x y h (by
      delta p56_FF p56_Exc p56_Wake p56_Tex p56_Str
      exact fun hh => hh.2.elim (fun h1 => absurd h1.1 (by omega)) (fun h2 => absurd h2.2 (by omega)))
    rw [e]
    exact (decide_eq_false (by omega)).symm

/-- The pattern is the automaton, on the octant `0 ≤ y ≤ x` (the rest follows by the symmetries). -/
theorem p56_oct (t : ℕ) : ∀ x y : ℤ, 0 ≤ y → y ≤ x → state 491 t x y = p56_pat (t : ℤ) x y := by
  induction t with
  | zero =>
    intro x y h0 h1
    rw [p56_zero, Nat.cast_zero, p56_pat0 x y h0 h1]
  | succ t ih =>
    intro x y h0 h1
    have hT : (0 : ℤ) ≤ (t : ℤ) := by omega
    rcases (by omega : (0 < y ∧ y < x) ∨ (y = 0 ∧ 0 < x) ∨ (0 < y ∧ y = x) ∨ (x = 0 ∧ y = 0)) with h | h | h | h
    · rw [p56_ev t x y _ _ _ _ _ (ih x y (by omega) (by omega)) (ih (x - 1) y (by omega) (by omega))
        (ih (x + 1) y (by omega) (by omega)) (ih x (y - 1) (by omega) (by omega))
        (ih x (y + 1) (by omega) (by omega)), Nat.cast_succ]
      exact p56_stepI (t : ℤ) x y hT h.1 h.2
    · obtain ⟨hy, hx⟩ := h
      subst hy
      have hd : state 491 t x (0 - 1) = p56_pat (t : ℤ) x 1 := by
        rw [show (0 : ℤ) - 1 = -1 by norm_num, p56_symy t x 1]
        exact ih x 1 (by omega) (by omega)
      have hu : state 491 t x (0 + 1) = p56_pat (t : ℤ) x 1 := by
        rw [show (0 : ℤ) + 1 = 1 by norm_num]
        exact ih x 1 (by omega) (by omega)
      rw [p56_ev t x 0 _ _ _ _ _ (ih x 0 (by omega) (by omega)) (ih (x - 1) 0 (by omega) (by omega))
        (ih (x + 1) 0 (by omega) (by omega)) hd hu, Nat.cast_succ]
      exact p56_stepA (t : ℤ) x hT hx
    · obtain ⟨hy, hxy⟩ := h
      have key : ∀ z : ℤ, 0 < z → state 491 (t + 1) z z = p56_pat ((t : ℤ) + 1) z z := by
        intro z hz
        have hl : state 491 t (z - 1) z = p56_pat (t : ℤ) z (z - 1) := by
          rw [p56_symt t z (z - 1)]
          exact ih z (z - 1) (by omega) (by omega)
        have hu : state 491 t z (z + 1) = p56_pat (t : ℤ) (z + 1) z := by
          rw [p56_symt t (z + 1) z]
          exact ih (z + 1) z (by omega) (by omega)
        rw [p56_ev t z z _ _ _ _ _ (ih z z (by omega) (by omega)) hl (ih (z + 1) z (by omega) (by omega))
          (ih z (z - 1) (by omega) (by omega)) hu]
        exact p56_stepD (t : ℤ) z hT hz
      rw [hxy, Nat.cast_succ]
      exact key x (by omega)
    · obtain ⟨hx, hy⟩ := h
      subst hx hy
      have hl : state 491 t (0 - 1) 0 = p56_pat (t : ℤ) 1 0 := by
        rw [show (0 : ℤ) - 1 = -1 by norm_num, p56_symx t 1 0]
        exact ih 1 0 (by omega) (by omega)
      have hr : state 491 t (0 + 1) 0 = p56_pat (t : ℤ) 1 0 := by
        rw [show (0 : ℤ) + 1 = 1 by norm_num]
        exact ih 1 0 (by omega) (by omega)
      have hd : state 491 t 0 (0 - 1) = p56_pat (t : ℤ) 1 0 := by
        rw [show (0 : ℤ) - 1 = -1 by norm_num, p56_symy t 0 1, p56_symt t 1 0]
        exact ih 1 0 (by omega) (by omega)
      have hu : state 491 t 0 (0 + 1) = p56_pat (t : ℤ) 1 0 := by
        rw [show (0 : ℤ) + 1 = 1 by norm_num, p56_symt t 1 0]
        exact ih 1 0 (by omega) (by omega)
      rw [p56_ev t 0 0 _ _ _ _ _ (ih 0 0 (by omega) (by omega)) hl hr hd hu, Nat.cast_succ]
      exact p56_stepO (t : ℤ) hT

theorem p56_axis (T e : ℤ) (h2 : 2 ≤ T) (h0 : 0 ≤ e) (h1 : e ≤ T) : p56_pat T e 0 = decide (p56_Ax T e) := by
  rcases (by omega : e ≤ 6 ∨ 7 ≤ e) with h | h
  · rcases (by omega : T < 26 ∨ 26 ≤ T) with hT | hT
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ T)
      obtain ⟨en, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact p56_kax t (by omega) en (by omega) (by omega) (by omega)
    · exact p56_axW T e h2 h0 h1 h hT
  · exact p56_axF T e h2 h0 h1 h

/-- The axis at stage `n ≥ 2`, left half. -/
theorem p56_rowL (n : ℕ) (hn : 2 ≤ n) (e : ℕ) (he : e ≤ n) :
    state 491 n (-(e : ℤ)) 0 = decide (p56_Ax (n : ℤ) (e : ℤ)) := by
  rw [p56_symx n (e : ℤ) 0, p56_oct n (e : ℤ) 0 (by omega) (by omega)]
  exact p56_axis (n : ℤ) (e : ℤ) (by omega) (by omega) (by omega)

/-- The axis at stage `n ≥ 2`, right half. -/
theorem p56_rowR (n : ℕ) (hn : 2 ≤ n) (e : ℕ) (he : e ≤ n) :
    state 491 n (e : ℤ) 0 = decide (p56_Ax (n : ℤ) (e : ℤ)) := by
  rw [p56_oct n (e : ℤ) 0 (by omega) (by omega)]
  exact p56_axis (n : ℤ) (e : ℤ) (by omega) (by omega) (by omega)

/-- The digit of weight `2 ^ e` at stage `n`. -/
def p56_D (n e : ℕ) : ℤ := if p56_Ax (n : ℤ) (e : ℤ) then (2 : ℤ) ^ e else 0

theorem p56_dig (n : ℕ) (hn : 2 ≤ n) : a n = ∑ e ∈ Finset.range (n + 1), p56_D n e := by
  have h : ∀ i ∈ Finset.range (n + 1),
      ((state 491 n ((i : ℤ) - n) 0).toNat : ℤ) * 2 ^ (n - i) = p56_D n (n - i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e1 : ((i : ℤ) - (n : ℤ)) = -(((n - i : ℕ)) : ℤ) := by omega
    rw [e1, p56_rowL n hn (n - i) (by omega)]
    unfold p56_D
    by_cases hA : p56_Ax (n : ℤ) ((n - i : ℕ) : ℤ)
    · rw [decide_eq_true hA, if_pos hA]
      simp
    · rw [decide_eq_false hA, if_neg hA]
      simp
  have hr : ∑ i ∈ Finset.range (n + 1), p56_D n (n - i) = ∑ k ∈ Finset.range (n + 1), p56_D n k := by
    rw [← Finset.sum_range_reflect (p56_D n) (n + 1)]
    rfl
  unfold a digits
  rw [Finset.sum_congr rfl h, hr]

theorem p56_geo (N : ℕ) : 1 * ∑ k ∈ Finset.range N, (2 : ℤ) ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Even stages from 2 on: all digits are 1. -/
theorem p56_aE (j : ℕ) : 1 * a (2 * j + 2) + 1 = 2 ^ (2 * j + 2 + 1) := by
  rw [p56_dig (2 * j + 2) (by omega)]
  have e : ∀ k ∈ Finset.range (2 * j + 2 + 1), p56_D (2 * j + 2) k = (2 : ℤ) ^ k := by
    intro k _
    have hA : p56_Ax ((2 * j + 2 : ℕ) : ℤ) ((k : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_pos hA]
  rw [Finset.sum_congr rfl e]
  exact p56_geo (2 * j + 2 + 1)

theorem p56_aE' (n j : ℕ) (h : n = 2 * j + 2) : 1 * a n + 1 = 2 ^ (n + 1) := by
  subst h
  exact p56_aE j

def p56_G (e : ℕ) : ℤ := if e % 2 = 0 ∧ e ≠ 0 then (2 : ℤ) ^ e else 0

theorem p56_galt (m : ℕ) : 3 * ∑ k ∈ Finset.range (2 * m + 2), p56_G k + 4 = 2 ^ (2 * m + 2) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have g1 : p56_G (2 * m + 2) = (2 : ℤ) ^ (2 * m + 2) := by
      unfold p56_G
      rw [if_pos (⟨by omega, by omega⟩ : (2 * m + 2) % 2 = 0 ∧ 2 * m + 2 ≠ 0)]
    have g2 : p56_G (2 * m + 2 + 1) = 0 := by
      unfold p56_G
      rw [if_neg (by omega : ¬((2 * m + 2 + 1) % 2 = 0 ∧ 2 * m + 2 + 1 ≠ 0))]
    have e : (2 : ℤ) ^ (2 * (m + 1) + 2) = 4 * 2 ^ (2 * m + 2) := by ring
    rw [e, show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, g1, g2]
    linarith

theorem p56_aO7 (i : ℕ) : 3 * a (4 * i + 7) + 4 = 2 ^ (4 * i + 4) + 3 * 2 ^ (4 * i + 6) := by
  rw [p56_dig (4 * i + 7) (by omega)]
  have e : ∀ k ∈ Finset.range (4 * i + 4), p56_D (4 * i + 7) k = p56_G k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hc : k % 2 = 0 ∧ k ≠ 0
    · have hA : p56_Ax ((4 * i + 7 : ℕ) : ℤ) ((k : ℕ) : ℤ) := by
        delta p56_Ax
        omega
      unfold p56_D p56_G
      rw [if_pos hA, if_pos hc]
    · have hA : ¬p56_Ax ((4 * i + 7 : ℕ) : ℤ) ((k : ℕ) : ℤ) := by
        delta p56_Ax
        omega
      unfold p56_D p56_G
      rw [if_neg hA, if_neg hc]
  have t0 : p56_D (4 * i + 7) (4 * i + 4) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 7 : ℕ) : ℤ) ((4 * i + 4 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  have t1 : p56_D (4 * i + 7) (4 * i + 4 + 1) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 7 : ℕ) : ℤ) ((4 * i + 4 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  have t2 : p56_D (4 * i + 7) (4 * i + 4 + 1 + 1) = (2 : ℤ) ^ (4 * i + 4 + 1 + 1) := by
    have hA : p56_Ax ((4 * i + 7 : ℕ) : ℤ) ((4 * i + 4 + 1 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_pos hA]
  have t3 : p56_D (4 * i + 7) (4 * i + 4 + 1 + 1 + 1) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 7 : ℕ) : ℤ) ((4 * i + 4 + 1 + 1 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  rw [show 4 * i + 7 + 1 = 4 * i + 4 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl e, t0, t1, t2, t3]
  have hg := p56_galt (2 * i + 1)
  rw [show 2 * (2 * i + 1) + 2 = 4 * i + 4 by ring] at hg
  have p1 : (2 : ℤ) ^ (4 * i + 4 + 1 + 1) = 4 * 2 ^ (4 * i + 4) := by ring
  have p2 : (2 : ℤ) ^ (4 * i + 6) = 4 * 2 ^ (4 * i + 4) := by ring
  linarith

theorem p56_aO7' (n i : ℕ) (h : n = 4 * i + 7) : 3 * a n + 4 = 2 ^ (4 * i + 4) + 3 * 2 ^ (4 * i + 6) := by
  subst h
  exact p56_aO7 i


theorem p56_aO9 (i : ℕ) : 3 * a (4 * i + 9) + 4 = 2 ^ (4 * i + 4) + 3 * 2 ^ (4 * i + 8) := by
  rw [p56_dig (4 * i + 9) (by omega)]
  have e : ∀ k ∈ Finset.range (4 * i + 4), p56_D (4 * i + 9) k = p56_G k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hc : k % 2 = 0 ∧ k ≠ 0
    · have hA : p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((k : ℕ) : ℤ) := by
        delta p56_Ax
        omega
      unfold p56_D p56_G
      rw [if_pos hA, if_pos hc]
    · have hA : ¬p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((k : ℕ) : ℤ) := by
        delta p56_Ax
        omega
      unfold p56_D p56_G
      rw [if_neg hA, if_neg hc]
  have t0 : p56_D (4 * i + 9) (4 * i + 4) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((4 * i + 4 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  have t1 : p56_D (4 * i + 9) (4 * i + 4 + 1) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((4 * i + 4 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  have t2 : p56_D (4 * i + 9) (4 * i + 4 + 1 + 1) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((4 * i + 4 + 1 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  have t3 : p56_D (4 * i + 9) (4 * i + 4 + 1 + 1 + 1) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((4 * i + 4 + 1 + 1 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  have t4 : p56_D (4 * i + 9) (4 * i + 4 + 1 + 1 + 1 + 1) = (2 : ℤ) ^ (4 * i + 4 + 1 + 1 + 1 + 1) := by
    have hA : p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((4 * i + 4 + 1 + 1 + 1 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_pos hA]
  have t5 : p56_D (4 * i + 9) (4 * i + 4 + 1 + 1 + 1 + 1 + 1) = 0 := by
    have hA : ¬p56_Ax ((4 * i + 9 : ℕ) : ℤ) ((4 * i + 4 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) := by
      delta p56_Ax
      omega
    unfold p56_D
    rw [if_neg hA]
  rw [show 4 * i + 9 + 1 = 4 * i + 4 + 1 + 1 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl e, t0, t1, t2, t3, t4, t5]
  have hg := p56_galt (2 * i + 1)
  rw [show 2 * (2 * i + 1) + 2 = 4 * i + 4 by ring] at hg
  have p1 : (2 : ℤ) ^ (4 * i + 4 + 1 + 1 + 1 + 1) = 16 * 2 ^ (4 * i + 4) := by ring
  have p2 : (2 : ℤ) ^ (4 * i + 8) = 16 * 2 ^ (4 * i + 4) := by ring
  linarith

theorem p56_aO9' (n i : ℕ) (h : n = 4 * i + 9) : 3 * a n + 4 = 2 ^ (4 * i + 4) + 3 * 2 ^ (4 * i + 8) := by
  subst h
  exact p56_aO9 i


theorem p56_rec (m : ℕ) : a (m + 12) = a (m + 10) + 16 * a (m + 8) - 16 * a (m + 6) := by
  obtain ⟨i, hi⟩ : ∃ i, m = 4 * i ∨ m = 4 * i + 1 ∨ m = 4 * i + 2 ∨ m = 4 * i + 3 := ⟨m / 4, by omega⟩
  rcases hi with rfl | rfl | rfl | rfl
  · have h1 := p56_aE' (4 * i + 12) (2 * i + 5) (by omega)
    have h2 := p56_aE' (4 * i + 10) (2 * i + 4) (by omega)
    have h3 := p56_aE' (4 * i + 8) (2 * i + 3) (by omega)
    have h4 := p56_aE' (4 * i + 6) (2 * i + 2) (by omega)
    have q1 : (2 : ℤ) ^ (4 * i + 12 + 1) = 64 * 2 ^ (4 * i + 6 + 1) := by ring
    have q2 : (2 : ℤ) ^ (4 * i + 10 + 1) = 16 * 2 ^ (4 * i + 6 + 1) := by ring
    have q3 : (2 : ℤ) ^ (4 * i + 8 + 1) = 4 * 2 ^ (4 * i + 6 + 1) := by ring
    linarith
  · have h1 := p56_aO9' (4 * i + 1 + 12) (i + 1) (by omega)
    have h2 := p56_aO7' (4 * i + 1 + 10) (i + 1) (by omega)
    have h3 := p56_aO9' (4 * i + 1 + 8) (i) (by omega)
    have h4 := p56_aO7' (4 * i + 1 + 6) (i) (by omega)
    have q1 : (2 : ℤ) ^ (4 * (i + 1) + 4) = 16 * 2 ^ (4 * i + 4) := by ring
    have q2 : (2 : ℤ) ^ (4 * (i + 1) + 8) = 256 * 2 ^ (4 * i + 4) := by ring
    have q3 : (2 : ℤ) ^ (4 * (i + 1) + 6) = 64 * 2 ^ (4 * i + 4) := by ring
    have q4 : (2 : ℤ) ^ (4 * i + 8) = 16 * 2 ^ (4 * i + 4) := by ring
    have q5 : (2 : ℤ) ^ (4 * i + 6) = 4 * 2 ^ (4 * i + 4) := by ring
    linarith
  · have h1 := p56_aE' (4 * i + 2 + 12) (2 * i + 6) (by omega)
    have h2 := p56_aE' (4 * i + 2 + 10) (2 * i + 5) (by omega)
    have h3 := p56_aE' (4 * i + 2 + 8) (2 * i + 4) (by omega)
    have h4 := p56_aE' (4 * i + 2 + 6) (2 * i + 3) (by omega)
    have q1 : (2 : ℤ) ^ (4 * i + 2 + 12 + 1) = 64 * 2 ^ (4 * i + 2 + 6 + 1) := by ring
    have q2 : (2 : ℤ) ^ (4 * i + 2 + 10 + 1) = 16 * 2 ^ (4 * i + 2 + 6 + 1) := by ring
    have q3 : (2 : ℤ) ^ (4 * i + 2 + 8 + 1) = 4 * 2 ^ (4 * i + 2 + 6 + 1) := by ring
    linarith
  · have h1 := p56_aO7' (4 * i + 3 + 12) (i + 2) (by omega)
    have h2 := p56_aO9' (4 * i + 3 + 10) (i + 1) (by omega)
    have h3 := p56_aO7' (4 * i + 3 + 8) (i + 1) (by omega)
    have h4 := p56_aO9' (4 * i + 3 + 6) (i) (by omega)
    have q1 : (2 : ℤ) ^ (4 * (i + 2) + 4) = 256 * 2 ^ (4 * i + 4) := by ring
    have q2 : (2 : ℤ) ^ (4 * (i + 2) + 6) = 1024 * 2 ^ (4 * i + 4) := by ring
    have q3 : (2 : ℤ) ^ (4 * (i + 1) + 4) = 16 * 2 ^ (4 * i + 4) := by ring
    have q4 : (2 : ℤ) ^ (4 * (i + 1) + 8) = 256 * 2 ^ (4 * i + 4) := by ring
    have q5 : (2 : ℤ) ^ (4 * (i + 1) + 6) = 64 * 2 ^ (4 * i + 4) := by ring
    have q6 : (2 : ℤ) ^ (4 * i + 8) = 16 * 2 ^ (4 * i + 4) := by ring
    linarith

theorem p56_a0 : a 0 = 1 := by decide +kernel

theorem p56_a1 : a 1 = 1 := by decide +kernel

theorem p56_a2 : a 2 = 7 := by
  rw [p56_dig 2 (by norm_num)]
  decide +kernel

theorem p56_a3 : a 3 = 4 := by
  rw [p56_dig 3 (by norm_num)]
  decide +kernel

theorem p56_a4 : a 4 = 31 := by
  rw [p56_dig 4 (by norm_num)]
  decide +kernel

theorem p56_a5 : a 5 = 16 := by
  rw [p56_dig 5 (by norm_num)]
  decide +kernel

theorem p56_a6 : a 6 = 127 := by
  rw [p56_dig 6 (by norm_num)]
  decide +kernel

theorem p56_a7 : a 7 = 68 := by
  rw [p56_dig 7 (by norm_num)]
  decide +kernel

theorem p56_a8 : a 8 = 511 := by
  rw [p56_dig 8 (by norm_num)]
  decide +kernel

theorem p56_a9 : a 9 = 260 := by
  rw [p56_dig 9 (by norm_num)]
  decide +kernel

theorem p56_a10 : a 10 = 2047 := by
  rw [p56_dig 10 (by norm_num)]
  decide +kernel

theorem p56_a11 : a 11 = 1108 := by
  rw [p56_dig 11 (by norm_num)]
  decide +kernel

end A282654Corrected

open OMA.S_oeis_a282654_c2 A282654Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282654_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have e1 : m + 12 - 2 = m + 10 := by omega
    have e2 : m + 12 - 4 = m + 8 := by omega
    have e3 : m + 12 - 6 = m + 6 := by omega
    rw [e1, e2, e3]
    exact p56_rec m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) : ℤ⟦X⟧) =
        1 - X ^ 2 - C 16 * X ^ 4 + C 16 * X ^ 6 := by
      rw [← hC 16]
      ring
    have h2 : (1 + X + 6 * X ^ 2 + 3 * X ^ 3 + 8 * X ^ 4 - 4 * X ^ 5 + 4 * X ^ 7 + 16 * X ^ 11 : ℤ⟦X⟧) =
        1 + X ^ 1 + C 6 * X ^ 2 + C 3 * X ^ 3 + C 8 * X ^ 4 - C 4 * X ^ 5 + C 4 * X ^ 7 + C 16 * X ^ 11 := by
      rw [← hC 6, ← hC 3, ← hC 8, ← hC 4, ← hC 16]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one,
      mul_left_comm (PowerSeries.mk a) (C 16) (X ^ 4),
      mul_left_comm (PowerSeries.mk a) (C 16) (X ^ 6)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 12 with h | h
    · interval_cases n <;> simp [p56_a0, p56_a1, p56_a2, p56_a3, p56_a4, p56_a5, p56_a6, p56_a7, p56_a8, p56_a9, p56_a10, p56_a11]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have e1 : m + 12 - 2 = m + 10 := by omega
      have e2 : m + 12 - 4 = m + 8 := by omega
      have e3 : m + 12 - 6 = m + 6 := by omega
      simp only [e1, e2, e3]
      have hr := p56_rec m
      simp
      linarith


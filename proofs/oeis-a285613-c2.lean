import OMAStatements.S_oeis_a285613_c2
import Mathlib

namespace OMA.OEISA285613C2

open OMA.S_oeis_a285613_c2

open OMA.S_oeis_a285613_c2

open PowerSeries

def tb (c : Bool) (N : ℕ) : Bool := Nat.testBit 62 (c.toNat + 2 * N)

def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tb (s x y) ((s (x - 1) y).toNat + (s (x + 1) y).toNat + (s x (y - 1)).toNat + (s x (y + 1)).toNat)

theorem tb_cong (f g : ℕ → ℕ → Bool)
    {c1 c2 l1 l2 r1 r2 d1 d2 u1 u2 o1 o2 c1' c2' l1' l2' r1' r2' d1' d2' u1' u2' o1' o2' : ℕ}
    (e : tb (f c1' c2') ((f l1' l2').toNat + (f r1' r2').toNat + (f d1' d2').toNat +
      (f u1' u2').toNat) = g o1' o2')
    (h1 : c1 = c1') (h2 : c2 = c2') (h3 : l1 = l1') (h4 : l2 = l2') (h5 : r1 = r1')
    (h6 : r2 = r2') (h7 : d1 = d1') (h8 : d2 = d2') (h9 : u1 = u1') (h10 : u2 = u2')
    (h11 : o1 = o1') (h12 : o2 = o2') :
    tb (f c1 c2) ((f l1 l2).toNat + (f r1 r2).toNat + (f d1 d2).toNat + (f u1 u2).toNat) =
      g o1 o2 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact e

theorem tb_perm (c o : Bool) (a b p q : ℕ) (h : tb c (a + b + p + q) = o) :
    tb c (p + q + a + b) = o := by
  rwa [show p + q + a + b = a + b + p + q by omega]

theorem tb_swap12 (c o : Bool) (a b p q : ℕ) (h : tb c (a + b + p + q) = o) :
    tb c (b + a + p + q) = o := by
  rwa [show b + a + p + q = a + b + p + q by omega]

theorem tb_swap34 (c o : Bool) (a b p q : ℕ) (h : tb c (a + b + p + q) = o) :
    tb c (a + b + q + p) = o := by
  rwa [show a + b + q + p = a + b + p + q by omega]

theorem core (f g : ℕ → ℕ → Bool)
    (h0 : tb (f 0 0) ((f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat) = g 0 0)
    (hax : ∀ d : ℕ, tb (f (d + 1) 0) ((f d 0).toNat + (f (d + 2) 0).toNat + (f (d + 2) 1).toNat + (f (d + 2) 1).toNat) = g (d + 1) 0)
    (hdiag : ∀ m : ℕ, tb (f (2 * m + 2) (m + 1)) ((f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat + (f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat) = g (2 * m + 2) (m + 1))
    (hoff : ∀ m k : ℕ, tb (f (2 * m + 3 + k) (m + 1)) ((f (2 * m + 2 + k) (m + 1)).toNat + (f (2 * m + 4 + k) (m + 1)).toNat + (f (2 * m + 2 + k) m).toNat + (f (2 * m + 4 + k) (m + 2)).toNat) = g (2 * m + 3 + k) (m + 1))
    (X Y X' Y' : ℕ) (hX : (X = 0 ∧ X' = 1) ∨ (1 ≤ X ∧ X' + 1 = X))
    (hY : (Y = 0 ∧ Y' = 1) ∨ (1 ≤ Y ∧ Y' + 1 = Y)) :
    tb (f (X + Y) (min X Y)) ((f (X' + Y) (min X' Y)).toNat + (f (X + 1 + Y) (min (X + 1) Y)).toNat +
      (f (X + Y') (min X Y')).toNat + (f (X + (Y + 1)) (min X (Y + 1))).toNat) =
      g (X + Y) (min X Y) := by
  rcases (by omega : (X = 0 ∧ Y = 0) ∨ (Y = 0 ∧ 1 ≤ X) ∨ (X = 0 ∧ 1 ≤ Y) ∨ (X = Y ∧ 1 ≤ X) ∨
    (1 ≤ Y ∧ Y < X) ∨ (1 ≤ X ∧ X < Y)) with h | h | h | h | h | h
  · exact tb_cong f g h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tb_cong f g (hax (X - 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine tb_perm _ _ _ _ _ _ ?_
    exact tb_cong f g (hax (Y - 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tb_cong f g (hdiag (X - 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tb_cong f g (hoff (Y - 1) (X - Y - 1)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine tb_perm _ _ _ _ _ _ ?_
    exact tb_cong f g (hoff (X - 1) (Y - X - 1)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem radial2 (f g : ℕ → ℕ → Bool)
    (h0 : tb (f 0 0) ((f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat + (f 1 0).toNat) = g 0 0)
    (hax : ∀ d : ℕ, tb (f (d + 1) 0) ((f d 0).toNat + (f (d + 2) 0).toNat + (f (d + 2) 1).toNat + (f (d + 2) 1).toNat) = g (d + 1) 0)
    (hdiag : ∀ m : ℕ, tb (f (2 * m + 2) (m + 1)) ((f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat + (f (2 * m + 1) m).toNat + (f (2 * m + 3) (m + 1)).toNat) = g (2 * m + 2) (m + 1))
    (hoff : ∀ m k : ℕ, tb (f (2 * m + 3 + k) (m + 1)) ((f (2 * m + 2 + k) (m + 1)).toNat + (f (2 * m + 4 + k) (m + 1)).toNat + (f (2 * m + 2 + k) m).toNat + (f (2 * m + 4 + k) (m + 2)).toNat) = g (2 * m + 3 + k) (m + 1)) :
    stp (fun x y => f (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)) =
      fun x y => g (x.natAbs + y.natAbs) (min x.natAbs y.natAbs) := by
  funext x y
  show tb (f (x.natAbs + y.natAbs) (min x.natAbs y.natAbs))
    ((f ((x - 1).natAbs + y.natAbs) (min (x - 1).natAbs y.natAbs)).toNat +
      (f ((x + 1).natAbs + y.natAbs) (min (x + 1).natAbs y.natAbs)).toNat +
      (f (x.natAbs + (y - 1).natAbs) (min x.natAbs (y - 1).natAbs)).toNat +
      (f (x.natAbs + (y + 1).natAbs) (min x.natAbs (y + 1).natAbs)).toNat) =
    g (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [show (x + 1).natAbs = x.natAbs + 1 by omega, show (y + 1).natAbs = y.natAbs + 1 by omega]
    exact core f g h0 hax hdiag hoff x.natAbs y.natAbs (x - 1).natAbs (y - 1).natAbs
      (by omega) (by omega)
  · rw [show (x + 1).natAbs = x.natAbs + 1 by omega, show (y - 1).natAbs = y.natAbs + 1 by omega]
    exact tb_swap34 _ _ _ _ _ _ (core f g h0 hax hdiag hoff x.natAbs y.natAbs (x - 1).natAbs
      (y + 1).natAbs (by omega) (by omega))
  · rw [show (x - 1).natAbs = x.natAbs + 1 by omega, show (y + 1).natAbs = y.natAbs + 1 by omega]
    exact tb_swap12 _ _ _ _ _ _ (core f g h0 hax hdiag hoff x.natAbs y.natAbs (x + 1).natAbs
      (y - 1).natAbs (by omega) (by omega))
  · rw [show (x - 1).natAbs = x.natAbs + 1 by omega, show (y - 1).natAbs = y.natAbs + 1 by omega]
    exact tb_swap12 _ _ _ _ _ _ (tb_swap34 _ _ _ _ _ _ (core f g h0 hax hdiag hoff x.natAbs
      y.natAbs (x + 1).natAbs (y + 1).natAbs (by omega) (by omega)))

/-- A pattern with one value on the axes (m = 0) and another off them. -/
def pat (A O : ℕ → Prop) [DecidablePred A] [DecidablePred O] : ℕ → ℕ → Bool
  | d, 0 => decide (A d)
  | d, _ + 1 => decide (O d)

theorem pat_eq (A O : ℕ → Prop) [DecidablePred A] [DecidablePred O] (d m : ℕ) :
    pat A O d m = if m = 0 then decide (A d) else decide (O d) := by
  cases m <;> rfl


def P0 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))
    (fun d => d ≤ (4 * j) ∧ (d % 2 = 0 ∨ (4 * j) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

def P1 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
    (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

def P2 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
    (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

def P3 (j : ℕ) : ℤ → ℤ → Bool :=
  fun x y => pat (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
    (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)) (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)

theorem H0_0 (j : ℕ) :
    tb (decide (0 = (4 * j) ∨ 0 + 1 = (4 * j) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j)))) ((decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat +
      (decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat +
      (decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat +
      (decide (1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)))).toNat) =
      decide (0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1))) := by
  by_cases h0 : 0 = (4 * j) ∨ 0 + 1 = (4 * j) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j) ∨ 1 + 1 = (4 * j) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_0 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j) ∨ (d + 1) + 1 = (4 * j) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j)))) ((decide (d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))).toNat +
      (decide ((d + 2) = (4 * j) ∨ (d + 2) + 1 = (4 * j) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j)))).toNat +
      (decide ((d + 2) ≤ (4 * j) ∧ ((d + 2) % 2 = 0 ∨ (4 * j) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j) ∧ ((d + 2) % 2 = 0 ∨ (4 * j) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1))) := by
  by_cases h0 : (d + 1) = (4 * j) ∨ (d + 1) + 1 = (4 * j) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j) ∨ (d + 2) + 1 = (4 * j) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j) ∧ ((d + 2) % 2 = 0 ∨ (4 * j) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_0 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j) ∨ (2 * 0 + 1) + 1 = (4 * j) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j) ∨ (2 * 0 + 1) + 1 = (4 * j) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j) ∨ (2 * 0 + 1) + 1 = (4 * j) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_0 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_0 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j) ∨ (2 * 0 + 2 + k) + 1 = (4 * j) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j) ∨ (2 * 0 + 2 + k) + 1 = (4 * j) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_0 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_0 (j : ℕ) : stp (P0 j) = P1 j :=
  radial2 (pat (fun d => d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))
      (fun d => d ≤ (4 * j) ∧ (d % 2 = 0 ∨ (4 * j) < d + 2)))
    (pat (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
      (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)))  (H0_0 j) (HAX_0 j)
    (fun m => by
      cases m with
      | zero => exact HD0_0 j
      | succ m => exact HD1_0 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_0 j k
      | succ m => exact HO1_0 j m k)

theorem H0_1 (j : ℕ) :
    tb (decide (0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)))) ((decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat +
      (decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat +
      (decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat +
      (decide (1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)))).toNat) =
      decide (0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2))) := by
  by_cases h0 : 0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j + 1) ∨ 1 + 1 = (4 * j + 1) ∨ 1 + 4 = (4 * j + 1) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_1 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1)))) ((decide (d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((d + 2) = (4 * j + 1) ∨ (d + 2) + 1 = (4 * j + 1) ∨ (d + 2) + 4 = (4 * j + 1) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((d + 2) ≤ (4 * j + 1) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 1) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j + 1) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 1) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2))) := by
  by_cases h0 : (d + 1) = (4 * j + 1) ∨ (d + 1) + 1 = (4 * j + 1) ∨ (d + 1) + 4 = (4 * j + 1) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j + 1) ∨ (d + 2) + 1 = (4 * j + 1) ∨ (d + 2) + 4 = (4 * j + 1) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j + 1) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 1) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_1 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j + 1) ∨ (2 * 0 + 1) + 1 = (4 * j + 1) ∨ (2 * 0 + 1) + 4 = (4 * j + 1) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 1) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j + 1) ∨ (2 * 0 + 1) + 1 = (4 * j + 1) ∨ (2 * 0 + 1) + 4 = (4 * j + 1) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 1) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j + 1) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j + 1) ∨ (2 * 0 + 1) + 1 = (4 * j + 1) ∨ (2 * 0 + 1) + 4 = (4 * j + 1) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j + 1) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_1 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_1 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 1) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 7 ≤ (4 * j + 1)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j + 1) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 1) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 1) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 7 ≤ (4 * j + 1)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_1 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j + 1) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 1) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_1 (j : ℕ) : stp (P1 j) = P2 j :=
  radial2 (pat (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
      (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)))
    (pat (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
      (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)))  (H0_1 j) (HAX_1 j)
    (fun m => by
      cases m with
      | zero => exact HD0_1 j
      | succ m => exact HD1_1 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_1 j k
      | succ m => exact HO1_1 j m k)

theorem H0_2 (j : ℕ) :
    tb (decide (0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)))) ((decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat +
      (decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat +
      (decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat +
      (decide (1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)))).toNat) =
      decide (0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3))) := by
  by_cases h0 : 0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j + 2) ∨ 1 + 1 = (4 * j + 2) ∨ 1 + 4 = (4 * j + 2) ∨ 1 + 5 = (4 * j + 2) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_2 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2)))) ((decide (d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((d + 2) = (4 * j + 2) ∨ (d + 2) + 1 = (4 * j + 2) ∨ (d + 2) + 4 = (4 * j + 2) ∨ (d + 2) + 5 = (4 * j + 2) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((d + 2) ≤ (4 * j + 2) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 2) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j + 2) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 2) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3))) := by
  by_cases h0 : (d + 1) = (4 * j + 2) ∨ (d + 1) + 1 = (4 * j + 2) ∨ (d + 1) + 4 = (4 * j + 2) ∨ (d + 1) + 5 = (4 * j + 2) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j + 2) ∨ (d + 2) + 1 = (4 * j + 2) ∨ (d + 2) + 4 = (4 * j + 2) ∨ (d + 2) + 5 = (4 * j + 2) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j + 2) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 2) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_2 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j + 2) ∨ (2 * 0 + 1) + 1 = (4 * j + 2) ∨ (2 * 0 + 1) + 4 = (4 * j + 2) ∨ (2 * 0 + 1) + 5 = (4 * j + 2) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 2) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j + 2) ∨ (2 * 0 + 1) + 1 = (4 * j + 2) ∨ (2 * 0 + 1) + 4 = (4 * j + 2) ∨ (2 * 0 + 1) + 5 = (4 * j + 2) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 2) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j + 2) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j + 2) ∨ (2 * 0 + 1) + 1 = (4 * j + 2) ∨ (2 * 0 + 1) + 4 = (4 * j + 2) ∨ (2 * 0 + 1) + 5 = (4 * j + 2) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j + 2) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_2 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_2 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 5 = (4 * j + 2) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j + 2)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j + 2) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 4 = (4 * j + 2) ∨ (2 * 0 + 2 + k) + 5 = (4 * j + 2) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 6 ≤ (4 * j + 2)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_2 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j + 2) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 2) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_2 (j : ℕ) : stp (P2 j) = P3 j :=
  radial2 (pat (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
      (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)))
    (pat (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
      (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)))  (H0_2 j) (HAX_2 j)
    (fun m => by
      cases m with
      | zero => exact HD0_2 j
      | succ m => exact HD1_2 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_2 j k
      | succ m => exact HO1_2 j m k)

theorem H0_3 (j : ℕ) :
    tb (decide (0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)))) ((decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat +
      (decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat +
      (decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat +
      (decide (1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)))).toNat) =
      decide (0 = (4 * (j + 1)) ∨ 0 + 1 = (4 * (j + 1)) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * (j + 1)))) := by
  by_cases h0 : 0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 = (4 * j + 3) ∨ 1 + 1 = (4 * j + 3) ∨ (1 % 2 = 0 ∧ 2 ≤ 1 ∧ 1 + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 0 = (4 * (j + 1)) ∨ 0 + 1 = (4 * (j + 1)) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * (j + 1))) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  first | rfl | (exfalso; omega)

theorem HAX_3 (j d : ℕ) :
    tb (decide ((d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3)))) ((decide (d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((d + 2) = (4 * j + 3) ∨ (d + 2) + 1 = (4 * j + 3) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((d + 2) ≤ (4 * j + 3) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 3) < (d + 2) + 2))).toNat +
      (decide ((d + 2) ≤ (4 * j + 3) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 3) < (d + 2) + 2))).toNat) =
      decide ((d + 1) = (4 * (j + 1)) ∨ (d + 1) + 1 = (4 * (j + 1)) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * (j + 1)))) := by
  by_cases h0 : (d + 1) = (4 * j + 3) ∨ (d + 1) + 1 = (4 * j + 3) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (d + 2) = (4 * j + 3) ∨ (d + 2) + 1 = (4 * j + 3) ∨ ((d + 2) % 2 = 0 ∧ 2 ≤ (d + 2) ∧ (d + 2) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (d + 2) ≤ (4 * j + 3) ∧ ((d + 2) % 2 = 0 ∨ (4 * j + 3) < (d + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (d + 1) = (4 * (j + 1)) ∨ (d + 1) + 1 = (4 * (j + 1)) ∨ ((d + 1) % 2 = 0 ∧ 2 ≤ (d + 1) ∧ (d + 1) + 6 ≤ (4 * (j + 1))) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HD0_3 (j : ℕ) :
    tb (decide ((2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2))) ((decide ((2 * 0 + 1) = (4 * j + 3) ∨ (2 * 0 + 1) + 1 = (4 * j + 3) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 3) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3) + 2))).toNat +
      (decide ((2 * 0 + 1) = (4 * j + 3) ∨ (2 * 0 + 1) + 1 = (4 * j + 3) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((2 * 0 + 3) ≤ (4 * j + 3) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3) + 2))).toNat) =
      decide ((2 * 0 + 2) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 2) + 2)) := by
  by_cases h0 : (2 * 0 + 2) ≤ (4 * j + 3) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 1) = (4 * j + 3) ∨ (2 * 0 + 1) + 1 = (4 * j + 3) ∨ ((2 * 0 + 1) % 2 = 0 ∧ 2 ≤ (2 * 0 + 1) ∧ (2 * 0 + 1) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 3) ≤ (4 * j + 3) ∧ ((2 * 0 + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HD1_3 (j m : ℕ) :
    tb (decide ((2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2))) ((decide ((2 * (m + 1) + 1) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3) + 2))).toNat +
      (decide ((2 * (m + 1) + 1) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 1) + 2))).toNat +
      (decide ((2 * (m + 1) + 3) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3) + 2))).toNat) =
      decide ((2 * (m + 1) + 2) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 2) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 2) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 1) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 1) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 1) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 3) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 2) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 2) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 2) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem HO0_3 (j k : ℕ) :
    tb (decide ((2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2))) ((decide ((2 * 0 + 2 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2 + k) + 2))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 4 + k) + 2))).toNat +
      (decide ((2 * 0 + 2 + k) = (4 * j + 3) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 3) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 5 ≤ (4 * j + 3)))).toNat +
      (decide ((2 * 0 + 4 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 4 + k) + 2))).toNat) =
      decide ((2 * 0 + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 3 + k) + 2)) := by
  by_cases h0 : (2 * 0 + 3 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * 0 + 2 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * 0 + 4 + k) ≤ (4 * j + 3) ∧ ((2 * 0 + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * 0 + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * 0 + 2 + k) = (4 * j + 3) ∨ (2 * 0 + 2 + k) + 1 = (4 * j + 3) ∨ ((2 * 0 + 2 + k) % 2 = 0 ∧ 2 ≤ (2 * 0 + 2 + k) ∧ (2 * 0 + 2 + k) + 5 ≤ (4 * j + 3)) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : (2 * 0 + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * 0 + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * 0 + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  first | rfl | (exfalso; omega)

theorem HO1_3 (j m k : ℕ) :
    tb (decide ((2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2))) ((decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 4 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 2 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2 + k) + 2))).toNat +
      (decide ((2 * (m + 1) + 4 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 4 + k) + 2))).toNat) =
      decide ((2 * (m + 1) + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 3 + k) + 2)) := by
  by_cases h0 : (2 * (m + 1) + 3 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (2 * (m + 1) + 2 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 2 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 2 + k) + 2) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (2 * (m + 1) + 4 + k) ≤ (4 * j + 3) ∧ ((2 * (m + 1) + 4 + k) % 2 = 0 ∨ (4 * j + 3) < (2 * (m + 1) + 4 + k) + 2) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : (2 * (m + 1) + 3 + k) ≤ (4 * (j + 1)) ∧ ((2 * (m + 1) + 3 + k) % 2 = 0 ∨ (4 * (j + 1)) < (2 * (m + 1) + 3 + k) + 2) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  first | rfl | (exfalso; omega)

theorem T_3 (j : ℕ) : stp (P3 j) = P0 (j + 1) :=
  radial2 (pat (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
      (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)))
    (pat (fun d => d = (4 * (j + 1)) ∨ d + 1 = (4 * (j + 1)) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * (j + 1))))
      (fun d => d ≤ (4 * (j + 1)) ∧ (d % 2 = 0 ∨ (4 * (j + 1)) < d + 2)))  (H0_3 j) (HAX_3 j)
    (fun m => by
      cases m with
      | zero => exact HD0_3 j
      | succ m => exact HD1_3 j m)
    (fun m k => by
      cases m with
      | zero => exact HO0_3 j k
      | succ m => exact HO1_3 j m k)

theorem state_succ (n : ℕ) : state (n + 1) = stp (state n) := by
  funext x y
  rfl

theorem s0 : state (4 * 0) = P0 0 := by
  funext x y
  show decide (x = 0 ∧ y = 0) = pat _ _ (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)
  rw [pat_eq]
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    rfl
  · rw [decide_eq_false hxy]
    split_ifs with h
    · exact (decide_eq_false (fun hh => by
        rcases hh with h1 | h1 | ⟨_, h1, _⟩ <;> omega)).symm
    · exact (decide_eq_false (fun hh => by
        obtain ⟨h1, _⟩ := hh
        omega)).symm

theorem st_four (j : ℕ) (h : state (4 * j) = P0 j) :
    state (4 * j + 1) = P1 j ∧ state (4 * j + 2) = P2 j ∧ state (4 * j + 3) = P3 j ∧
      state (4 * (j + 1)) = P0 (j + 1) := by
  have h1 : state (4 * j + 1) = P1 j := by
    rw [state_succ, h, T_0]
  have e2 : state (4 * j + 2) = stp (state (4 * j + 1)) := state_succ (4 * j + 1)
  have h2 : state (4 * j + 2) = P2 j := by
    rw [e2, h1, T_1]
  have e3 : state (4 * j + 3) = stp (state (4 * j + 2)) := state_succ (4 * j + 2)
  have h3 : state (4 * j + 3) = P3 j := by
    rw [e3, h2, T_2]
  have e4 : state (4 * (j + 1)) = stp (state (4 * j + 3)) := state_succ (4 * j + 3)
  have h4 : state (4 * (j + 1)) = P0 (j + 1) := by
    rw [e4, h3, T_3]
  exact ⟨h1, h2, h3, h4⟩

theorem st0 (j : ℕ) : state (4 * j) = P0 j := by
  induction j with
  | zero => exact s0
  | succ j ih => exact (st_four j ih).2.2.2

theorem st1 (j : ℕ) : state (4 * j + 1) = P1 j := (st_four j (st0 j)).1

theorem st2 (j : ℕ) : state (4 * j + 2) = P2 j := (st_four j (st0 j)).2.1

theorem st3 (j : ℕ) : state (4 * j + 3) = P3 j := (st_four j (st0 j)).2.2.1

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of_diag (n : ℕ) (A O : ℕ → Prop) [DecidablePred A] [DecidablePred O]
    (h : state n = fun x y => pat A O (x.natAbs + y.natAbs) (min x.natAbs y.natAbs)) :
    a n = ∑ k ∈ Finset.range (n + 1), (if k = 0 then (if A 0 then (10 : ℤ) ^ (n - k) else 0)
      else (if O (k + k) then (10 : ℤ) ^ (n - k) else 0)) := by
  unfold a
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  show ((pat A O ((i : ℤ).natAbs + (i : ℤ).natAbs)
    (min (i : ℤ).natAbs (i : ℤ).natAbs)).toNat : ℤ) * 10 ^ (n - i) = _
  rw [show (i : ℤ).natAbs = i by omega, Nat.min_self, pat_eq]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl]
    exact toNat_decide_mul _ _
  · rw [if_neg h0, if_neg h0]
    exact toNat_decide_mul _ _

theorem aD_0 (j : ℕ) : a (4 * j) =
    ∑ k ∈ Finset.range ((4 * j) + 1), (if k = 0 then
      (if 0 = (4 * j) ∨ 0 + 1 = (4 * j) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j)) then (10 : ℤ) ^ ((4 * j) - k) else 0)
      else (if (k + k) ≤ (4 * j) ∧ ((k + k) % 2 = 0 ∨ (4 * j) < (k + k) + 2) then (10 : ℤ) ^ ((4 * j) - k) else 0)) :=
  a_of_diag (4 * j) (fun d => d = (4 * j) ∨ d + 1 = (4 * j) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j)))
    (fun d => d ≤ (4 * j) ∧ (d % 2 = 0 ∨ (4 * j) < d + 2)) (st0 j)

theorem aD_1 (j : ℕ) : a (4 * j + 1) =
    ∑ k ∈ Finset.range ((4 * j + 1) + 1), (if k = 0 then
      (if 0 = (4 * j + 1) ∨ 0 + 1 = (4 * j + 1) ∨ 0 + 4 = (4 * j + 1) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 7 ≤ (4 * j + 1)) then (10 : ℤ) ^ ((4 * j + 1) - k) else 0)
      else (if (k + k) ≤ (4 * j + 1) ∧ ((k + k) % 2 = 0 ∨ (4 * j + 1) < (k + k) + 2) then (10 : ℤ) ^ ((4 * j + 1) - k) else 0)) :=
  a_of_diag (4 * j + 1) (fun d => d = (4 * j + 1) ∨ d + 1 = (4 * j + 1) ∨ d + 4 = (4 * j + 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 7 ≤ (4 * j + 1)))
    (fun d => d ≤ (4 * j + 1) ∧ (d % 2 = 0 ∨ (4 * j + 1) < d + 2)) (st1 j)

theorem aD_2 (j : ℕ) : a (4 * j + 2) =
    ∑ k ∈ Finset.range ((4 * j + 2) + 1), (if k = 0 then
      (if 0 = (4 * j + 2) ∨ 0 + 1 = (4 * j + 2) ∨ 0 + 4 = (4 * j + 2) ∨ 0 + 5 = (4 * j + 2) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 6 ≤ (4 * j + 2)) then (10 : ℤ) ^ ((4 * j + 2) - k) else 0)
      else (if (k + k) ≤ (4 * j + 2) ∧ ((k + k) % 2 = 0 ∨ (4 * j + 2) < (k + k) + 2) then (10 : ℤ) ^ ((4 * j + 2) - k) else 0)) :=
  a_of_diag (4 * j + 2) (fun d => d = (4 * j + 2) ∨ d + 1 = (4 * j + 2) ∨ d + 4 = (4 * j + 2) ∨ d + 5 = (4 * j + 2) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 6 ≤ (4 * j + 2)))
    (fun d => d ≤ (4 * j + 2) ∧ (d % 2 = 0 ∨ (4 * j + 2) < d + 2)) (st2 j)

theorem aD_3 (j : ℕ) : a (4 * j + 3) =
    ∑ k ∈ Finset.range ((4 * j + 3) + 1), (if k = 0 then
      (if 0 = (4 * j + 3) ∨ 0 + 1 = (4 * j + 3) ∨ (0 % 2 = 0 ∧ 2 ≤ 0 ∧ 0 + 5 ≤ (4 * j + 3)) then (10 : ℤ) ^ ((4 * j + 3) - k) else 0)
      else (if (k + k) ≤ (4 * j + 3) ∧ ((k + k) % 2 = 0 ∨ (4 * j + 3) < (k + k) + 2) then (10 : ℤ) ^ ((4 * j + 3) - k) else 0)) :=
  a_of_diag (4 * j + 3) (fun d => d = (4 * j + 3) ∨ d + 1 = (4 * j + 3) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d + 5 ≤ (4 * j + 3)))
    (fun d => d ≤ (4 * j + 3) ∧ (d % 2 = 0 ∨ (4 * j + 3) < d + 2)) (st3 j)

theorem aU (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1),
    (if k = 0 then (if n ≤ 1 then (10 : ℤ) ^ (n - k) else 0)
      else (if k + k ≤ n then (10 : ℤ) ^ (n - k) else 0)) := by
  obtain ⟨j, hj⟩ : ∃ j, n = 4 * j ∨ n = 4 * j + 1 ∨ n = 4 * j + 2 ∨ n = 4 * j + 3 :=
    ⟨n / 4, by omega⟩
  rcases hj with rfl | rfl | rfl | rfl
  · rw [aD_0 j]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hk0 : k = 0
    · rw [if_pos hk0, if_pos hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
    · rw [if_neg hk0, if_neg hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
  · rw [aD_1 j]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hk0 : k = 0
    · rw [if_pos hk0, if_pos hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
    · rw [if_neg hk0, if_neg hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
  · rw [aD_2 j]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hk0 : k = 0
    · rw [if_pos hk0, if_pos hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
    · rw [if_neg hk0, if_neg hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
  · rw [aD_3 j]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hk0 : k = 0
    · rw [if_pos hk0, if_pos hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl
    · rw [if_neg hk0, if_neg hk0]
      exact if_congr ⟨fun hh => by omega, fun hh => by omega⟩ rfl rfl

def TT (n j : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (if j ≤ i then 10 ^ (n - i) else 0)

theorem TT_eq : ∀ n j : ℕ, j ≤ n + 1 → 9 * TT n j + 1 = 10 ^ (n + 1 - j) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    unfold TT
    rw [Finset.sum_range_one]
    rcases (by omega : j = 0 ∨ j = 1) with h | h <;> subst h <;> simp
  | succ n ih =>
    intro j hj
    by_cases hj' : j = n + 2
    · subst hj'
      have h0 : TT (n + 1) (n + 2) = 0 := by
        unfold TT
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        exact if_neg (by omega)
      have e : 10 ^ (n + 1 + 1 - (n + 2)) = 1 := by
        rw [show n + 1 + 1 - (n + 2) = 0 by omega, pow_zero]
      omega
    · have hstep : TT (n + 1) j = 10 * TT n j + 1 := by
        unfold TT
        rw [Finset.sum_range_succ, if_pos (show j ≤ n + 1 by omega), Nat.sub_self, pow_zero,
          Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases h : j ≤ i
        · rw [if_pos h, if_pos h, show n + 1 - i = (n - i) + 1 by omega, pow_succ]
          ring
        · simp [h]
      have h1 := ih j (by omega)
      have e : 10 ^ (n + 1 + 1 - j) = 10 ^ (n + 1 - j) * 10 := by
        rw [show n + 1 + 1 - j = (n + 1 - j) + 1 by omega, pow_succ]
      omega

theorem TTz (n j : ℕ) : ((TT n j : ℕ) : ℤ) =
    ∑ i ∈ Finset.range (n + 1), (if j ≤ i then (10 : ℤ) ^ (n - i) else 0) := by
  unfold TT
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem a_diff (n : ℕ) (hn : 2 ≤ n) : a n = (TT n 1 : ℤ) - (TT n (n / 2 + 1) : ℤ) := by
  rw [aU, TTz, TTz, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hk0 : k = 0
  · rw [if_pos hk0, if_neg (show ¬ n ≤ 1 by omega), if_neg (show ¬ 1 ≤ k by omega),
      if_neg (show ¬ n / 2 + 1 ≤ k by omega)]
    ring
  · rw [if_neg hk0, if_pos (show 1 ≤ k by omega)]
    by_cases h2 : k + k ≤ n
    · rw [if_pos h2, if_neg (show ¬ n / 2 + 1 ≤ k by omega)]
      ring
    · rw [if_neg h2, if_pos (show n / 2 + 1 ≤ k by omega)]
      ring

theorem nine (n : ℕ) (hn : 2 ≤ n) : 9 * a n = 10 ^ n - 10 ^ (n - n / 2) := by
  have h1 := TT_eq n 1 (by omega)
  have h2 := TT_eq n (n / 2 + 1) (by omega)
  rw [show n + 1 - 1 = n by omega] at h1
  rw [show n + 1 - (n / 2 + 1) = n - n / 2 by omega] at h2
  have h1' : (9 : ℤ) * (TT n 1 : ℤ) + 1 = 10 ^ n := by exact_mod_cast h1
  have h2' : (9 : ℤ) * (TT n (n / 2 + 1) : ℤ) + 1 = 10 ^ (n - n / 2) := by exact_mod_cast h2
  rw [a_diff n hn]
  linarith

theorem a0 : a 0 = 1 := by
  rw [aU]
  norm_num [Finset.sum_range_succ]

theorem a1 : a 1 = 10 := by
  rw [aU]
  norm_num [Finset.sum_range_succ]

theorem a2 : a 2 = 10 := by
  rw [aU]
  norm_num [Finset.sum_range_succ]

theorem a3 : a 3 = 100 := by
  rw [aU]
  norm_num [Finset.sum_range_succ]

theorem a4 : a 4 = 1100 := by
  rw [aU]
  norm_num [Finset.sum_range_succ]

theorem rec5 (n : ℕ) (hn : 4 < n) : a n = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3) := by
  rcases Nat.even_or_odd' n with ⟨i, hi | hi⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 6 := ⟨i - 3, by omega⟩
    have h0 := nine (2 * m + 6) (by omega)
    have h1 := nine (2 * m + 5) (by omega)
    have h2 := nine (2 * m + 4) (by omega)
    have h3 := nine (2 * m + 3) (by omega)
    rw [show 2 * m + 6 - (2 * m + 6) / 2 = m + 3 by omega] at h0
    rw [show 2 * m + 5 - (2 * m + 5) / 2 = m + 3 by omega] at h1
    rw [show 2 * m + 4 - (2 * m + 4) / 2 = m + 2 by omega] at h2
    rw [show 2 * m + 3 - (2 * m + 3) / 2 = m + 2 by omega] at h3
    rw [show 2 * m + 6 - 1 = 2 * m + 5 by omega, show 2 * m + 6 - 2 = 2 * m + 4 by omega,
      show 2 * m + 6 - 3 = 2 * m + 3 by omega]
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
    linear_combination h0 - 10 * h1 - 10 * h2 + 100 * h3
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 5 := ⟨i - 2, by omega⟩
    have h0 := nine (2 * m + 5) (by omega)
    have h1 := nine (2 * m + 4) (by omega)
    have h2 := nine (2 * m + 3) (by omega)
    have h3 := nine (2 * m + 2) (by omega)
    rw [show 2 * m + 5 - (2 * m + 5) / 2 = m + 3 by omega] at h0
    rw [show 2 * m + 4 - (2 * m + 4) / 2 = m + 2 by omega] at h1
    rw [show 2 * m + 3 - (2 * m + 3) / 2 = m + 2 by omega] at h2
    rw [show 2 * m + 2 - (2 * m + 2) / 2 = m + 1 by omega] at h3
    rw [show 2 * m + 5 - 1 = 2 * m + 4 by omega, show 2 * m + 5 - 2 = 2 * m + 3 by omega,
      show 2 * m + 5 - 3 = 2 * m + 2 by omega]
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
    linear_combination h0 - 10 * h1 - 10 * h2 + 100 * h3

def CF (n : ℕ) : Prop :=
    a n - 10 * (if 1 ≤ n then a (n - 1) else 0) - 10 * (if 2 ≤ n then a (n - 2) else 0)
        + 100 * (if 3 ≤ n then a (n - 3) else 0)
      = (if n = 0 then 1 else 0) - 100 * (if n = 2 then 1 else 0)
        + 1000 * (if n = 4 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk a * ((1 - 10 * X) * (1 - 10 * X ^ 2)) =
      (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ) := by
  have e1 : PowerSeries.mk a * ((1 - 10 * X) * (1 - 10 * X ^ 2))
      = PowerSeries.mk a - (10 : ℕ) • (PowerSeries.mk a * X ^ 1)
        - (10 : ℕ) • (PowerSeries.mk a * X ^ 2)
        + (100 : ℕ) • (PowerSeries.mk a * X ^ 3) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ)
      = 1 - (100 : ℕ) • X ^ 2 + (1000 : ℕ) • X ^ 4 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [a0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [a0, a1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [a0, a1, a2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [a0, a1, a2, a3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [a1, a2, a3, a4]

theorem cf_ge (n : ℕ) (hn : 5 ≤ n) : CF n := by
  unfold CF
  have h := rec5 n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 2 by omega),
    if_neg (show ¬ n = 4 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with h | h | h | h | h | h
  · subst h
    exact cf0
  · subst h
    exact cf1
  · subst h
    exact cf2
  · subst h
    exact cf3
  · subst h
    exact cf4
  · exact cf_ge n h

theorem main' : 
    (PowerSeries.mk a * ((1 - 10 * X) * (1 - 10 * X ^ 2)) =
      (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (10 ^ n - 10 ^ (n / 2)) / 9) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10 ^ ((n + 1) / 2)) / 9) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3))
    := by
  refine ⟨gf_lemma cf_all, ?_, ?_, ?_⟩
  · intro n hn he
    have h : (9 : ℚ) * (a n : ℚ) = 10 ^ n - 10 ^ (n - n / 2) := by
      exact_mod_cast nine n (by omega)
    rw [show n - n / 2 = n / 2 by omega] at h
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn ho
    have h : (9 : ℚ) * (a n : ℚ) = 10 ^ n - 10 ^ (n - n / 2) := by
      exact_mod_cast nine n (by omega)
    rw [show n - n / 2 = (n + 1) / 2 by omega] at h
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn
    exact rec5 n hn

end OMA.OEISA285613C2

theorem OMA.solution : type_of% @OMA.S_oeis_a285613_c2.main := by
  exact OMA.OEISA285613C2.main'

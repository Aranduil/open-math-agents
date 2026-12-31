import OMAStatements.S_oeis_a283645_c2
import Mathlib

namespace OMA.OEISA283645C2

open OMA.S_oeis_a283645_c2

open OMA.S_oeis_a283645_c2

open PowerSeries

def tb (c l r d u : Bool) : Bool :=
  Nat.testBit 694 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem state_succ (n : ℕ) (x y : ℤ) : state 694 (n + 1) x y =
    tb (state 694 n x y) (state 694 n (x - 1) y) (state 694 n (x + 1) y) (state 694 n x (y - 1))
      (state 694 n x (y + 1)) := rfl

theorem tb_swap : ∀ c l r d u : Bool, tb c l r u d = tb c l r d u := by decide

theorem tb_swap' : ∀ c l r d u : Bool, tb c r l d u = tb c l r d u := by decide

theorem sym_y : ∀ (n : ℕ) (x y : ℤ), state 694 n x (-y) = state 694 n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (x = 0 ∧ -y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih (x - 1) y, ih (x + 1) y,
      show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, ih x (y + 1), ih x (y - 1)]
    exact tb_swap _ _ _ _ _

theorem sym_x : ∀ (n : ℕ) (x y : ℤ), state 694 n (-x) y = state 694 n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih x (y - 1), ih x (y + 1),
      show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, ih (x + 1) y, ih (x - 1) y]
    exact tb_swap' _ _ _ _ _

theorem toT {p : Prop} [Decidable p] {b : Bool} (h : b = decide p) (hp : p) : b = true := by
  rw [h]
  exact decide_eq_true hp

theorem toF {p : Prop} [Decidable p] {b : Bool} (h : b = decide p) (hp : ¬ p) : b = false := by
  rw [h]
  exact decide_eq_false hp

theorem goT {p : Prop} [Decidable p] {b : Bool} (hp : p) (h : b = true) : b = decide p := by
  rw [h]
  exact (decide_eq_true hp).symm

theorem goF {p : Prop} [Decidable p] {b : Bool} (hp : ¬ p) (h : b = false) : b = decide p := by
  rw [h]
  exact (decide_eq_false hp).symm

def S (n j x : ℕ) : Bool := state 694 n (x : ℤ) (j : ℤ)

theorem S_step (n j x xl xr jd ju : ℕ) (hl : xl + 1 = x ∨ (x = 0 ∧ xl = 1)) (hr : xr = x + 1)
    (hd : jd + 1 = j ∨ (j = 0 ∧ jd = 1)) (hu : ju = j + 1) :
    S (n + 1) j x = tb (S n j x) (S n j xl) (S n j xr) (S n jd x) (S n ju x) := by
  have e1 : state 694 n ((x : ℤ) - 1) (j : ℤ) = S n j xl := by
    rcases hl with h | ⟨h1, h2⟩
    · rw [show (x : ℤ) - 1 = (xl : ℤ) by omega]
      rfl
    · rw [show (x : ℤ) - 1 = -((xl : ℕ) : ℤ) by omega, sym_x]
      rfl
  have e2 : state 694 n ((x : ℤ) + 1) (j : ℤ) = S n j xr := by
    rw [show (x : ℤ) + 1 = (xr : ℤ) by omega]
    rfl
  have e3 : state 694 n (x : ℤ) ((j : ℤ) - 1) = S n jd x := by
    rcases hd with h | ⟨h1, h2⟩
    · rw [show (j : ℤ) - 1 = (jd : ℤ) by omega]
      rfl
    · rw [show (j : ℤ) - 1 = -((jd : ℕ) : ℤ) by omega, sym_y]
      rfl
  have e4 : state 694 n (x : ℤ) ((j : ℤ) + 1) = S n ju x := by
    rw [show (j : ℤ) + 1 = (ju : ℤ) by omega]
    rfl
  show state 694 (n + 1) (x : ℤ) (j : ℤ) = _
  rw [state_succ, e1, e2, e3, e4]
  rfl

theorem ext_all : ∀ (n x j : ℕ), n + 1 ≤ x + j → S n j x = false := by
  intro n
  induction n with
  | zero =>
    intro x j h
    show decide ((x : ℤ) = 0 ∧ (j : ℤ) = 0) = false
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x j h
    obtain ⟨xl, hl⟩ : ∃ xl : ℕ, xl + 1 = x ∨ (x = 0 ∧ xl = 1) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · exact ⟨1, Or.inr ⟨h0, rfl⟩⟩
      · exact ⟨x - 1, Or.inl (by omega)⟩
    obtain ⟨jd, hd⟩ : ∃ jd : ℕ, jd + 1 = j ∨ (j = 0 ∧ jd = 1) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact ⟨1, Or.inr ⟨h0, rfl⟩⟩
      · exact ⟨j - 1, Or.inl (by omega)⟩
    rw [S_step n j x xl (x + 1) jd (j + 1) hl rfl hd rfl, ih x j (by omega), ih xl j (by omega),
      ih (x + 1) j (by omega), ih x jd (by omega), ih x (j + 1) (by omega)]
    rfl

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

def tabS (rows : List ℕ) (s x y : ℕ) : Bool :=
  decide (x + y ≤ s) && Nat.testBit (rows.getD y 0) x

def tabZ (rows : List ℕ) (s : ℕ) (X Y : ℤ) : Bool := tabS rows s X.natAbs Y.natAbs

def stepf (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tb (f x y) (f (x - 1) y) (f (x + 1) y) (f x (y - 1)) (f x (y + 1))

theorem state_abs (n : ℕ) (X Y : ℤ) : state 694 n X Y = S n Y.natAbs X.natAbs := by
  have hx : ∀ Y' : ℤ, state 694 n X Y' = state 694 n (X.natAbs : ℤ) Y' := by
    intro Y'
    rcases Int.natAbs_eq X with h | h
    · rw [← h]
    · have := sym_x n (X.natAbs : ℤ) Y'
      rw [← h] at this
      exact this
  have hy : ∀ X' : ℤ, state 694 n X' Y = state 694 n X' (Y.natAbs : ℤ) := by
    intro X'
    rcases Int.natAbs_eq Y with h | h
    · rw [← h]
    · have := sym_y n X' (Y.natAbs : ℤ)
      rw [← h] at this
      exact this
  rw [hx, hy]
  rfl

theorem fin0 : ∀ x : ℕ, x < 2 → ∀ y : ℕ, y < 2 → S 0 y x = tabS [1] 0 x y := by
  decide +kernel

theorem tabN0 (x y : ℕ) : S 0 y x = tabS [1] 0 x y := by
  by_cases h : x + y ≤ 0
  · exact fin0 x (by omega) y (by omega)
  · rw [ext_all 0 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF0 : state 694 0 = tabZ [1] 0 := by
  funext X Y
  rw [state_abs]
  exact tabN0 X.natAbs Y.natAbs

theorem fin1 : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 →
    stepf (tabZ [1] 0) (x : ℤ) (y : ℤ) =
      tabS [3, 1] 1 x y := by
  decide +kernel

theorem tabN1 (x y : ℕ) : S 1 y x = tabS [3, 1] 1 x y := by
  by_cases h : x + y ≤ 1
  · have e : S 1 y x = stepf (state 694 0) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF0]
    exact fin1 x (by omega) y (by omega)
  · rw [ext_all 1 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF1 : state 694 1 = tabZ [3, 1] 1 := by
  funext X Y
  rw [state_abs]
  exact tabN1 X.natAbs Y.natAbs

theorem fin2 : ∀ x : ℕ, x < 4 → ∀ y : ℕ, y < 4 →
    stepf (tabZ [3, 1] 1) (x : ℤ) (y : ℤ) =
      tabS [5, 2, 1] 2 x y := by
  decide +kernel

theorem tabN2 (x y : ℕ) : S 2 y x = tabS [5, 2, 1] 2 x y := by
  by_cases h : x + y ≤ 2
  · have e : S 2 y x = stepf (state 694 1) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF1]
    exact fin2 x (by omega) y (by omega)
  · rw [ext_all 2 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF2 : state 694 2 = tabZ [5, 2, 1] 2 := by
  funext X Y
  rw [state_abs]
  exact tabN2 X.natAbs Y.natAbs

theorem fin3 : ∀ x : ℕ, x < 5 → ∀ y : ℕ, y < 5 →
    stepf (tabZ [5, 2, 1] 2) (x : ℤ) (y : ℤ) =
      tabS [13, 6, 3, 1] 3 x y := by
  decide +kernel

theorem tabN3 (x y : ℕ) : S 3 y x = tabS [13, 6, 3, 1] 3 x y := by
  by_cases h : x + y ≤ 3
  · have e : S 3 y x = stepf (state 694 2) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF2]
    exact fin3 x (by omega) y (by omega)
  · rw [ext_all 3 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF3 : state 694 3 = tabZ [13, 6, 3, 1] 3 := by
  funext X Y
  rw [state_abs]
  exact tabN3 X.natAbs Y.natAbs

theorem fin4 : ∀ x : ℕ, x < 6 → ∀ y : ℕ, y < 6 →
    stepf (tabZ [13, 6, 3, 1] 3) (x : ℤ) (y : ℤ) =
      tabS [21, 14, 7, 2, 1] 4 x y := by
  decide +kernel

theorem tabN4 (x y : ℕ) : S 4 y x = tabS [21, 14, 7, 2, 1] 4 x y := by
  by_cases h : x + y ≤ 4
  · have e : S 4 y x = stepf (state 694 3) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF3]
    exact fin4 x (by omega) y (by omega)
  · rw [ext_all 4 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF4 : state 694 4 = tabZ [21, 14, 7, 2, 1] 4 := by
  funext X Y
  rw [state_abs]
  exact tabN4 X.natAbs Y.natAbs

theorem fin5 : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 →
    stepf (tabZ [21, 14, 7, 2, 1] 4) (x : ℤ) (y : ℤ) =
      tabS [53, 22, 15, 4, 3, 1] 5 x y := by
  decide +kernel

theorem tabN5 (x y : ℕ) : S 5 y x = tabS [53, 22, 15, 4, 3, 1] 5 x y := by
  by_cases h : x + y ≤ 5
  · have e : S 5 y x = stepf (state 694 4) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF4]
    exact fin5 x (by omega) y (by omega)
  · rw [ext_all 5 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF5 : state 694 5 = tabZ [53, 22, 15, 4, 3, 1] 5 := by
  funext X Y
  rw [state_abs]
  exact tabN5 X.natAbs Y.natAbs

theorem fin6 : ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
    stepf (tabZ [53, 22, 15, 4, 3, 1] 5) (x : ℤ) (y : ℤ) =
      tabS [93, 38, 23, 9, 5, 2, 1] 6 x y := by
  decide +kernel

theorem tabN6 (x y : ℕ) : S 6 y x = tabS [93, 38, 23, 9, 5, 2, 1] 6 x y := by
  by_cases h : x + y ≤ 6
  · have e : S 6 y x = stepf (state 694 5) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF5]
    exact fin6 x (by omega) y (by omega)
  · rw [ext_all 6 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF6 : state 694 6 = tabZ [93, 38, 23, 9, 5, 2, 1] 6 := by
  funext X Y
  rw [state_abs]
  exact tabN6 X.natAbs Y.natAbs

theorem fin7 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 →
    stepf (tabZ [93, 38, 23, 9, 5, 2, 1] 6) (x : ℤ) (y : ℤ) =
      tabS [205, 110, 55, 27, 12, 6, 3, 1] 7 x y := by
  decide +kernel

theorem tabN7 (x y : ℕ) : S 7 y x = tabS [205, 110, 55, 27, 12, 6, 3, 1] 7 x y := by
  by_cases h : x + y ≤ 7
  · have e : S 7 y x = stepf (state 694 6) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF6]
    exact fin7 x (by omega) y (by omega)
  · rw [ext_all 7 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF7 : state 694 7 = tabZ [205, 110, 55, 27, 12, 6, 3, 1] 7 := by
  funext X Y
  rw [state_abs]
  exact tabN7 X.natAbs Y.natAbs

theorem fin8 : ∀ x : ℕ, x < 10 → ∀ y : ℕ, y < 10 →
    stepf (tabZ [205, 110, 55, 27, 12, 6, 3, 1] 7) (x : ℤ) (y : ℤ) =
      tabS [349, 238, 119, 59, 29, 14, 7, 2, 1] 8 x y := by
  decide +kernel

theorem tabN8 (x y : ℕ) : S 8 y x = tabS [349, 238, 119, 59, 29, 14, 7, 2, 1] 8 x y := by
  by_cases h : x + y ≤ 8
  · have e : S 8 y x = stepf (state 694 7) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF7]
    exact fin8 x (by omega) y (by omega)
  · rw [ext_all 8 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF8 : state 694 8 = tabZ [349, 238, 119, 59, 29, 14, 7, 2, 1] 8 := by
  funext X Y
  rw [state_abs]
  exact tabN8 X.natAbs Y.natAbs

theorem fin9 : ∀ x : ℕ, x < 11 → ∀ y : ℕ, y < 11 →
    stepf (tabZ [349, 238, 119, 59, 29, 14, 7, 2, 1] 8) (x : ℤ) (y : ℤ) =
      tabS [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 x y := by
  decide +kernel

theorem tabN9 (x y : ℕ) : S 9 y x = tabS [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 x y := by
  by_cases h : x + y ≤ 9
  · have e : S 9 y x = stepf (state 694 8) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF8]
    exact fin9 x (by omega) y (by omega)
  · rw [ext_all 9 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF9 : state 694 9 = tabZ [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 := by
  funext X Y
  rw [state_abs]
  exact tabN9 X.natAbs Y.natAbs

theorem fin10 : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 →
    stepf (tabZ [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9) (x : ℤ) (y : ℤ) =
      tabS [1501, 622, 375, 251, 125, 62, 31, 9, 5, 2, 1] 10 x y := by
  decide +kernel

theorem tabN10 (x y : ℕ) : S 10 y x = tabS [1501, 622, 375, 251, 125, 62, 31, 9, 5, 2, 1] 10 x y := by
  by_cases h : x + y ≤ 10
  · have e : S 10 y x = stepf (state 694 9) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF9]
    exact fin10 x (by omega) y (by omega)
  · rw [ext_all 10 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF10 : state 694 10 = tabZ [1501, 622, 375, 251, 125, 62, 31, 9, 5, 2, 1] 10 := by
  funext X Y
  rw [state_abs]
  exact tabN10 X.natAbs Y.natAbs

theorem fin11 : ∀ x : ℕ, x < 13 → ∀ y : ℕ, y < 13 →
    stepf (tabZ [1501, 622, 375, 251, 125, 62, 31, 9, 5, 2, 1] 10) (x : ℤ) (y : ℤ) =
      tabS [3277, 1774, 887, 379, 252, 126, 63, 19, 12, 6, 3, 1] 11 x y := by
  decide +kernel

theorem tabN11 (x y : ℕ) : S 11 y x = tabS [3277, 1774, 887, 379, 252, 126, 63, 19, 12, 6, 3, 1] 11 x y := by
  by_cases h : x + y ≤ 11
  · have e : S 11 y x = stepf (state 694 10) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF10]
    exact fin11 x (by omega) y (by omega)
  · rw [ext_all 11 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF11 : state 694 11 = tabZ [3277, 1774, 887, 379, 252, 126, 63, 19, 12, 6, 3, 1] 11 := by
  funext X Y
  rw [state_abs]
  exact tabN11 X.natAbs Y.natAbs

theorem fin12 : ∀ x : ℕ, x < 14 → ∀ y : ℕ, y < 14 →
    stepf (tabZ [3277, 1774, 887, 379, 252, 126, 63, 19, 12, 6, 3, 1] 11) (x : ℤ) (y : ℤ) =
      tabS [5597, 3822, 1911, 635, 381, 254, 127, 35, 21, 14, 7, 2, 1] 12 x y := by
  decide +kernel

theorem tabN12 (x y : ℕ) : S 12 y x = tabS [5597, 3822, 1911, 635, 381, 254, 127, 35, 21, 14, 7, 2, 1] 12 x y := by
  by_cases h : x + y ≤ 12
  · have e : S 12 y x = stepf (state 694 11) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF11]
    exact fin12 x (by omega) y (by omega)
  · rw [ext_all 12 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF12 : state 694 12 = tabZ [5597, 3822, 1911, 635, 381, 254, 127, 35, 21, 14, 7, 2, 1] 12 := by
  funext X Y
  rw [state_abs]
  exact tabN12 X.natAbs Y.natAbs

theorem fin13 : ∀ x : ℕ, x < 15 → ∀ y : ℕ, y < 15 →
    stepf (tabZ [5597, 3822, 1911, 635, 381, 254, 127, 35, 21, 14, 7, 2, 1] 12) (x : ℤ) (y : ℤ) =
      tabS [13517, 5870, 3703, 1275, 892, 382, 255, 75, 48, 22, 15, 4, 3, 1] 13 x y := by
  decide +kernel

theorem tabN13 (x y : ℕ) : S 13 y x = tabS [13517, 5870, 3703, 1275, 892, 382, 255, 75, 48, 22, 15, 4, 3, 1] 13 x y := by
  by_cases h : x + y ≤ 13
  · have e : S 13 y x = stepf (state 694 12) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF12]
    exact fin13 x (by omega) y (by omega)
  · rw [ext_all 13 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF13 : state 694 13 = tabZ [13517, 5870, 3703, 1275, 892, 382, 255, 75, 48, 22, 15, 4, 3, 1] 13 := by
  funext X Y
  rw [state_abs]
  exact tabN13 X.natAbs Y.natAbs

theorem fin14 : ∀ x : ℕ, x < 16 → ∀ y : ℕ, y < 16 →
    stepf (tabZ [13517, 5870, 3703, 1275, 892, 382, 255, 75, 48, 22, 15, 4, 3, 1] 13) (x : ℤ) (y : ℤ) =
      tabS [24029, 10222, 6007, 2427, 1405, 638, 383, 131, 95, 38, 23, 9, 5, 2, 1] 14 x y := by
  decide +kernel

theorem tabN14 (x y : ℕ) : S 14 y x = tabS [24029, 10222, 6007, 2427, 1405, 638, 383, 131, 95, 38, 23, 9, 5, 2, 1] 14 x y := by
  by_cases h : x + y ≤ 14
  · have e : S 14 y x = stepf (state 694 13) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF13]
    exact fin14 x (by omega) y (by omega)
  · rw [ext_all 14 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF14 : state 694 14 = tabZ [24029, 10222, 6007, 2427, 1405, 638, 383, 131, 95, 38, 23, 9, 5, 2, 1] 14 := by
  funext X Y
  rw [state_abs]
  exact tabN14 X.natAbs Y.natAbs

theorem fin15 : ∀ x : ℕ, x < 17 → ∀ y : ℕ, y < 17 →
    stepf (tabZ [24029, 10222, 6007, 2427, 1405, 638, 383, 131, 95, 38, 23, 9, 5, 2, 1] 14) (x : ℤ) (y : ℤ) =
      tabS [52685, 28654, 14199, 7163, 3324, 1790, 895, 443, 207, 110, 55, 27, 12, 6, 3, 1] 15 x y := by
  decide +kernel

theorem tabN15 (x y : ℕ) : S 15 y x = tabS [52685, 28654, 14199, 7163, 3324, 1790, 895, 443, 207, 110, 55, 27, 12, 6, 3, 1] 15 x y := by
  by_cases h : x + y ≤ 15
  · have e : S 15 y x = stepf (state 694 14) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF14]
    exact fin15 x (by omega) y (by omega)
  · rw [ext_all 15 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF15 : state 694 15 = tabZ [52685, 28654, 14199, 7163, 3324, 1790, 895, 443, 207, 110, 55, 27, 12, 6, 3, 1] 15 := by
  funext X Y
  rw [state_abs]
  exact tabN15 X.natAbs Y.natAbs

theorem fin16 : ∀ x : ℕ, x < 18 → ∀ y : ℕ, y < 18 →
    stepf (tabZ [52685, 28654, 14199, 7163, 3324, 1790, 895, 443, 207, 110, 55, 27, 12, 6, 3, 1] 15) (x : ℤ) (y : ℤ) =
      tabS [89565, 61422, 30583, 15355, 7677, 3838, 1919, 955, 479, 238, 119, 59, 29, 14, 7, 2, 1] 16 x y := by
  decide +kernel

theorem tabN16 (x y : ℕ) : S 16 y x = tabS [89565, 61422, 30583, 15355, 7677, 3838, 1919, 955, 479, 238, 119, 59, 29, 14, 7, 2, 1] 16 x y := by
  by_cases h : x + y ≤ 16
  · have e : S 16 y x = stepf (state 694 15) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF15]
    exact fin16 x (by omega) y (by omega)
  · rw [ext_all 16 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF16 : state 694 16 = tabZ [89565, 61422, 30583, 15355, 7677, 3838, 1919, 955, 479, 238, 119, 59, 29, 14, 7, 2, 1] 16 := by
  funext X Y
  rw [state_abs]
  exact tabN16 X.natAbs Y.natAbs

theorem fin17 : ∀ x : ℕ, x < 19 → ∀ y : ℕ, y < 19 →
    stepf (tabZ [89565, 61422, 30583, 15355, 7677, 3838, 1919, 955, 479, 238, 119, 59, 29, 14, 7, 2, 1] 16) (x : ℤ) (y : ℤ) =
      tabS [216525, 94190, 63351, 31739, 15868, 7934, 3967, 1979, 991, 494, 247, 123, 60, 30, 15, 4, 3, 1] 17 x y := by
  decide +kernel

theorem tabN17 (x y : ℕ) : S 17 y x = tabS [216525, 94190, 63351, 31739, 15868, 7934, 3967, 1979, 991, 494, 247, 123, 60, 30, 15, 4, 3, 1] 17 x y := by
  by_cases h : x + y ≤ 17
  · have e : S 17 y x = stepf (state 694 16) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF16]
    exact fin17 x (by omega) y (by omega)
  · rw [ext_all 17 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF17 : state 694 17 = tabZ [216525, 94190, 63351, 31739, 15868, 7934, 3967, 1979, 991, 494, 247, 123, 60, 30, 15, 4, 3, 1] 17 := by
  funext X Y
  rw [state_abs]
  exact tabN17 X.natAbs Y.natAbs

theorem fin18 : ∀ x : ℕ, x < 20 → ∀ y : ℕ, y < 20 →
    stepf (tabZ [216525, 94190, 63351, 31739, 15868, 7934, 3967, 1979, 991, 494, 247, 123, 60, 30, 15, 4, 3, 1] 17) (x : ℤ) (y : ℤ) =
      tabS [384477, 159726, 96119, 64507, 32253, 16126, 8063, 4027, 2015, 1006, 503, 251, 125, 62, 31, 9, 5, 2, 1] 18 x y := by
  decide +kernel

theorem tabN18 (x y : ℕ) : S 18 y x = tabS [384477, 159726, 96119, 64507, 32253, 16126, 8063, 4027, 2015, 1006, 503, 251, 125, 62, 31, 9, 5, 2, 1] 18 x y := by
  by_cases h : x + y ≤ 18
  · have e : S 18 y x = stepf (state 694 17) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF17]
    exact fin18 x (by omega) y (by omega)
  · rw [ext_all 18 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF18 : state 694 18 = tabZ [384477, 159726, 96119, 64507, 32253, 16126, 8063, 4027, 2015, 1006, 503, 251, 125, 62, 31, 9, 5, 2, 1] 18 := by
  funext X Y
  rw [state_abs]
  exact tabN18 X.natAbs Y.natAbs

def R0_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n ∨ x = n)

def R0_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n)

def R0_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n)

def R0_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n)

def R1_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n)

def R1_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 1 = n)

def R1_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n)

def R1_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n)

def R2_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n)

def R2_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 1 = n)

def R2_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n)

def R2_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n)

def R3_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 1 = n ∨ x = n)

def R3_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n ∨ x + 1 = n)

def R3_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 3 = n ∨ x + 2 = n)

def R3_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 3 = n)

def R4_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n ∨ x = n)

def R4_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n)

def R4_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n)

def R4_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 3 = n)

def R5_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n)

def R5_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 1 = n)

def R5_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n)

def R5_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 3 = n)

def R6_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n)

def R6_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 1 = n)

def R6_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n)

def R6_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 3 = n)

def R7_0 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 1 = n ∨ x = n)

def R7_1 (n : ℕ) : Prop :=
  ∀ x : ℕ, S n 1 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n ∨ x + 1 = n)

def R7_2 (n : ℕ) : Prop :=
  ∀ x : ℕ, (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 5 = n ∨ x + 3 = n ∨ x + 2 = n)

def R7_3 (n : ℕ) : Prop :=
  ∀ x : ℕ, ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 3 x = decide ((1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ x + 4 = n ∨ x + 3 = n)

theorem tf0 : tb true false false false false = true := by decide

theorem tf1 : tb false true true true true = false := by decide

theorem tf2 : tb true true false true true = true := by decide

theorem tf3 : tb true false true true true = true := by decide

theorem tf4 : tb true true true true true = true := by decide

theorem tf5 : tb true true false false false = false := by decide

theorem tf6 : tb true false false true true = true := by decide

theorem tf7 : tb false true false false false = true := by decide

theorem tf8 : tb true false true false true = true := by decide

theorem tf9 : ∀ b1 : Bool, tb true true true true b1 = true := by decide

theorem tf10 : tb true true true false true = true := by decide

theorem tf11 : tb true true false true false = true := by decide

theorem tf12 : tb false true false true false = true := by decide

theorem tf13 : ∀ b1 : Bool, tb true true true false b1 = true := by decide

theorem tf14 : ∀ b1 b2 : Bool, tb true b1 true true b2 = true := by decide

theorem tf15 : ∀ b1 : Bool, tb true true false true b1 = true := by decide

theorem tf16 : ∀ b1 : Bool, tb false true true true b1 = false := by decide

theorem tf17 : ∀ b1 : Bool, tb true true b1 true true = true := by decide

theorem tf18 : ∀ b1 b2 : Bool, tb true true b1 true b2 = true := by decide

theorem tf19 : tb false false true true true = false := by decide

theorem tf20 : tb false true true false false = true := by decide

theorem tf21 : tb false true true false true = false := by decide

theorem tf22 : tb true false false true false = false := by decide

theorem tf23 : tb true true true false false = true := by decide

theorem tf24 : tb false true true true false = false := by decide

theorem tf25 : tb true false true false false = false := by decide

theorem tf26 : tb true false true true false = true := by decide

theorem step0_0_0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (_H2 : R0_2 n)
    (_H3 : R0_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step0_0_1 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (_H2 : R0_2 n)
    (_H3 : R0_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf6
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step0_0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    :
    (R1_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step0_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step0_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step0_1_0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (_H3 : R0_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step0_1_1 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (_H3 : R0_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step0_1 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    :
    (R1_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step0_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step0_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step0_2_0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (_H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step0_2_1 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (_H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    (x : ℕ) (_hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step0_2 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    :
    (R1_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step0_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step0_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step0_3_0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (_H0 : R0_0 n)
    (_H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step0_3_1 (n : ℕ) (hn : n % 8 = 0) (_h0 : 9 ≤ n)
    (_H0 : R0_0 n)
    (_H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step0_3 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    :
    (R1_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step0_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step0_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n)
    (H0 : R0_0 n)
    (H1 : R0_1 n)
    (H2 : R0_2 n)
    (H3 : R0_3 n)
    :
    (R1_0 (n + 1)) ∧
    (R1_1 (n + 1)) ∧
    (R1_2 (n + 1)) ∧
    (R1_3 (n + 1)) :=
  ⟨step0_0 n hn h0 H0 H1 H2 H3, step0_1 n hn h0 H0 H1 H2 H3, step0_2 n hn h0 H0 H1 H2 H3, step0_3 n hn h0 H0 H1 H2 H3⟩

theorem step1_0_0 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (_H2 : R1_2 n)
    (_H3 : R1_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step1_0_1 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (_H2 : R1_2 n)
    (_H3 : R1_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf6
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf20
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step1_0 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    :
    (R2_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step1_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step1_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step1_1_0 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (_H3 : R1_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step1_1_1 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (_H3 : R1_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf22
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step1_1 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    :
    (R2_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step1_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step1_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step1_2_0 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (_H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step1_2_1 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (_H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    (x : ℕ) (_hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step1_2 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    :
    (R2_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step1_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step1_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step1_3_0 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (_H0 : R1_0 n)
    (_H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step1_3_1 (n : ℕ) (hn : n % 8 = 1) (_h0 : 9 ≤ n)
    (_H0 : R1_0 n)
    (_H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step1_3 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    :
    (R2_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step1_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step1_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step1 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n)
    (H0 : R1_0 n)
    (H1 : R1_1 n)
    (H2 : R1_2 n)
    (H3 : R1_3 n)
    :
    (R2_0 (n + 1)) ∧
    (R2_1 (n + 1)) ∧
    (R2_2 (n + 1)) ∧
    (R2_3 (n + 1)) :=
  ⟨step1_0 n hn h0 H0 H1 H2 H3, step1_1 n hn h0 H0 H1 H2 H3, step1_2 n hn h0 H0 H1 H2 H3, step1_3 n hn h0 H0 H1 H2 H3⟩

theorem step2_0_0 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (_H2 : R2_2 n)
    (_H3 : R2_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step2_0_1 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (_H2 : R2_2 n)
    (_H3 : R2_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf23
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step2_0 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    :
    (R3_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step2_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step2_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step2_1_0 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (_H3 : R2_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step2_1_1 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (_H3 : R2_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step2_1 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    :
    (R3_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step2_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step2_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step2_2_0 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (_H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step2_2_1 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (_H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    (x : ℕ) (_hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step2_2 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    :
    (R3_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step2_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step2_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step2_3_0 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (_H0 : R2_0 n)
    (_H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step2_3_1 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (_H0 : R2_0 n)
    (_H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    (x : ℕ) (_hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goF (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toF (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step2_3 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    :
    (R3_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step2_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step2_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step2 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n)
    (H0 : R2_0 n)
    (H1 : R2_1 n)
    (H2 : R2_2 n)
    (H3 : R2_3 n)
    :
    (R3_0 (n + 1)) ∧
    (R3_1 (n + 1)) ∧
    (R3_2 (n + 1)) ∧
    (R3_3 (n + 1)) :=
  ⟨step2_0 n hn h0 H0 H1 H2 H3, step2_1 n hn h0 H0 H1 H2 H3, step2_2 n hn h0 H0 H1 H2 H3, step2_3 n hn h0 H0 H1 H2 H3⟩

theorem step3_0_0 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (_H2 : R3_2 n)
    (_H3 : R3_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step3_0_1 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (_H2 : R3_2 n)
    (_H3 : R3_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step3_0 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    :
    (R4_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step3_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step3_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step3_1_0 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (_H3 : R3_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step3_1_1 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (_H3 : R3_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step3_1 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    :
    (R4_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step3_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step3_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step3_2_0 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (_H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step3_2_1 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (_H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    (x : ℕ) (_hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toF (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf24
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step3_2 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    :
    (R4_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step3_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step3_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step3_3_0 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (_H0 : R3_0 n)
    (_H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step3_3_1 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (_H0 : R3_0 n)
    (_H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toF (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · exfalso
    omega
  · refine goF (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toF (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf22
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step3_3 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    :
    (R4_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step3_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step3_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step3 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n)
    (H0 : R3_0 n)
    (H1 : R3_1 n)
    (H2 : R3_2 n)
    (H3 : R3_3 n)
    :
    (R4_0 (n + 1)) ∧
    (R4_1 (n + 1)) ∧
    (R4_2 (n + 1)) ∧
    (R4_3 (n + 1)) :=
  ⟨step3_0 n hn h0 H0 H1 H2 H3, step3_1 n hn h0 H0 H1 H2 H3, step3_2 n hn h0 H0 H1 H2 H3, step3_3 n hn h0 H0 H1 H2 H3⟩

theorem step4_0_0 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (_H2 : R4_2 n)
    (_H3 : R4_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step4_0_1 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (_H2 : R4_2 n)
    (_H3 : R4_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf6
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step4_0 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    :
    (R5_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step4_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step4_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step4_1_0 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (_H3 : R4_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step4_1_1 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (_H3 : R4_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step4_1 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    :
    (R5_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step4_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step4_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step4_2_0 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (_H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step4_2_1 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (_H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · exfalso
    omega
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toF (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf25
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step4_2 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    :
    (R5_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step4_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step4_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step4_3_0 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (_H0 : R4_0 n)
    (_H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step4_3_1 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (_H0 : R4_0 n)
    (_H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega
  · exfalso
    omega
  · refine goF (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toF (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf22
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step4_3 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    :
    (R5_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step4_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step4_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step4 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n)
    (H0 : R4_0 n)
    (H1 : R4_1 n)
    (H2 : R4_2 n)
    (H3 : R4_3 n)
    :
    (R5_0 (n + 1)) ∧
    (R5_1 (n + 1)) ∧
    (R5_2 (n + 1)) ∧
    (R5_3 (n + 1)) :=
  ⟨step4_0 n hn h0 H0 H1 H2 H3, step4_1 n hn h0 H0 H1 H2 H3, step4_2 n hn h0 H0 H1 H2 H3, step4_3 n hn h0 H0 H1 H2 H3⟩

theorem step5_0_0 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (_H2 : R5_2 n)
    (_H3 : R5_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step5_0_1 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (_H2 : R5_2 n)
    (_H3 : R5_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf6
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf20
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step5_0 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    :
    (R6_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step5_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step5_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step5_1_0 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (_H3 : R5_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step5_1_1 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (_H3 : R5_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf20
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf22
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step5_1 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    :
    (R6_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step5_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step5_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step5_2_0 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (_H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step5_2_1 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (_H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toF (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf26
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step5_2 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    :
    (R6_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step5_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step5_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step5_3_0 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (_H0 : R5_0 n)
    (_H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step5_3_1 (n : ℕ) (hn : n % 8 = 5) (_h0 : 9 ≤ n)
    (_H0 : R5_0 n)
    (_H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goF (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toF (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf22
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step5_3 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    :
    (R6_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step5_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step5_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step5 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n)
    (H0 : R5_0 n)
    (H1 : R5_1 n)
    (H2 : R5_2 n)
    (H3 : R5_3 n)
    :
    (R6_0 (n + 1)) ∧
    (R6_1 (n + 1)) ∧
    (R6_2 (n + 1)) ∧
    (R6_3 (n + 1)) :=
  ⟨step5_0 n hn h0 H0 H1 H2 H3, step5_1 n hn h0 H0 H1 H2 H3, step5_2 n hn h0 H0 H1 H2 H3, step5_3 n hn h0 H0 H1 H2 H3⟩

theorem step6_0_0 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (_H2 : R6_2 n)
    (_H3 : R6_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step6_0_1 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (_H2 : R6_2 n)
    (_H3 : R6_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf23
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step6_0 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    :
    (R7_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step6_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step6_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step6_1_0 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (_H3 : R6_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step6_1_1 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (_H3 : R6_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step6_1 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    :
    (R7_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step6_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step6_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step6_2_0 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (_H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step6_2_1 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (_H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toF (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step6_2 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    :
    (R7_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step6_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step6_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step6_3_0 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (_H0 : R6_0 n)
    (_H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step6_3_1 (n : ℕ) (hn : n % 8 = 6) (_h0 : 9 ≤ n)
    (_H0 : R6_0 n)
    (_H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toF (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toF (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf0
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step6_3 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    :
    (R7_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step6_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step6_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step6 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n)
    (H0 : R6_0 n)
    (H1 : R6_1 n)
    (H2 : R6_2 n)
    (H3 : R6_3 n)
    :
    (R7_0 (n + 1)) ∧
    (R7_1 (n + 1)) ∧
    (R7_2 (n + 1)) ∧
    (R7_3 (n + 1)) :=
  ⟨step6_0 n hn h0 H0 H1 H2 H3, step6_1 n hn h0 H0 H1 H2 H3, step6_2 n hn h0 H0 H1 H2 H3, step6_3 n hn h0 H0 H1 H2 H3⟩

theorem step7_0_0 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (_H2 : R7_2 n)
    (_H3 : R7_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 0) (by omega)
    have k1 := toF (H0 1) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf0
  · refine goF (by omega) ?_
    have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 1) (by omega)
    have k1 := toT (H0 0) (by omega)
    have k2 := toT (H0 2) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf4

theorem step7_0_1 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (_H2 : R7_2 n)
    (_H3 : R7_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf2
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := toF (H0 (x + 1)) (by omega)
    have k3 := toF (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf19
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toF (H0 (x - 1)) (by omega)
    have k2 := toT (H0 (x + 1)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf3
  · refine goF (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H0 x) (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf5
  · refine goT (by omega) ?_
    have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 0 (by omega)
    have k1 := toT (H0 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 0 (by omega)
    have k3 := ext_all n x 1 (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf7
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 0 (by omega)

theorem step7_0 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    :
    (R0_0 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step7_0_0 n hn h0 H0 H1 H2 H3 x h
  · exact step7_0_1 n hn h0 H0 H1 H2 H3 x h

theorem step7_1_0 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (_H3 : R7_3 n)
    (x : ℕ)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goF (by omega) ?_
    have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 0) (by omega)
    have k1 := toT (H1 1) (by omega)
    have k2 := toT (H0 0) (by omega)
    have k3 := toT (H2 0 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 1) (by omega)
    have k1 := toF (H1 0) (by omega)
    have k2 := toT (H1 2) (by omega)
    have k3 := toF (H0 1) (by omega)
    have k4 := toT (H2 1 (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _

theorem step7_1_1 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (_H3 : R7_3 n)
    (x : ℕ)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 1 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 7) ∨ x + 5 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf10
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toF (H1 (x + 1)) (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := toF (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goF (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf21
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toF (H1 (x - 1)) (by omega)
    have k2 := toT (H1 (x + 1)) (by omega)
    have k3 := toF (H0 x) (by omega)
    have k4 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H1 x) (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 1 (by omega)
    have k1 := toT (H1 (x - 1)) (by omega)
    have k2 := ext_all n (x + 1) 1 (by omega)
    have k3 := toT (H0 x) (by omega)
    have k4 := ext_all n x 2 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 1 (by omega)

theorem step7_1 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    :
    (R0_1 (n + 1)) := by
  intro x
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step7_1_0 n hn h0 H0 H1 H2 H3 x h
  · exact step7_1_1 n hn h0 H0 H1 H2 H3 x h

theorem step7_2_0 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (_H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    (x : ℕ) (hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 0 (by omega)) (by omega)
    have k1 := toT (H2 1 (by omega)) (by omega)
    have k2 := toF (H1 0) (by omega)
    rw [e, k0, k1, k2]
    exact tf13 _
  · refine goT (by omega) ?_
    have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 1 (by omega)) (by omega)
    have k1 := toT (H2 0 (by omega)) (by omega)
    have k2 := toT (H2 2 (by omega)) (by omega)
    have k3 := toT (H1 1) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf16 _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf4
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    have k3 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf17 _
  · exfalso
    omega

theorem step7_2_1 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (_H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    (x : ℕ) (_hT : x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 5 = (n + 1) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 2 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x + 1) (by omega)) (by omega)
    have k2 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toF (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf15 _
  · refine goF (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toF (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf1
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toF (H2 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 (x + 1) (by omega)) (by omega)
    have k3 := toF (H1 x) (by omega)
    have k4 := toT (H3 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf8
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H2 x (by omega)) (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 2 (by omega)
    have k1 := toT (H2 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 2 (by omega)
    have k3 := toT (H1 x) (by omega)
    have k4 := ext_all n x 3 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 2 (by omega)

theorem step7_2 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    :
    (R0_2 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step7_2_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step7_2_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step7_3_0 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (_H0 : R7_0 n)
    (_H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    rfl | rfl | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x + 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf14 _ _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H3 (x + 1) (by omega)) (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2, k3]
    exact tf9 _
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := toT (H2 x (by omega)) (by omega)
    rw [e, k0, k1, k2]
    exact tf18 _ _
  · exfalso
    omega

theorem step7_3_1 (n : ℕ) (hn : n % 8 = 7) (_h0 : 9 ≤ n)
    (_H0 : R7_0 n)
    (_H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    (x : ℕ) (hT : (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x)
    (hc : x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) :
    S (n + 1) 3 x = decide ((1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ (n + 1) ∧ x % 8 = 6) ∨ x + 4 = (n + 1) ∨ x + 3 = (n + 1)) := by
  rcases hc with
    h | h | h | h | h | h | h | h | h
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := toT (H3 x (by omega)) (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf11
  · refine goT (by omega) ?_
    have e := S_step n 3 x (x - 1) (x + 1) 2 4 (by omega) (by omega) (by omega)
      (by omega)
    have k0 := ext_all n x 3 (by omega)
    have k1 := toT (H3 (x - 1) (by omega)) (by omega)
    have k2 := ext_all n (x + 1) 3 (by omega)
    have k3 := toT (H2 x (by omega)) (by omega)
    have k4 := ext_all n x 4 (by omega)
    rw [e, k0, k1, k2, k3, k4]
    exact tf12
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)
  · refine goF (by omega) ?_
    exact ext_all (n + 1) x 3 (by omega)

theorem step7_3 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    :
    (R0_3 (n + 1)) := by
  intro x hT
  rcases (by omega : (x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 0) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 1) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 2) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 3) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 4) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 5) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 6) ∨ (2 ≤ x ∧ x + 7 ≤ n ∧ x % 8 = 7)) ∨ (x + 6 = n ∨ x + 5 = n ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x)) with
    h | h
  · exact step7_3_0 n hn h0 H0 H1 H2 H3 x hT h
  · exact step7_3_1 n hn h0 H0 H1 H2 H3 x hT h

theorem step7 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n)
    (H0 : R7_0 n)
    (H1 : R7_1 n)
    (H2 : R7_2 n)
    (H3 : R7_3 n)
    :
    (R0_0 (n + 1)) ∧
    (R0_1 (n + 1)) ∧
    (R0_2 (n + 1)) ∧
    (R0_3 (n + 1)) :=
  ⟨step7_0 n hn h0 H0 H1 H2 H3, step7_1 n hn h0 H0 H1 H2 H3, step7_2 n hn h0 H0 H1 H2 H3, step7_3 n hn h0 H0 H1 H2 H3⟩

theorem fb0 : ∀ x : ℕ, x < 11 → 
    tabS [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 x 0 =
      decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 7) ∨ x + 3 = 9 ∨ x + 1 = 9 ∨ x = 9) := by
  decide +kernel

theorem fb1 : ∀ x : ℕ, x < 11 → 
    tabS [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 x 1 =
      decide ((1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 7) ∨ x + 4 = 9 ∨ x + 3 = 9 ∨ x + 1 = 9) := by
  decide +kernel

theorem fb2 : ∀ x : ℕ, x < 11 → (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 6) ∨ x + 5 = 9 ∨ x + 4 = 9 ∨ x + 3 = 9 ∨ x + 2 = 9 ∨ x + 1 = 9 ∨ x = 9 ∨ 9 + 1 ≤ x) →
    
    tabS [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 x 2 =
      decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 6) ∨ x + 5 = 9 ∨ x + 4 = 9 ∨ x + 3 = 9 ∨ x + 2 = 9) := by
  decide +kernel

theorem fb3 : ∀ x : ℕ, x < 11 → ((1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 6) ∨ x + 5 = 9 ∨ x + 4 = 9 ∨ x + 3 = 9 ∨ x + 2 = 9 ∨ x + 1 = 9 ∨ x = 9 ∨ 9 + 1 ≤ x) →
    
    tabS [845, 366, 247, 123, 60, 30, 15, 4, 3, 1] 9 x 3 =
      decide ((1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x + 6 ≤ 9 ∧ x % 8 = 6) ∨ x + 5 = 9 ∨ x + 4 = 9 ∨ x + 3 = 9) := by
  decide +kernel

theorem base :
    (R1_0 9) ∧
    (R1_1 9) ∧
    (R1_2 9) ∧
    (R1_3 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [tabN9 x 0]
    by_cases hx : x < 11
    · exact fb0 x hx
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 0 ≤ 9) by omega)]
      rfl
  · intro x
    rw [tabN9 x 1]
    by_cases hx : x < 11
    · exact fb1 x hx
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 1 ≤ 9) by omega)]
      rfl
  · intro x hT
    rw [tabN9 x 2]
    by_cases hx : x < 11
    · exact fb2 x hx hT
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 2 ≤ 9) by omega)]
      rfl
  · intro x hT
    rw [tabN9 x 3]
    by_cases hx : x < 11
    · exact fb3 x hx hT
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 3 ≤ 9) by omega)]
      rfl

theorem inv_all : ∀ n : ℕ, 9 ≤ n →
    (n % 8 = 0 →
      ((R0_0 n) ∧
      (R0_1 n) ∧
      (R0_2 n) ∧
      (R0_3 n))) ∧
    (n % 8 = 1 →
      ((R1_0 n) ∧
      (R1_1 n) ∧
      (R1_2 n) ∧
      (R1_3 n))) ∧
    (n % 8 = 2 →
      ((R2_0 n) ∧
      (R2_1 n) ∧
      (R2_2 n) ∧
      (R2_3 n))) ∧
    (n % 8 = 3 →
      ((R3_0 n) ∧
      (R3_1 n) ∧
      (R3_2 n) ∧
      (R3_3 n))) ∧
    (n % 8 = 4 →
      ((R4_0 n) ∧
      (R4_1 n) ∧
      (R4_2 n) ∧
      (R4_3 n))) ∧
    (n % 8 = 5 →
      ((R5_0 n) ∧
      (R5_1 n) ∧
      (R5_2 n) ∧
      (R5_3 n))) ∧
    (n % 8 = 6 →
      ((R6_0 n) ∧
      (R6_1 n) ∧
      (R6_2 n) ∧
      (R6_3 n))) ∧
    (n % 8 = 7 →
      ((R7_0 n) ∧
      (R7_1 n) ∧
      (R7_2 n) ∧
      (R7_3 n))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact absurd h (by decide)
    · intro _
      exact base
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
  | succ n hn ih =>
    obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i7 (by omega)
      exact step7 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i0 (by omega)
      exact step0 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i1 (by omega)
      exact step1 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i2 (by omega)
      exact step2 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i3 (by omega)
      exact step3 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i4 (by omega)
      exact step4 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i5 (by omega)
      exact step5 n (by omega) hn H0 H1 H2 H3
    · intro h
      obtain ⟨H0, H1, H2, H3⟩ := i6 (by omega)
      exact step6 n (by omega) hn H0 H1 H2 H3

theorem ax0 (n : ℕ) (hn : n % 8 = 0) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).1) hn).1 x

theorem ax1 (n : ℕ) (hn : n % 8 = 1) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.1) hn).1 x

theorem ax2 (n : ℕ) (hn : n % 8 = 2) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).2.2.1) hn).1 x

theorem ax3 (n : ℕ) (hn : n % 8 = 3) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2.1) hn).1 x

theorem ax4 (n : ℕ) (hn : n % 8 = 4) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2.2.1) hn).1 x

theorem ax5 (n : ℕ) (hn : n % 8 = 5) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2.2.2.1) hn).1 x

theorem ax6 (n : ℕ) (hn : n % 8 = 6) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2.2.2.2.1) hn).1 x

theorem ax7 (n : ℕ) (hn : n % 8 = 7) (h0 : 9 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x + 6 ≤ n ∧ x % 8 = 7) ∨ x + 5 = n ∨ x + 4 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2.2.2.2.2) hn).1 x

def sg (n x : ℕ) : ℤ := ((S n 0 x).toNat : ℤ)

theorem sgT {n x : ℕ} (h : S n 0 x = true) : sg n x = 1 := by
  unfold sg
  rw [h]
  rfl

theorem sgF {n x : ℕ} (h : S n 0 x = false) : sg n x = 0 := by
  unfold sg
  rw [h]
  rfl

theorem sum_pad (n t : ℕ) (f : ℕ → ℤ) (h : ∀ x : ℕ, n < x → f x = 0) :
    ∑ x ∈ Finset.range (n + t + 1), f x = ∑ x ∈ Finset.range (n + 1), f x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show n + (t + 1) + 1 = (n + t + 1) + 1 by omega, Finset.sum_range_succ, ih,
      h (n + t + 1) (by omega), add_zero]

theorem a_form (n : ℕ) :
    a n = ∑ x ∈ Finset.range (n + 1), sg n x * (10 : ℤ) ^ (n - x) := by
  unfold a digits
  apply Finset.sum_congr rfl
  intro x _
  rfl

theorem diff0 (v : ℕ) (hn : (v + 8) % 8 = 0) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = 1 := by
  have hn' : (v + 6) % 8 = 6 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax0 (v + 8) hn h0' x) (by omega),
          toF (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax0 (v + 8) hn h0' x) (by omega),
          toF (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax0 (v + 8) hn h0' x) (by omega),
          toT (ax6 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgF (toF (ax0 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgF (toF (ax6 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgT (toT (ax0 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgT (toT (ax6 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgT (toT (ax0 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgT (toT (ax6 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      0 := by
    rw [sgT (toT (ax0 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgT (toT (ax6 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      0 := by
    rw [sgF (toF (ax0 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgF (toF (ax6 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      0 := by
    rw [sgT (toT (ax0 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax6 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      0 := by
    rw [sgF (toF (ax0 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax6 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax0 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax6 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 0 else if j = 4 then 0 else if j = 5 then 0 else if j = 6 then 0 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = 1 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff1 (v : ℕ) (hn : (v + 8) % 8 = 1) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = -89 := by
  have hn' : (v + 6) % 8 = 7 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax1 (v + 8) hn h0' x) (by omega),
          toT (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax1 (v + 8) hn h0' x) (by omega),
          toT (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax1 (v + 8) hn h0' x) (by omega),
          toF (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax1 (v + 8) hn h0' x) (by omega),
          toT (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax1 (v + 8) hn h0' x) (by omega),
          toT (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax1 (v + 8) hn h0' x) (by omega),
          toF (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax1 (v + 8) hn h0' x) (by omega),
          toF (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax1 (v + 8) hn h0' x) (by omega),
          toT (ax7 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax1 (v + 8) hn h0' x) (by omega),
          toT (ax7 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgT (toT (ax1 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgT (toT (ax7 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgT (toT (ax1 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgT (toT (ax7 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgF (toF (ax1 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgF (toF (ax7 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      0 := by
    rw [sgF (toF (ax1 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgF (toF (ax7 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      0 := by
    rw [sgT (toT (ax1 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgT (toT (ax7 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      -100 := by
    rw [sgF (toF (ax1 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax7 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      10 := by
    rw [sgT (toT (ax1 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax7 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax1 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax7 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 0 else if j = 4 then 0 else if j = 5 then (-100) else if j = 6 then 10 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = -89 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff2 (v : ℕ) (hn : (v + 8) % 8 = 2) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = 1001 := by
  have hn' : (v + 6) % 8 = 0 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax2 (v + 8) hn h0' x) (by omega),
          toF (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax2 (v + 8) hn h0' x) (by omega),
          toF (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax2 (v + 8) hn h0' x) (by omega),
          toT (ax0 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgT (toT (ax2 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgT (toT (ax0 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgT (toT (ax2 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgT (toT (ax0 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgF (toF (ax2 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgF (toF (ax0 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      0 := by
    rw [sgT (toT (ax2 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgT (toT (ax0 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      1000 := by
    rw [sgT (toT (ax2 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgF (toF (ax0 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      0 := by
    rw [sgT (toT (ax2 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax0 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      0 := by
    rw [sgF (toF (ax2 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax0 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax2 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax0 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 0 else if j = 4 then 1000 else if j = 5 then 0 else if j = 6 then 0 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = 1001 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff3 (v : ℕ) (hn : (v + 8) % 8 = 3) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = 8911 := by
  have hn' : (v + 6) % 8 = 1 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax3 (v + 8) hn h0' x) (by omega),
          toT (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax3 (v + 8) hn h0' x) (by omega),
          toT (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax3 (v + 8) hn h0' x) (by omega),
          toF (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax3 (v + 8) hn h0' x) (by omega),
          toT (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax3 (v + 8) hn h0' x) (by omega),
          toT (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax3 (v + 8) hn h0' x) (by omega),
          toF (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax3 (v + 8) hn h0' x) (by omega),
          toF (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax3 (v + 8) hn h0' x) (by omega),
          toT (ax1 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax3 (v + 8) hn h0' x) (by omega),
          toT (ax1 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgF (toF (ax3 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgF (toF (ax1 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgF (toF (ax3 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgF (toF (ax1 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgT (toT (ax3 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgT (toT (ax1 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      10000 := by
    rw [sgT (toT (ax3 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgF (toF (ax1 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      -1000 := by
    rw [sgF (toF (ax3 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgT (toT (ax1 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      -100 := by
    rw [sgF (toF (ax3 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax1 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      10 := by
    rw [sgT (toT (ax3 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax1 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax3 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax1 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 10000 else if j = 4 then (-1000) else if j = 5 then (-100) else if j = 6 then 10 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = 8911 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff4 (v : ℕ) (hn : (v + 8) % 8 = 4) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = 1 := by
  have hn' : (v + 6) % 8 = 2 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax4 (v + 8) hn h0' x) (by omega),
          toF (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax4 (v + 8) hn h0' x) (by omega),
          toF (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax4 (v + 8) hn h0' x) (by omega),
          toT (ax2 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgF (toF (ax4 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgF (toF (ax2 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgT (toT (ax4 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgT (toT (ax2 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgT (toT (ax4 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgT (toT (ax2 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      0 := by
    rw [sgT (toT (ax4 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgT (toT (ax2 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      0 := by
    rw [sgF (toF (ax4 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgF (toF (ax2 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      0 := by
    rw [sgT (toT (ax4 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax2 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      0 := by
    rw [sgF (toF (ax4 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax2 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax4 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax2 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 0 else if j = 4 then 0 else if j = 5 then 0 else if j = 6 then 0 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = 1 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff5 (v : ℕ) (hn : (v + 8) % 8 = 5) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = -89 := by
  have hn' : (v + 6) % 8 = 3 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax5 (v + 8) hn h0' x) (by omega),
          toT (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax5 (v + 8) hn h0' x) (by omega),
          toT (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax5 (v + 8) hn h0' x) (by omega),
          toF (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax5 (v + 8) hn h0' x) (by omega),
          toT (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax5 (v + 8) hn h0' x) (by omega),
          toT (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax5 (v + 8) hn h0' x) (by omega),
          toF (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax5 (v + 8) hn h0' x) (by omega),
          toF (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax5 (v + 8) hn h0' x) (by omega),
          toT (ax3 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax5 (v + 8) hn h0' x) (by omega),
          toT (ax3 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgT (toT (ax5 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgT (toT (ax3 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgT (toT (ax5 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgT (toT (ax3 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgF (toF (ax5 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgF (toF (ax3 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      0 := by
    rw [sgF (toF (ax5 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgF (toF (ax3 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      0 := by
    rw [sgT (toT (ax5 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgT (toT (ax3 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      -100 := by
    rw [sgF (toF (ax5 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax3 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      10 := by
    rw [sgT (toT (ax5 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax3 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax5 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax3 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 0 else if j = 4 then 0 else if j = 5 then (-100) else if j = 6 then 10 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = -89 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff6 (v : ℕ) (hn : (v + 8) % 8 = 6) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = 1001 := by
  have hn' : (v + 6) % 8 = 4 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax6 (v + 8) hn h0' x) (by omega),
          toF (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax6 (v + 8) hn h0' x) (by omega),
          toF (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax6 (v + 8) hn h0' x) (by omega),
          toT (ax4 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      0 := by
    rw [sgT (toT (ax6 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgT (toT (ax4 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgT (toT (ax6 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgT (toT (ax4 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgF (toF (ax6 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgF (toF (ax4 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      0 := by
    rw [sgT (toT (ax6 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgT (toT (ax4 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      1000 := by
    rw [sgT (toT (ax6 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgF (toF (ax4 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      0 := by
    rw [sgT (toT (ax6 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax4 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      0 := by
    rw [sgF (toF (ax6 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax4 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax6 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax4 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 0 else if j = 4 then 1000 else if j = 5 then 0 else if j = 6 then 0 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = 1001 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem diff7 (v : ℕ) (hn : (v + 8) % 8 = 7) (h0 : 9 ≤ v + 6) :
    a (v + 8) - 100 * a (v + 6) = 10008911 := by
  have hn' : (v + 6) % 8 = 5 := by omega
  have h0' : 9 ≤ v + 8 := by omega
  have e0 : a (v + 8) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 8), show v + 8 + 1 = v + 1 + 8 by omega]
  have e1 : 100 * a (v + 6) =
      ∑ x ∈ Finset.range (v + 1 + 8), sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) := by
    rw [a_form (v + 6), show v + 1 + 8 = v + 6 + 2 + 1 by omega,
      sum_pad (v + 6) 2 (fun x => sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x))
        (by
          intro x hx
          show sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0
          rw [sgF (ext_all (v + 6) x 0 (by omega)), zero_mul]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show v + 8 - x = 2 + (v + 6 - x) by omega, pow_add]
    ring
  have hz : ∀ x ∈ Finset.range (v + 1),
      sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hs : S (v + 8) 0 x = S (v + 6) 0 x := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x % 8 = 0) ∨ (1 ≤ x ∧ x % 8 = 1) ∨ (1 ≤ x ∧ x % 8 = 2) ∨ (1 ≤ x ∧ x % 8 = 3) ∨ (1 ≤ x ∧ x % 8 = 4) ∨ (1 ≤ x ∧ x % 8 = 5) ∨ (1 ≤ x ∧ x % 8 = 6) ∨ (1 ≤ x ∧ x % 8 = 7)) with
        h | h | h | h | h | h | h | h | h
      · rw [toT (ax7 (v + 8) hn h0' x) (by omega),
          toT (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax7 (v + 8) hn h0' x) (by omega),
          toT (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax7 (v + 8) hn h0' x) (by omega),
          toF (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax7 (v + 8) hn h0' x) (by omega),
          toT (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax7 (v + 8) hn h0' x) (by omega),
          toT (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax7 (v + 8) hn h0' x) (by omega),
          toF (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toF (ax7 (v + 8) hn h0' x) (by omega),
          toF (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax7 (v + 8) hn h0' x) (by omega),
          toT (ax5 (v + 6) hn' h0 x) (by omega)]
      · rw [toT (ax7 (v + 8) hn h0' x) (by omega),
          toT (ax5 (v + 6) hn' h0 x) (by omega)]
    unfold sg
    rw [hs]
    exact sub_self _
  have k0 : sg (v + 8) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) - sg (v + 6) (v + 1 + 0) * (10 : ℤ) ^ (v + 8 - (v + 1 + 0)) =
      10000000 := by
    rw [sgT (toT (ax7 (v + 8) hn h0' (v + 1 + 0)) (by omega)),
      sgF (toF (ax5 (v + 6) hn' h0 (v + 1 + 0)) (by omega)),
      show v + 8 - (v + 1 + 0) = 7 by omega]
    norm_num
  have k1 : sg (v + 8) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) - sg (v + 6) (v + 1 + 1) * (10 : ℤ) ^ (v + 8 - (v + 1 + 1)) =
      0 := by
    rw [sgF (toF (ax7 (v + 8) hn h0' (v + 1 + 1)) (by omega)),
      sgF (toF (ax5 (v + 6) hn' h0 (v + 1 + 1)) (by omega)),
      show v + 8 - (v + 1 + 1) = 6 by omega]
    norm_num
  have k2 : sg (v + 8) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) - sg (v + 6) (v + 1 + 2) * (10 : ℤ) ^ (v + 8 - (v + 1 + 2)) =
      0 := by
    rw [sgT (toT (ax7 (v + 8) hn h0' (v + 1 + 2)) (by omega)),
      sgT (toT (ax5 (v + 6) hn' h0 (v + 1 + 2)) (by omega)),
      show v + 8 - (v + 1 + 2) = 5 by omega]
    norm_num
  have k3 : sg (v + 8) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) - sg (v + 6) (v + 1 + 3) * (10 : ℤ) ^ (v + 8 - (v + 1 + 3)) =
      10000 := by
    rw [sgT (toT (ax7 (v + 8) hn h0' (v + 1 + 3)) (by omega)),
      sgF (toF (ax5 (v + 6) hn' h0 (v + 1 + 3)) (by omega)),
      show v + 8 - (v + 1 + 3) = 4 by omega]
    norm_num
  have k4 : sg (v + 8) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) - sg (v + 6) (v + 1 + 4) * (10 : ℤ) ^ (v + 8 - (v + 1 + 4)) =
      -1000 := by
    rw [sgF (toF (ax7 (v + 8) hn h0' (v + 1 + 4)) (by omega)),
      sgT (toT (ax5 (v + 6) hn' h0 (v + 1 + 4)) (by omega)),
      show v + 8 - (v + 1 + 4) = 3 by omega]
    norm_num
  have k5 : sg (v + 8) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) - sg (v + 6) (v + 1 + 5) * (10 : ℤ) ^ (v + 8 - (v + 1 + 5)) =
      -100 := by
    rw [sgF (toF (ax7 (v + 8) hn h0' (v + 1 + 5)) (by omega)),
      sgT (toT (ax5 (v + 6) hn' h0 (v + 1 + 5)) (by omega)),
      show v + 8 - (v + 1 + 5) = 2 by omega]
    norm_num
  have k6 : sg (v + 8) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) - sg (v + 6) (v + 1 + 6) * (10 : ℤ) ^ (v + 8 - (v + 1 + 6)) =
      10 := by
    rw [sgT (toT (ax7 (v + 8) hn h0' (v + 1 + 6)) (by omega)),
      sgF (toF (ax5 (v + 6) hn' h0 (v + 1 + 6)) (by omega)),
      show v + 8 - (v + 1 + 6) = 1 by omega]
    norm_num
  have k7 : sg (v + 8) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) - sg (v + 6) (v + 1 + 7) * (10 : ℤ) ^ (v + 8 - (v + 1 + 7)) =
      1 := by
    rw [sgT (toT (ax7 (v + 8) hn h0' (v + 1 + 7)) (by omega)),
      sgF (toF (ax5 (v + 6) hn' h0 (v + 1 + 7)) (by omega)),
      show v + 8 - (v + 1 + 7) = 0 by omega]
    norm_num
  have key : ∀ j ∈ Finset.range 8,
      sg (v + 8) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) - sg (v + 6) (v + 1 + j) * (10 : ℤ) ^ (v + 8 - (v + 1 + j)) =
      (if j = 0 then 10000000 else if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 10000 else if j = 4 then (-1000) else if j = 5 then (-100) else if j = 6 then 10 else 1 : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0.trans (by decide)
    · exact k1.trans (by decide)
    · exact k2.trans (by decide)
    · exact k3.trans (by decide)
    · exact k4.trans (by decide)
    · exact k5.trans (by decide)
    · exact k6.trans (by decide)
    · exact k7.trans (by decide)
  have e2 : ∑ x ∈ Finset.range (v + 1 + 8),
      (sg (v + 8) x * (10 : ℤ) ^ (v + 8 - x) - sg (v + 6) x * (10 : ℤ) ^ (v + 8 - x)) = 10008911 := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero hz, zero_add, Finset.sum_congr rfl key]
    norm_num [Finset.sum_range_succ]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  exact e2

theorem av0 : a 0 = 1 := by
  unfold a digits
  rw [tabF0]
  decide +kernel

theorem av1 : a 1 = 11 := by
  unfold a digits
  rw [tabF1]
  decide +kernel

theorem av2 : a 2 = 101 := by
  unfold a digits
  rw [tabF2]
  decide +kernel

theorem av3 : a 3 = 1011 := by
  unfold a digits
  rw [tabF3]
  decide +kernel

theorem av4 : a 4 = 10101 := by
  unfold a digits
  rw [tabF4]
  decide +kernel

theorem av5 : a 5 = 101011 := by
  unfold a digits
  rw [tabF5]
  decide +kernel

theorem av6 : a 6 = 1011101 := by
  unfold a digits
  rw [tabF6]
  decide +kernel

theorem av7 : a 7 = 10110011 := by
  unfold a digits
  rw [tabF7]
  decide +kernel

theorem av8 : a 8 = 101110101 := by
  unfold a digits
  rw [tabF8]
  decide +kernel

theorem av9 : a 9 = 1011001011 := by
  unfold a digits
  rw [tabF9]
  decide +kernel

theorem av10 : a 10 = 10111011101 := by
  unfold a digits
  rw [tabF10]
  decide +kernel

theorem av11 : a 11 = 101100110011 := by
  unfold a digits
  rw [tabF11]
  decide +kernel

theorem av12 : a 12 = 1011101110101 := by
  unfold a digits
  rw [tabF12]
  decide +kernel

theorem av13 : a 13 = 10110011001011 := by
  unfold a digits
  rw [tabF13]
  decide +kernel

theorem av14 : a 14 = 101110111011101 := by
  unfold a digits
  rw [tabF14]
  decide +kernel

theorem av15 : a 15 = 1011001110110011 := by
  unfold a digits
  rw [tabF15]
  decide +kernel

theorem av16 : a 16 = 10111011101110101 := by
  unfold a digits
  rw [tabF16]
  decide +kernel

theorem av17 : a 17 = 101100111011001011 := by
  unfold a digits
  rw [tabF17]
  decide +kernel

theorem av18 : a 18 = 1011101110111011101 := by
  unfold a digits
  rw [tabF18]
  decide +kernel

theorem recN (n : ℕ) (hn : 15 < n) : a n = 100 * a (n - 2) + a (n - 8) - 100 * a (n - 10) := by
  rcases (by omega : n = 16 ∨ n = 17 ∨ n = 18 ∨ 19 ≤ n) with
    h | h | h | h
  · subst h
    have e : a 16 = 100 * a 14 + a 8 - 100 * a 6 := by
      linarith [av6, av8, av14, av16]
    exact e
  · subst h
    have e : a 17 = 100 * a 15 + a 9 - 100 * a 7 := by
      linarith [av7, av9, av15, av17]
    exact e
  · subst h
    have e : a 18 = 100 * a 16 + a 10 - 100 * a 8 := by
      linarith [av8, av10, av16, av18]
    exact e
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 19 := ⟨n - 19, by omega⟩
    rcases (by omega : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨ u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7) with
      hu | hu | hu | hu | hu | hu | hu | hu
    · have D1 : a (u + 19) - 100 * a (u + 17) = 8911 :=
        diff3 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = 8911 :=
        diff3 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = 1 :=
        diff4 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = 1 :=
        diff4 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = -89 :=
        diff5 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = -89 :=
        diff5 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = 1001 :=
        diff6 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = 1001 :=
        diff6 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = 10008911 :=
        diff7 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = 10008911 :=
        diff7 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = 1 :=
        diff0 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = 1 :=
        diff0 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = -89 :=
        diff1 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = -89 :=
        diff1 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith
    · have D1 : a (u + 19) - 100 * a (u + 17) = 1001 :=
        diff2 (u + 11) (by omega) (by omega)
      have D2 : a (u + 11) - 100 * a (u + 9) = 1001 :=
        diff2 (u + 3) (by omega) (by omega)
      rw [show u + 19 - 2 = u + 17 by omega, show u + 19 - 8 = u + 11 by omega, show u + 19 - 10 = u + 9 by omega]
      linarith

def CF (n : ℕ) : Prop :=
    a n - 100 * (if 2 ≤ n then a (n - 2) else 0) - (if 8 ≤ n then a (n - 8) else 0) + 100 * (if 10 ≤ n then a (n - 10) else 0)
      = (if n = 0 then 1 else 0) + 11 * (if n = 1 then 1 else 0) + (if n = 2 then 1 else 0) - 89 * (if n = 3 then 1 else 0) + (if n = 4 then 1 else 0) - 89 * (if n = 5 then 1 else 0) + 1001 * (if n = 6 then 1 else 0) + 8911 * (if n = 7 then 1 else 0) - 100 * (if n = 9 then 1 else 0) + 1000 * (if n = 10 then 1 else 0) + 9000 * (if n = 11 then 1 else 0) + 10000000 * (if n = 15 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      1 + 11 * X + X ^ 2 - 89 * X ^ 3 + X ^ 4 - 89 * X ^ 5 + 1001 * X ^ 6 + 8911 * X ^ 7 - 100 * X ^ 9 +
      1000 * X ^ 10 + 9000 * X ^ 11 + 10000000 * X ^ 15 := by
  have e1 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4))
      = PowerSeries.mk a - (100 : ℕ) • (PowerSeries.mk a * X ^ 2) - PowerSeries.mk a * X ^ 8 + (100 : ℕ) • (PowerSeries.mk a * X ^ 10) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + 11 * X + X ^ 2 - 89 * X ^ 3 + X ^ 4 - 89 * X ^ 5 + 1001 * X ^ 6 + 8911 * X ^ 7 - 100 * X ^ 9 +
      1000 * X ^ 10 + 9000 * X ^ 11 + 10000000 * X ^ 15 : ℤ⟦X⟧)
      = 1 + (11 : ℕ) • X + X ^ 2 - (89 : ℕ) • X ^ 3 + X ^ 4 - (89 : ℕ) • X ^ 5 + (1001 : ℕ) • X ^ 6 + (8911 : ℕ) • X ^ 7 - (100 : ℕ) • X ^ 9 + (1000 : ℕ) • X ^ 10 + (9000 : ℕ) • X ^ 11 + (10000000 : ℕ) • X ^ 15 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [av0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [av1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [av0, av2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [av1, av3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [av2, av4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [av3, av5]

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [av4, av6]

theorem cf7 : CF 7 := by
  unfold CF
  norm_num [av5, av7]

theorem cf8 : CF 8 := by
  unfold CF
  norm_num [av0, av6, av8]

theorem cf9 : CF 9 := by
  unfold CF
  norm_num [av1, av7, av9]

theorem cf10 : CF 10 := by
  unfold CF
  norm_num [av0, av2, av8, av10]

theorem cf11 : CF 11 := by
  unfold CF
  norm_num [av1, av3, av9, av11]

theorem cf12 : CF 12 := by
  unfold CF
  norm_num [av2, av4, av10, av12]

theorem cf13 : CF 13 := by
  unfold CF
  norm_num [av3, av5, av11, av13]

theorem cf14 : CF 14 := by
  unfold CF
  norm_num [av4, av6, av12, av14]

theorem cf15 : CF 15 := by
  unfold CF
  norm_num [av5, av7, av13, av15]

theorem cf_ge (n : ℕ) (hn : 16 ≤ n) : CF n := by
  unfold CF
  have h := recN n (by omega)
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 10 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 9 by omega), if_neg (show ¬ n = 10 by omega), if_neg (show ¬ n = 11 by omega), if_neg (show ¬ n = 15 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ 16 ≤ n)
    with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · subst h
    exact cf5
  · subst h
    exact cf6
  · subst h
    exact cf7
  · subst h
    exact cf8
  · subst h
    exact cf9
  · subst h
    exact cf10
  · subst h
    exact cf11
  · subst h
    exact cf12
  · subst h
    exact cf13
  · subst h
    exact cf14
  · subst h
    exact cf15
  · exact cf_ge n h

theorem main' : 
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1
      + X ^ 4)) = 1 + 11 * X + X ^ 2 - 89 * X ^ 3 + X ^ 4 - 89 * X ^ 5 + 1001 * X ^ 6
      + 8911 * X ^ 7 - 100 * X ^ 9 + 1000 * X ^ 10 + 9000 * X ^ 11 + 10000000 * X ^ 15) ∧
    (∀ n : ℕ, 15 < n → a n = 100 * a (n - 2) + a (n - 8) - 100 * a (n - 10))
    := by
  exact ⟨gf_lemma cf_all, fun n hn => recN n hn⟩

end OMA.OEISA283645C2

theorem OMA.solution : type_of% @OMA.S_oeis_a283645_c2.main := by
  exact OMA.OEISA283645C2.main'

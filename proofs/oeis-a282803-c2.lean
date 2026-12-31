import OMAStatements.S_oeis_a282803_c2

import Mathlib

-- Adapted from chalu72, a282803-corrected, commit 5056e3e.

namespace A282803Corrected
open OMA.S_oeis_a282803_c2 PowerSeries

/-- Rule 507 as a function of the cell and its four neighbours: an ON cell stays ON unless all
four neighbours are ON, an OFF cell turns ON unless exactly one neighbour is ON. -/
def p55_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 507 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma p55_succ (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    p55_nx (state t x y) (state t (x - 1) y) (state t (x + 1) y) (state t x (y - 1))
      (state t x (y + 1)) := rfl

lemma p55_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- One step, with the five cells given by hypotheses. -/
lemma p55_ev (t : ℕ) (x y xm xp ym yp : ℤ) (c l r d u : Bool)
    (hxm : xm = x - 1) (hxp : xp = x + 1) (hym : ym = y - 1) (hyp : yp = y + 1)
    (hc : state t x y = c) (hl : state t xm y = l) (hr : state t xp y = r)
    (hd : state t x ym = d) (hu : state t x yp = u) :
    state (t + 1) x y = p55_nx c l r d u := by
  subst hxm hxp hym hyp hc hl hr hd hu
  rfl

lemma p55_b1 : ∀ c : Bool, p55_nx c true true true true = !c := by decide

lemma p55_b2 : ∀ l r d u : Bool, p55_nx true l r d u = !(l && r && d && u) := by decide

lemma p55_b3 : ∀ l r d u : Bool, (l = true ∨ r = true ∨ d = true ∨ u = true) →
    p55_nx (!(l && r && d && u)) (!l) (!r) (!d) (!u) = true := by decide

lemma p55_b6 : ∀ a2 a3 b1 b2 b3 b4 : Bool, (a2 = true ∨ b4 = false) → (a3 = true ∨ b1 = false) →
    p55_nx false (!(true && true && b1 && b2)) (!(true && a2 && b3 && b4))
      (!(b1 && b3 && a3 && true)) (!(b2 && b4 && true && true)) = true := by decide

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell has the background value,
which is OFF at even and ON at odd stages. -/
lemma p55_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state n x y = decide (n % 2 = 1) := by
  induction n with
  | zero =>
    intro x y h
    have h1 : decide (x = 0 ∧ y = 0) = false := decide_eq_false (by omega)
    have h2 : decide (0 % 2 = 1) = false := by decide
    rw [p55_zero, h1, h2]
  | succ n ih =>
    intro x y h
    rw [p55_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have e1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [e1, e2]
      decide
    · have e1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
      rw [e1, e2]
      decide

lemma p55_farO (t : ℕ) (ht : t % 2 = 1) (x y : ℤ)
    (h : (t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) :
    state t x y = true := by
  rw [p55_far t x y h]
  exact decide_eq_true ht

/-- Reflection `y ↦ -y`. -/
lemma p55_symy (n : ℕ) : ∀ x y : ℤ, state n x (-y) = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p55_zero, p55_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n x (-y - 1) = state n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state n x (-y + 1) = state n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [p55_succ, p55_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold p55_nx
    congr 1
    omega

/-- Reflection `x ↦ -x`. -/
lemma p55_symx (n : ℕ) : ∀ x y : ℤ, state n (-x) y = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p55_zero, p55_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n (-x - 1) y = state n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state n (-x + 1) y = state n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [p55_succ, p55_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    unfold p55_nx
    congr 1
    omega

/-- Reflection in the diagonal. -/
lemma p55_symt (n : ℕ) : ∀ x y : ℤ, state n y x = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p55_zero, p55_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    rw [p55_succ, p55_succ, ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
    unfold p55_nx
    congr 1
    omega

/-- The invariant of the odd stages `t ≥ 3`: every cell with `x + y` even is ON except the
origin; a cell with `x` odd, `y` even and `0 < x < y` is ON (by the symmetries: the cells
with `x + y` odd that are OFF lie in the wedge `|y| < |x|` if `x` is odd and in the wedge
`|x| < |y|` if `y` is odd); the cells `(x, 0)` with `x` odd and `|x| ≤ t` are OFF. -/
def p55_J (t : ℕ) : Prop :=
  (∀ x y : ℤ, (x + y) % 2 = 0 → ¬(x = 0 ∧ y = 0) → state t x y = true) ∧
  state t 0 0 = false ∧
  (∀ x y : ℤ, x % 2 = 1 → y % 2 = 0 → 0 < x → x < y → state t x y = true) ∧
  (∀ x : ℤ, x % 2 = 1 → 0 < x → x ≤ (t : ℤ) → state t x 0 = false)

lemma p55_W (t : ℕ) (hJ : p55_J t) (x y : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 0)
    (h : (-y < x ∧ x < y) ∨ (y < x ∧ x < -y)) : state t x y = true := by
  rcases (by omega : (0 < x ∧ x < y) ∨ (0 < -x ∧ -x < y) ∨ (0 < x ∧ x < -y) ∨
      (0 < -x ∧ -x < -y)) with h1 | h1 | h1 | h1
  · exact hJ.2.2.1 x y hx hy h1.1 h1.2
  · rw [← p55_symx t x y]
    exact hJ.2.2.1 (-x) y (by omega) hy h1.1 h1.2
  · rw [← p55_symy t x y]
    exact hJ.2.2.1 x (-y) hx (by omega) h1.1 h1.2
  · rw [← p55_symy t x y, ← p55_symx t x (-y)]
    exact hJ.2.2.1 (-x) (-y) (by omega) (by omega) h1.1 h1.2

lemma p55_W' (t : ℕ) (hJ : p55_J t) (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 1)
    (h : (-x < y ∧ y < x) ∨ (x < y ∧ y < -x)) : state t x y = true := by
  rw [← p55_symt t x y]
  exact p55_W t hJ y x hy hx h

lemma p55_AX (t : ℕ) (hJ : p55_J t) (x : ℤ) (hx : x % 2 = 1) (h1 : -(t : ℤ) ≤ x)
    (h2 : x ≤ (t : ℤ)) : state t x 0 = false := by
  rcases (by omega : 0 < x ∨ 0 < -x) with h | h
  · exact hJ.2.2.2 x hx h h2
  · rw [← p55_symx t x 0]
    exact hJ.2.2.2 (-x) (by omega) h (by omega)

lemma p55_AY (t : ℕ) (hJ : p55_J t) (y : ℤ) (hy : y % 2 = 1) (h1 : -(t : ℤ) ≤ y)
    (h2 : y ≤ (t : ℤ)) : state t 0 y = false := by
  rw [← p55_symt t 0 y]
  exact p55_AX t hJ y hy h1 h2

/-- Odd stage to even stage: a cell with `x + y` odd is complemented. -/
lemma p55_E1 (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) (x y : ℤ) (h : (x + y) % 2 = 1) :
    state (t + 1) x y = !state t x y := by
  by_cases h0 : (y = 0 ∧ (x = 1 ∨ x = -1)) ∨ (x = 0 ∧ (y = 1 ∨ y = -1))
  · rcases h0 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have hc : state t 1 0 = false := p55_AX t hJ 1 (by decide) (by omega) (by omega)
      rw [p55_ev t 1 0 0 2 (-1) 1 false false true true true (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc hJ.2.1 (hJ.1 2 0 (by decide) (by omega))
        (hJ.1 1 (-1) (by decide) (by omega)) (hJ.1 1 1 (by decide) (by omega)), hc]
      decide
    · have hc : state t (-1) 0 = false := p55_AX t hJ (-1) (by decide) (by omega) (by omega)
      rw [p55_ev t (-1) 0 (-2) 0 (-1) 1 false true false true true (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc (hJ.1 (-2) 0 (by decide) (by omega)) hJ.2.1
        (hJ.1 (-1) (-1) (by decide) (by omega)) (hJ.1 (-1) 1 (by decide) (by omega)), hc]
      decide
    · have hc : state t 0 1 = false := p55_AY t hJ 1 (by decide) (by omega) (by omega)
      rw [p55_ev t 0 1 (-1) 1 0 2 false true true false true (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc (hJ.1 (-1) 1 (by decide) (by omega))
        (hJ.1 1 1 (by decide) (by omega)) hJ.2.1 (hJ.1 0 2 (by decide) (by omega)), hc]
      decide
    · have hc : state t 0 (-1) = false := p55_AY t hJ (-1) (by decide) (by omega) (by omega)
      rw [p55_ev t 0 (-1) (-1) 1 (-2) 0 false true true true false (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc (hJ.1 (-1) (-1) (by decide) (by omega))
        (hJ.1 1 (-1) (by decide) (by omega)) (hJ.1 0 (-2) (by decide) (by omega)) hJ.2.1, hc]
      decide
  · rw [p55_ev t x y (x - 1) (x + 1) (y - 1) (y + 1) (state t x y) true true true true
      rfl rfl rfl rfl rfl
      (hJ.1 (x - 1) y (by omega) (by omega)) (hJ.1 (x + 1) y (by omega) (by omega))
      (hJ.1 x (y - 1) (by omega) (by omega)) (hJ.1 x (y + 1) (by omega) (by omega))]
    exact p55_b1 _

/-- Odd stage to even stage: a cell with `x + y` even, other than the origin, turns OFF iff all
four neighbours are ON. -/
lemma p55_E2 (t : ℕ) (hJ : p55_J t) (x y xm xp ym yp : ℤ)
    (hxm : xm = x - 1) (hxp : xp = x + 1) (hym : ym = y - 1) (hyp : yp = y + 1)
    (h : (x + y) % 2 = 0) (h0 : ¬(x = 0 ∧ y = 0)) :
    state (t + 1) x y = !(state t xm y && state t xp y && state t x ym && state t x yp) := by
  rw [p55_ev t x y xm xp ym yp true _ _ _ _ hxm hxp hym hyp (hJ.1 x y h h0) rfl rfl rfl rfl]
  exact p55_b2 _ _ _ _

lemma p55_E3 (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) : state (t + 1) 0 0 = true := by
  rw [p55_ev t 0 0 (-1) 1 (-1) 1 false false false false false (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hJ.2.1
    (p55_AX t hJ (-1) (by decide) (by omega) (by omega))
    (p55_AX t hJ 1 (by decide) (by omega) (by omega))
    (p55_AY t hJ (-1) (by decide) (by omega) (by omega))
    (p55_AY t hJ 1 (by decide) (by omega) (by omega))]
  decide

/-- A cell with `x + y` even that has an OFF neighbour at the odd stage is ON at the next stage. -/
lemma p55_Ez (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) (x y xm xp ym yp : ℤ)
    (hxm : xm = x - 1) (hxp : xp = x + 1) (hym : ym = y - 1) (hyp : yp = y + 1)
    (h : (x + y) % 2 = 0)
    (hn : state t xm y = false ∨ state t xp y = false ∨ state t x ym = false ∨
      state t x yp = false) :
    state (t + 1) x y = true := by
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact p55_E3 t h3 hJ
  · rw [p55_E2 t hJ x y xm xp ym yp hxm hxp hym hyp h h0]
    rcases hn with hn | hn | hn | hn <;> rw [hn] <;> simp

/-- Every cell with `x + y` even, other than the origin, has a neighbour in the wrong wedge,
which is therefore ON. -/
lemma p55_nb (t : ℕ) (hJ : p55_J t) (x y : ℤ) (h : (x + y) % 2 = 0) (h0 : ¬(x = 0 ∧ y = 0)) :
    state t (x - 1) y = true ∨ state t (x + 1) y = true ∨ state t x (y - 1) = true ∨
      state t x (y + 1) = true := by
  rcases (by omega : (x % 2 = 0 ∧ y % 2 = 0) ∨ (x % 2 = 1 ∧ y % 2 = 1)) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases (by omega : (0 < x ∧ ((-y < x - 1 ∧ x - 1 < y) ∨ (y < x - 1 ∧ x - 1 < -y))) ∨
        (x ≤ 0 ∧ ((-y < x + 1 ∧ x + 1 < y) ∨ (y < x + 1 ∧ x + 1 < -y))) ∨
        (0 < y ∧ ((-x < y - 1 ∧ y - 1 < x) ∨ (x < y - 1 ∧ y - 1 < -x))) ∨
        (y ≤ 0 ∧ ((-x < y + 1 ∧ y + 1 < x) ∨ (x < y + 1 ∧ y + 1 < -x)))) with h1 | h1 | h1 | h1
    · exact Or.inl (p55_W t hJ (x - 1) y (by omega) hy h1.2)
    · exact Or.inr (Or.inl (p55_W t hJ (x + 1) y (by omega) hy h1.2))
    · exact Or.inr (Or.inr (Or.inl (p55_W' t hJ x (y - 1) hx (by omega) h1.2)))
    · exact Or.inr (Or.inr (Or.inr (p55_W' t hJ x (y + 1) hx (by omega) h1.2)))
  · rcases (by omega : (0 < x ∧ ((-(x + 1) < y ∧ y < x + 1) ∨ (x + 1 < y ∧ y < -(x + 1)))) ∨
        (x < 0 ∧ ((-(x - 1) < y ∧ y < x - 1) ∨ (x - 1 < y ∧ y < -(x - 1)))) ∨
        (0 < y ∧ ((-(y + 1) < x ∧ x < y + 1) ∨ (y + 1 < x ∧ x < -(y + 1)))) ∨
        (y < 0 ∧ ((-(y - 1) < x ∧ x < y - 1) ∨ (y - 1 < x ∧ x < -(y - 1))))) with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl (p55_W' t hJ (x + 1) y (by omega) hy h1.2))
    · exact Or.inl (p55_W' t hJ (x - 1) y (by omega) hy h1.2)
    · exact Or.inr (Or.inr (Or.inr (p55_W t hJ x (y + 1) hx (by omega) h1.2)))
    · exact Or.inr (Or.inr (Or.inl (p55_W t hJ x (y - 1) hx (by omega) h1.2)))

/-- Two steps later the cells with `x + y` even are ON again. -/
lemma p55_F1 (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) (x y : ℤ) (h : (x + y) % 2 = 0)
    (h0 : ¬(x = 0 ∧ y = 0)) : state (t + 1 + 1) x y = true := by
  rw [p55_ev (t + 1) x y (x - 1) (x + 1) (y - 1) (y + 1) _ _ _ _ _ rfl rfl rfl rfl
    (p55_E2 t hJ x y (x - 1) (x + 1) (y - 1) (y + 1) rfl rfl rfl rfl h h0)
    (p55_E1 t h3 hJ (x - 1) y (by omega)) (p55_E1 t h3 hJ (x + 1) y (by omega))
    (p55_E1 t h3 hJ x (y - 1) (by omega)) (p55_E1 t h3 hJ x (y + 1) (by omega))]
  exact p55_b3 _ _ _ _ (p55_nb t hJ x y h h0)

lemma p55_F2 (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) : state (t + 1 + 1) 0 0 = false := by
  have e1 : state (t + 1) (-1) 0 = true := by
    have hh := p55_E1 t h3 hJ (-1) 0 (by decide)
    rw [p55_AX t hJ (-1) (by decide) (by omega) (by omega)] at hh
    exact hh
  have e2 : state (t + 1) 1 0 = true := by
    have hh := p55_E1 t h3 hJ 1 0 (by decide)
    rw [p55_AX t hJ 1 (by decide) (by omega) (by omega)] at hh
    exact hh
  have e3 : state (t + 1) 0 (-1) = true := by
    have hh := p55_E1 t h3 hJ 0 (-1) (by decide)
    rw [p55_AY t hJ (-1) (by decide) (by omega) (by omega)] at hh
    exact hh
  have e4 : state (t + 1) 0 1 = true := by
    have hh := p55_E1 t h3 hJ 0 1 (by decide)
    rw [p55_AY t hJ 1 (by decide) (by omega) (by omega)] at hh
    exact hh
  rw [p55_ev (t + 1) 0 0 (-1) 1 (-1) 1 true true true true true (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (p55_E3 t h3 hJ) e1 e2 e3 e4]
  decide

/-- A cell with `x + y` odd that is OFF at an odd stage is OFF two steps later. -/
lemma p55_F3 (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) (x y : ℤ) (h : (x + y) % 2 = 1)
    (hw : state t x y = false) : state (t + 1 + 1) x y = false := by
  have e0 : state (t + 1) x y = true := by
    have hh := p55_E1 t h3 hJ x y h
    rw [hw] at hh
    exact hh
  have e1 : state (t + 1) (x - 1) y = true :=
    p55_Ez t h3 hJ (x - 1) y (x - 1 - 1) x (y - 1) (y + 1) rfl (by ring) rfl rfl (by omega)
      (Or.inr (Or.inl hw))
  have e2 : state (t + 1) (x + 1) y = true :=
    p55_Ez t h3 hJ (x + 1) y x (x + 1 + 1) (y - 1) (y + 1) (by ring) rfl rfl rfl (by omega)
      (Or.inl hw)
  have e3 : state (t + 1) x (y - 1) = true :=
    p55_Ez t h3 hJ x (y - 1) (x - 1) (x + 1) (y - 1 - 1) y rfl rfl rfl (by ring) (by omega)
      (Or.inr (Or.inr (Or.inr hw)))
  have e4 : state (t + 1) x (y + 1) = true :=
    p55_Ez t h3 hJ x (y + 1) (x - 1) (x + 1) y (y + 1 + 1) rfl rfl (by ring) rfl (by omega)
      (Or.inr (Or.inr (Or.inl hw)))
  rw [p55_ev (t + 1) x y (x - 1) (x + 1) (y - 1) (y + 1) true true true true true
    rfl rfl rfl rfl e0 e1 e2 e3 e4]
  decide

/-- Two steps for a cell with `x + y` odd that is ON and not adjacent to the origin, in terms
of the eight cells at distance 2. -/
lemma p55_two (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) (x y : ℤ) (h : (x + y) % 2 = 1)
    (hw : state t x y = true)
    (hno : ¬((y = 0 ∧ (x = 1 ∨ x = -1)) ∨ (x = 0 ∧ (y = 1 ∨ y = -1))))
    (a1 a2 a3 a4 b1 b2 b3 b4 : Bool)
    (ha1 : state t (x - 2) y = a1) (ha2 : state t (x + 2) y = a2)
    (ha3 : state t x (y - 2) = a3) (ha4 : state t x (y + 2) = a4)
    (hb1 : state t (x - 1) (y - 1) = b1) (hb2 : state t (x - 1) (y + 1) = b2)
    (hb3 : state t (x + 1) (y - 1) = b3) (hb4 : state t (x + 1) (y + 1) = b4) :
    state (t + 1 + 1) x y =
      p55_nx false (!(a1 && true && b1 && b2)) (!(true && a2 && b3 && b4))
        (!(b1 && b3 && a3 && true)) (!(b2 && b4 && true && a4)) := by
  subst ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
  have e0 : state (t + 1) x y = false := by
    have hh := p55_E1 t h3 hJ x y h
    rw [hw] at hh
    exact hh
  have e1 := p55_E2 t hJ (x - 1) y (x - 2) x (y - 1) (y + 1) (by ring) (by ring) rfl rfl
    (by omega) (by omega)
  have e2 := p55_E2 t hJ (x + 1) y x (x + 2) (y - 1) (y + 1) (by ring) (by ring) rfl rfl
    (by omega) (by omega)
  have e3 := p55_E2 t hJ x (y - 1) (x - 1) (x + 1) (y - 2) y rfl rfl (by ring) (by ring)
    (by omega) (by omega)
  have e4 := p55_E2 t hJ x (y + 1) (x - 1) (x + 1) y (y + 2) rfl rfl (by ring) (by ring)
    (by omega) (by omega)
  rw [hw] at e1 e2 e3 e4
  exact p55_ev (t + 1) x y (x - 1) (x + 1) (y - 1) (y + 1) _ _ _ _ _ rfl rfl rfl rfl e0 e1 e2 e3 e4

/-- The wedge condition is preserved. -/
lemma p55_wedge (t : ℕ) (h3 : 3 ≤ t) (hJ : p55_J t) (x y : ℤ) (hx : x % 2 = 1)
    (hy : y % 2 = 0) (hx0 : 0 < x) (hxy : x < y) : state (t + 1 + 1) x y = true := by
  have hw : state t x y = true := hJ.2.2.1 x y hx hy hx0 hxy
  have ha1 : state t (x - 2) y = true :=
    p55_W t hJ (x - 2) y (by omega) hy (Or.inl ⟨by omega, by omega⟩)
  have ha4 : state t x (y + 2) = true :=
    p55_W t hJ x (y + 2) hx (by omega) (Or.inl ⟨by omega, by omega⟩)
  have h2 : state t (x + 2) y = true ∨ state t (x + 1) (y + 1) = false := by
    by_cases hy1 : y = x + 1
    · have e1 : y + 1 = x + 2 := by omega
      have e2 : x + 1 = y := by omega
      have e : state t (x + 1) (y + 1) = state t (x + 2) y := by
        rw [← p55_symt t (x + 1) (y + 1), e1, e2]
      rcases Bool.eq_false_or_eq_true (state t (x + 2) y) with hh | hh
      · exact Or.inl hh
      · exact Or.inr (e.trans hh)
    · exact Or.inl (p55_W t hJ (x + 2) y (by omega) hy (Or.inl ⟨by omega, by omega⟩))
  have h4 : state t x (y - 2) = true ∨ state t (x - 1) (y - 1) = false := by
    by_cases hy1 : y = x + 1
    · have e1 : y - 1 = x := by omega
      have e2 : x - 1 = y - 2 := by omega
      have e : state t (x - 1) (y - 1) = state t x (y - 2) := by
        rw [← p55_symt t (x - 1) (y - 1), e1, e2]
      rcases Bool.eq_false_or_eq_true (state t x (y - 2)) with hh | hh
      · exact Or.inl hh
      · exact Or.inr (e.trans hh)
    · exact Or.inl (p55_W t hJ x (y - 2) hx (by omega) (Or.inl ⟨by omega, by omega⟩))
  rw [p55_two t h3 hJ x y (by omega) hw (by omega) true _ _ true _ _ _ _ ha1 rfl rfl ha4
    rfl rfl rfl rfl]
  exact p55_b6 _ _ _ _ _ _ h2 h4

/-- The tip of the x-axis: the cell `(t + 2, 0)` turns OFF. -/
lemma p55_tip (t : ℕ) (ht : t % 2 = 1) (h3 : 3 ≤ t) (hJ : p55_J t) :
    state (t + 1 + 1) ((t : ℤ) + 2) 0 = false := by
  have ha1 : state t ((t : ℤ) + 2 - 2) 0 = false := by
    rw [show (t : ℤ) + 2 - 2 = t by ring]
    exact p55_AX t hJ t (by omega) (by omega) (by omega)
  rw [p55_two t h3 hJ ((t : ℤ) + 2) 0 (by omega) (p55_farO t ht _ _ (by omega)) (by omega)
    false true true true true true true true ha1
    (p55_farO t ht _ _ (by omega)) (p55_farO t ht _ _ (by omega)) (p55_farO t ht _ _ (by omega))
    (p55_farO t ht _ _ (by omega)) (p55_farO t ht _ _ (by omega)) (p55_farO t ht _ _ (by omega))
    (p55_farO t ht _ _ (by omega))]
  decide

lemma p55_Jstep (t : ℕ) (ht : t % 2 = 1) (h3 : 3 ≤ t) (hJ : p55_J t) : p55_J (t + 1 + 1) := by
  refine ⟨fun x y h h0 => p55_F1 t h3 hJ x y h h0, p55_F2 t h3 hJ,
    fun x y hx hy hx0 hxy => p55_wedge t h3 hJ x y hx hy hx0 hxy, ?_⟩
  intro x hx hx0 hxt
  rcases (by omega : x ≤ (t : ℤ) ∨ x = (t : ℤ) + 2) with h | h
  · exact p55_F3 t h3 hJ x 0 (by omega) (hJ.2.2.2 x hx hx0 h)
  · rw [h]
    exact p55_tip t ht h3 hJ

lemma p55_J3 : p55_J 3 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro x y h h0
    rcases (by omega : ((3 : ℤ) < x + y ∨ (3 : ℤ) < x - y ∨ (3 : ℤ) < y - x ∨ (3 : ℤ) < -x - y) ∨
        (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with hf | ⟨hx1, hx2, hy1, hy2⟩
    · exact p55_farO 3 (by decide) x y (by omega)
    · interval_cases x <;> interval_cases y <;> first | omega | decide
  · intro x y hx hy hx0 hxy
    by_cases h12 : x = 1 ∧ y = 2
    · obtain ⟨rfl, rfl⟩ := h12
      decide
    · exact p55_farO 3 (by decide) x y (Or.inl (by omega))
  · intro x hx hx0 hx3
    rcases (by omega : x = 1 ∨ x = 3) with rfl | rfl <;> decide

lemma p55_Jall (j : ℕ) : p55_J (2 * j + 3) := by
  induction j with
  | zero => exact p55_J3
  | succ j ih => exact p55_Jstep (2 * j + 3) (by omega) (by omega) ih

/-- Even stages: the x-axis is ON exactly on `[-t - 1, t + 1]`. -/
lemma p55_axE (t : ℕ) (ht : t % 2 = 1) (h3 : 3 ≤ t) (hJ : p55_J t) (x : ℤ) :
    state (t + 1) x 0 = decide (-((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((t + 1 : ℕ) : ℤ)) := by
  rcases (by omega : (x < -((t : ℤ) + 1) ∨ (t : ℤ) + 1 < x) ∨
      (-((t : ℤ) + 1) ≤ x ∧ x ≤ (t : ℤ) + 1)) with hx | hx
  · have hd : decide (-((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((t + 1 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have hb : decide ((t + 1) % 2 = 1) = false := decide_eq_false (by omega)
    rw [p55_far (t + 1) x 0 (by omega), hd, hb]
  · have hd : decide (-((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((t + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    rw [hd]
    rcases (by omega : x % 2 = 1 ∨ x % 2 = 0) with hp | hp
    · have hh := p55_E1 t h3 hJ x 0 (by omega)
      rw [p55_AX t hJ x hp (by omega) (by omega)] at hh
      exact hh
    · rcases (by omega : 0 < x ∨ x ≤ 0) with hs | hs
      · exact p55_Ez t h3 hJ x 0 (x - 1) (x + 1) (0 - 1) (0 + 1) rfl rfl rfl rfl (by omega)
          (Or.inl (p55_AX t hJ (x - 1) (by omega) (by omega) (by omega)))
      · exact p55_Ez t h3 hJ x 0 (x - 1) (x + 1) (0 - 1) (0 + 1) rfl rfl rfl rfl (by omega)
          (Or.inr (Or.inl (p55_AX t hJ (x + 1) (by omega) (by omega) (by omega))))

/-- The x-axis at the even stages `2 j + 2`: ON exactly on `[-n, n]`. -/
lemma p55_rowE (j : ℕ) (x : ℤ) :
    state (2 * j + 2) x 0 = decide (-((2 * j + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * j + 2 : ℕ) : ℤ)) := by
  cases j with
  | zero =>
    rcases (by omega : (x < -2 ∨ 2 < x) ∨ (-2 ≤ x ∧ x ≤ 2)) with h | ⟨h1, h2⟩
    · have hd : decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) = false :=
        decide_eq_false (by omega)
      have hb : decide ((2 * 0 + 2) % 2 = 1) = false := by decide
      rw [p55_far (2 * 0 + 2) x 0 (by omega), hd, hb]
    · interval_cases x <;> decide
  | succ j => exact p55_axE (2 * j + 3) (by omega) (by omega) (p55_Jall j) x

/-- The x-axis at the odd stages `2 j + 3`: ON exactly at the even `x ≠ 0` and outside `[-n, n]`. -/
lemma p55_rowO (j : ℕ) (x : ℤ) :
    state (2 * j + 3) x 0 = decide ((x % 2 = 0 ∧ x ≠ 0) ∨ x < -((2 * j + 3 : ℕ) : ℤ) ∨
      ((2 * j + 3 : ℕ) : ℤ) < x) := by
  have hJ := p55_Jall j
  rcases (by omega : (x < -((2 * j + 3 : ℕ) : ℤ) ∨ ((2 * j + 3 : ℕ) : ℤ) < x) ∨
      (x % 2 = 0 ∧ x ≠ 0) ∨ x = 0 ∨
      (x % 2 = 1 ∧ -((2 * j + 3 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * j + 3 : ℕ) : ℤ))) with h | h | h | h
  · rw [p55_farO (2 * j + 3) (by omega) x 0 (by omega)]
    exact (decide_eq_true (by omega)).symm
  · rw [hJ.1 x 0 (by omega) (by omega)]
    exact (decide_eq_true (by omega)).symm
  · rw [h, hJ.2.1]
    exact (decide_eq_false (by omega)).symm
  · rw [p55_AX (2 * j + 3) hJ x h.1 h.2.1 h.2.2]
    exact (decide_eq_false (by omega)).symm

lemma p55_geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma p55_geo_rev (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) + 1 = 2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (n + 1)]
    rfl
  rw [h]
  exact p55_geo (n + 1)

/-- Even stages from 2 on: all `n + 1` digits are 1. -/
lemma p55_aE (j : ℕ) : a (2 * j + 2) + 1 = 2 ^ (2 * j + 2 + 1) := by
  unfold a
  have e : ∀ i ∈ Finset.range (2 * j + 2 + 1),
      (state (2 * j + 2) (((i : ℕ) : ℤ)) 0).toNat * 2 ^ (2 * j + 2 - i) = 2 ^ (2 * j + 2 - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state (2 * j + 2) (((i : ℕ) : ℤ)) 0 = true := by
      rw [p55_rowE j]
      exact decide_eq_true (by omega)
    rw [hs]
    simp
  rw [Finset.sum_congr rfl e]
  exact p55_geo_rev (2 * j + 2)

/-- The digit of weight `2 ^ e` at an odd stage (right reading): 1 iff `e` is odd
(and below the leading position). -/
def p55_H (e : ℕ) : ℕ := if e % 2 = 1 then 2 ^ e else 0

lemma p55_halt (m : ℕ) : 3 * ∑ k ∈ Finset.range (2 * m + 1), p55_H k + 2 = 2 * 4 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have g1 : p55_H (2 * m + 1) = 2 ^ (2 * m + 1) := by
      unfold p55_H
      rw [if_pos (by omega : (2 * m + 1) % 2 = 1)]
    have g2 : p55_H (2 * m + 1 + 1) = 0 := by
      unfold p55_H
      rw [if_neg (by omega : ¬((2 * m + 1 + 1) % 2 = 1))]
    have e0 : (2 : ℕ) ^ (2 * m) = 4 ^ m := by
      rw [pow_mul]
      norm_num
    have e : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, e0]
      ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, g1, g2, e, pow_succ 4 m]
    omega

/-- Odd stages from 3 on. -/
lemma p55_aO (j : ℕ) : 3 * a (2 * j + 3) + 2 = 2 * 4 ^ (j + 1) := by
  unfold a
  have z : (state (2 * j + 3) (((0 : ℕ) : ℤ)) 0).toNat * 2 ^ (2 * j + 3 - 0) = 0 := by
    have hs : state (2 * j + 3) (((0 : ℕ) : ℤ)) 0 = false := by
      rw [p55_rowO j]
      exact decide_eq_false (by omega)
    rw [hs]
    simp
  have e : ∀ i ∈ Finset.range (2 * j + 3),
      (state (2 * j + 3) (((i + 1 : ℕ) : ℤ)) 0).toNat * 2 ^ (2 * j + 3 - (i + 1)) = p55_H (2 * j + 2 - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have ex : 2 * j + 3 - (i + 1) = 2 * j + 2 - i := by omega
    by_cases hc : (2 * j + 2 - i) % 2 = 1
    · have hs : state (2 * j + 3) (((i + 1 : ℕ) : ℤ)) 0 = true := by
        rw [p55_rowO j]
        exact decide_eq_true (by omega)
      unfold p55_H
      rw [ex, hs, if_pos hc]
      simp
    · have hs : state (2 * j + 3) (((i + 1 : ℕ) : ℤ)) 0 = false := by
        rw [p55_rowO j]
        exact decide_eq_false (by omega)
      unfold p55_H
      rw [ex, hs, if_neg hc]
      simp
  have hr : ∑ i ∈ Finset.range (2 * j + 3), p55_H (2 * j + 2 - i) =
      ∑ k ∈ Finset.range (2 * j + 3), p55_H k := by
    rw [← Finset.sum_range_reflect p55_H (2 * j + 3)]
    rfl
  rw [Finset.sum_range_succ', z, Finset.sum_congr rfl e, hr, add_zero]
  exact p55_halt (j + 1)

lemma p55_a0 : a 0 = 1 := by decide
lemma p55_a1 : a 1 = 2 := by decide
lemma p55_a2 : a 2 = 7 := by
  have h : a 2 + 1 = 2 ^ (2 * 0 + 2 + 1) := p55_aE 0
  norm_num at h
  omega
lemma p55_a3 : a 3 = 2 := by
  have h : 3 * a (3) + 2 = 2 * 4 ^ (0 + 1) := p55_aO 0
  norm_num at h
  omega
lemma p55_a4 : a 4 = 31 := by
  have h : a 4 + 1 = 2 ^ (2 * 1 + 2 + 1) := p55_aE 1
  norm_num at h
  omega
lemma p55_a5 : a 5 = 10 := by
  have h : 3 * a (5) + 2 = 2 * 4 ^ (1 + 1) := p55_aO 1
  norm_num at h
  omega

lemma p55_rec (m : ℕ) : (a (m + 6) : ℤ) = 5 * a (m + 4) - 4 * a (m + 2) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : a (2 * i + 6) + 1 = 2 ^ (2 * (i + 2) + 2 + 1) := p55_aE (i + 2)
    have h2 : a (2 * i + 4) + 1 = 2 ^ (2 * (i + 1) + 2 + 1) := p55_aE (i + 1)
    have h3 : a (2 * i + 2) + 1 = 2 ^ (2 * i + 2 + 1) := p55_aE i
    have e1 : (2 : ℕ) ^ (2 * (i + 2) + 2 + 1) = 16 * 2 ^ (2 * i + 2 + 1) := by ring
    have e2 : (2 : ℕ) ^ (2 * (i + 1) + 2 + 1) = 4 * 2 ^ (2 * i + 2 + 1) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have h1 : 3 * a (2 * i + 1 + 6) + 2 = 2 * 4 ^ (i + 1 + 2) := p55_aO (i + 2)
    have h2 : 3 * a (2 * i + 1 + 4) + 2 = 2 * 4 ^ (i + 1 + 1) := p55_aO (i + 1)
    have h3 : 3 * a (2 * i + 1 + 2) + 2 = 2 * 4 ^ (i + 1) := p55_aO i
    have e1 : (4 : ℕ) ^ (i + 1 + 2) = 16 * 4 ^ (i + 1) := by ring
    have e2 : (4 : ℕ) ^ (i + 1 + 1) = 4 * 4 ^ (i + 1) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega

end A282803Corrected

open OMA.S_oeis_a282803_c2 A282803Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282803_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hp
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨(n - 2) / 2, by omega⟩
    have h : a (2 * j + 2) + 1 = 2 ^ (2 * j + 2 + 1) := p55_aE j
    have hz : (a (2 * j + 2) : ℤ) + 1 = 2 ^ (2 * j + 2 + 1) := by exact_mod_cast h
    omega
  · intro n hn hp
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 3 := ⟨(n - 3) / 2, by omega⟩
    have h : 3 * a (2 * j + 3) + 2 = 2 * 4 ^ (j + 1) := p55_aO j
    have e : 2 * (4 : ℕ) ^ (j + 1) = 2 ^ (2 * j + 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      ring
    rw [e] at h
    have hz : 3 * (a (2 * j + 3) : ℤ) + 2 = 2 ^ (2 * j + 3) := by exact_mod_cast h
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 2 = m + 4 := by omega
    have e2 : m + 6 - 4 = m + 2 := by omega
    rw [e1, e2]
    exact p55_rec m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : ℤ⟦X⟧) =
        1 - C 5 * X ^ 2 + C 4 * X ^ 4 := by
      rw [← hC 5, ← hC 4]
      ring
    have h2 : (1 + 2 * X + 2 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 5 : ℤ⟦X⟧) =
        1 + C 2 * X ^ 1 + C 2 * X ^ 2 - C 8 * X ^ 3 + C 8 * X ^ 5 := by
      rw [← hC 2, ← hC 8]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 5) (X ^ 2),
      mul_left_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 4) (X ^ 4)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C,
      coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [p55_a0, p55_a1, p55_a2, p55_a3, p55_a4, p55_a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 2 = m + 4 := by omega
      have e2 : m + 6 - 4 = m + 2 := by omega
      simp only [e1, e2]
      have hr := p55_rec m
      simp
      linarith


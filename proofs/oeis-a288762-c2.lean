import OMAStatements.S_oeis_a288762_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_oeis_a288762_c2

namespace OMA.P_oeis_a288762_c2

open PowerSeries

def Sym (f : ℤ → ℤ → Bool) : Prop :=
  (∀ x y, f (-x) y = f x y) ∧ (∀ x y, f x (-y) = f x y) ∧ (∀ x y, f y x = f x y)

lemma sym_step {s : ℤ → ℤ → Bool} (hs : Sym s) : Sym (step s) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold step
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    rw [h1, h2, hs.1 x y, hs.1 (x + 1) y, hs.1 (x - 1) y, hs.1 x (y - 1), hs.1 x (y + 1)]
    congr 1; omega
  · unfold step
    have h1 : -y - 1 = -(y + 1) := by omega
    have h2 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, hs.2.1 x y, hs.2.1 (x - 1) y, hs.2.1 (x + 1) y, hs.2.1 x (y + 1), hs.2.1 x (y - 1)]
    congr 1; omega
  · unfold step
    rw [hs.2.2 y x, hs.2.2 (y - 1) x, hs.2.2 (y + 1) x, hs.2.2 y (x - 1), hs.2.2 y (x + 1)]
    congr 1; omega

lemma eq_of_sym_octant {f g : ℤ → ℤ → Bool} (hf : Sym f) (hg : Sym g)
    (h : ∀ x y : ℤ, 0 ≤ y → y ≤ x → f x y = g x y) : ∀ x y : ℤ, f x y = g x y := by
  have hq : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → f x y = g x y := by
    intro x y hx hy
    by_cases hyx : y ≤ x
    · exact h x y hy hyx
    · rw [← hf.2.2 x y, ← hg.2.2 x y]
      exact h y x hx (by omega)
  have hny : ∀ x y : ℤ, 0 ≤ y → f x y = g x y := by
    intro x y hy
    by_cases hx : 0 ≤ x
    · exact hq x y hx hy
    · rw [← hf.1 x y, ← hg.1 x y]
      exact hq (-x) y (by omega) hy
  intro x y
  by_cases hy : 0 ≤ y
  · exact hny x y hy
  · rw [← hf.2.1 x y, ← hg.2.1 x y]
    exact hny x (-y) (by omega)

def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
def s1 (x y : ℤ) : Bool := decide (¬ (x = 0 ∧ y = 0))
def s2 (x y : ℤ) : Bool := decide (|x| + |y| ≤ 1)
def s3 (x y : ℤ) : Bool := decide (¬ (|x| + |y| ≤ 1))
def s4 (x y : ℤ) : Bool := decide (|x| + |y| ≤ 2)
def s5 (x y : ℤ) : Bool := decide (¬ ((y = 0 ∧ |x| ≤ 2) ∨ (x = 0 ∧ |y| ≤ 2)))

def evenState (k : ℕ) (x y : ℤ) : Bool :=
  decide (|x| + |y| ≤ (k : ℤ) ∧ (|x| ≤ 1 ∨ |y| ≤ 1))

def oddState (k : ℕ) (x y : ℤ) : Bool :=
  decide (¬ ((|x| ≤ 1 ∧ |y| ≤ 1) ∨ (y = 0 ∧ |x| ≤ (k : ℤ)) ∨ (x = 0 ∧ |y| ≤ (k : ℤ))))

lemma sym_s0 : Sym s0 :=
  ⟨fun x y => by simp [s0], fun x y => by simp [s0],
    fun x y => by simp only [s0, decide_eq_decide]; tauto⟩

lemma sym_s1 : Sym s1 :=
  ⟨fun x y => by simp [s1], fun x y => by simp [s1],
    fun x y => by simp only [s1, decide_eq_decide]; tauto⟩

lemma sym_s2 : Sym s2 :=
  ⟨fun x y => by simp [s2], fun x y => by simp [s2],
    fun x y => by simp only [s2, decide_eq_decide]; omega⟩

lemma sym_s3 : Sym s3 :=
  ⟨fun x y => by simp [s3], fun x y => by simp [s3],
    fun x y => by simp only [s3, decide_eq_decide]; omega⟩

lemma sym_s4 : Sym s4 :=
  ⟨fun x y => by simp [s4], fun x y => by simp [s4],
    fun x y => by simp only [s4, decide_eq_decide]; omega⟩

lemma sym_s5 : Sym s5 :=
  ⟨fun x y => by simp [s5], fun x y => by simp [s5],
    fun x y => by simp only [s5, decide_eq_decide]; omega⟩

lemma sym_even (k : ℕ) : Sym (evenState k) :=
  ⟨fun x y => by simp [evenState], fun x y => by simp [evenState],
    fun x y => by simp only [evenState, decide_eq_decide]; omega⟩

lemma sym_odd (k : ℕ) : Sym (oddState k) :=
  ⟨fun x y => by simp [oddState], fun x y => by simp [oddState],
    fun x y => by simp only [oddState, decide_eq_decide]; omega⟩

lemma s0_far {u v : ℤ} (hu : 4 ≤ u) : s0 u v = false := decide_eq_false (by omega)
lemma s1_far {u v : ℤ} (hu : 4 ≤ u) : s1 u v = true := decide_eq_true (by omega)
lemma s2_far {u v : ℤ} (hu : 4 ≤ u) : s2 u v = false :=
  decide_eq_false (by have := le_abs_self u; have := abs_nonneg v; omega)
lemma s3_far {u v : ℤ} (hu : 4 ≤ u) : s3 u v = true :=
  decide_eq_true (by have := le_abs_self u; have := abs_nonneg v; omega)
lemma s4_far {u v : ℤ} (hu : 4 ≤ u) : s4 u v = false :=
  decide_eq_false (by have := le_abs_self u; have := abs_nonneg v; omega)
lemma s5_far {u v : ℤ} (hu : 4 ≤ u) : s5 u v = true :=
  decide_eq_true (by have := le_abs_self u; omega)
lemma ev3_far {u v : ℤ} (hu : 4 ≤ u) : evenState 3 u v = false :=
  decide_eq_false (by have := le_abs_self u; have := abs_nonneg v; omega)

lemma step_s0 : ∀ x y, step s0 x y = s1 x y := by
  apply eq_of_sym_octant (sym_step sym_s0) sym_s1
  intro x y hy hyx
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide
  · unfold step
    rw [s0_far (by omega), s0_far (by omega), s0_far (by omega), s0_far (by omega),
      s0_far (by omega), s1_far (by omega)]
    decide

lemma step_s1 : ∀ x y, step s1 x y = s2 x y := by
  apply eq_of_sym_octant (sym_step sym_s1) sym_s2
  intro x y hy hyx
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide
  · unfold step
    rw [s1_far (by omega), s1_far (by omega), s1_far (by omega), s1_far (by omega),
      s1_far (by omega), s2_far (by omega)]
    decide

lemma step_s2 : ∀ x y, step s2 x y = s3 x y := by
  apply eq_of_sym_octant (sym_step sym_s2) sym_s3
  intro x y hy hyx
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide
  · unfold step
    rw [s2_far (by omega), s2_far (by omega), s2_far (by omega), s2_far (by omega),
      s2_far (by omega), s3_far (by omega)]
    decide

lemma step_s3 : ∀ x y, step s3 x y = s4 x y := by
  apply eq_of_sym_octant (sym_step sym_s3) sym_s4
  intro x y hy hyx
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide
  · unfold step
    rw [s3_far (by omega), s3_far (by omega), s3_far (by omega), s3_far (by omega),
      s3_far (by omega), s4_far (by omega)]
    decide

lemma step_s4 : ∀ x y, step s4 x y = s5 x y := by
  apply eq_of_sym_octant (sym_step sym_s4) sym_s5
  intro x y hy hyx
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide
  · unfold step
    rw [s4_far (by omega), s4_far (by omega), s4_far (by omega), s4_far (by omega),
      s4_far (by omega), s5_far (by omega)]
    decide

lemma step_s5 : ∀ x y, step s5 x y = evenState 3 x y := by
  apply eq_of_sym_octant (sym_step sym_s5) (sym_even 3)
  intro x y hy hyx
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> decide
  · unfold step
    rw [s5_far (by omega), s5_far (by omega), s5_far (by omega), s5_far (by omega),
      s5_far (by omega), ev3_far (by omega)]
    decide

lemma ev_T {k : ℕ} {u v : ℤ}
    (h : (u + v ≤ (k : ℤ) ∧ u - v ≤ (k : ℤ) ∧ -u + v ≤ (k : ℤ) ∧ -u - v ≤ (k : ℤ)) ∧
      ((-1 ≤ u ∧ u ≤ 1) ∨ (-1 ≤ v ∧ v ≤ 1))) :
    evenState k u v = true := by
  unfold evenState
  rw [decide_eq_true_eq]
  cases abs_cases u <;> cases abs_cases v <;> omega

lemma ev_F {k : ℕ} {u v : ℤ}
    (h : ¬ ((u + v ≤ (k : ℤ) ∧ u - v ≤ (k : ℤ) ∧ -u + v ≤ (k : ℤ) ∧ -u - v ≤ (k : ℤ)) ∧
      ((-1 ≤ u ∧ u ≤ 1) ∨ (-1 ≤ v ∧ v ≤ 1)))) :
    evenState k u v = false := by
  unfold evenState
  rw [decide_eq_false_iff_not]
  cases abs_cases u <;> cases abs_cases v <;> omega

lemma od_T {k : ℕ} {u v : ℤ}
    (h : ¬ (((-1 ≤ u ∧ u ≤ 1) ∧ (-1 ≤ v ∧ v ≤ 1)) ∨
      (v = 0 ∧ -(k : ℤ) ≤ u ∧ u ≤ (k : ℤ)) ∨
      (u = 0 ∧ -(k : ℤ) ≤ v ∧ v ≤ (k : ℤ)))) :
    oddState k u v = true := by
  unfold oddState
  rw [decide_eq_true_eq]
  cases abs_cases u <;> cases abs_cases v <;> omega

lemma od_F {k : ℕ} {u v : ℤ}
    (h : ((-1 ≤ u ∧ u ≤ 1) ∧ (-1 ≤ v ∧ v ≤ 1)) ∨
      (v = 0 ∧ -(k : ℤ) ≤ u ∧ u ≤ (k : ℤ)) ∨
      (u = 0 ∧ -(k : ℤ) ≤ v ∧ v ≤ (k : ℤ))) :
    oddState k u v = false := by
  unfold oddState
  rw [decide_eq_false_iff_not, not_not]
  cases abs_cases u <;> cases abs_cases v <;> omega

lemma step_even (k : ℕ) (hk : 3 ≤ k) : ∀ x y, step (evenState k) x y = oddState k x y := by
  apply eq_of_sym_octant (sym_step (sym_even k)) (sym_odd k)
  intro x y hy hyx
  by_cases hx1 : x ≤ 1
  · rcases (show (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold step
      rw [ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega),
        od_F (by omega)]
      decide
    · unfold step
      rw [ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega),
        od_F (by omega)]
      decide
    · unfold step
      rw [ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega),
        od_F (by omega)]
      decide
  · by_cases hy0 : y = 0
    · subst hy0
      by_cases h1 : x + 1 ≤ (k : ℤ)
      · unfold step
        rw [ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega),
          od_F (by omega)]
        decide
      · by_cases h2 : x = (k : ℤ)
        · unfold step
          rw [ev_T (by omega), ev_T (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega),
            od_F (by omega)]
          decide
        · by_cases h3 : x = (k : ℤ) + 1
          · unfold step
            rw [ev_F (by omega), ev_T (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega),
              od_T (by omega)]
            decide
          · unfold step
            rw [ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega),
              od_T (by omega)]
            decide
    · by_cases hy1 : y = 1
      · subst hy1
        by_cases h1 : x + 2 ≤ (k : ℤ)
        · unfold step
          rw [ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_T (by omega), ev_F (by omega),
            od_T (by omega)]
          decide
        · by_cases h2 : x + 1 = (k : ℤ)
          · unfold step
            rw [ev_T (by omega), ev_T (by omega), ev_F (by omega), ev_T (by omega), ev_F (by omega),
              od_T (by omega)]
            decide
          · by_cases h3 : x = (k : ℤ)
            · unfold step
              rw [ev_F (by omega), ev_T (by omega), ev_F (by omega), ev_T (by omega), ev_F (by omega),
                od_T (by omega)]
              decide
            · unfold step
              rw [ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega),
                od_T (by omega)]
              decide
      · by_cases hy2 : y = 2
        · subst hy2
          by_cases hx2 : x = 2
          · subst hx2
            unfold step
            rw [ev_F (by omega), ev_T (by omega), ev_F (by omega), ev_T (by omega), ev_F (by omega),
              od_T (by omega)]
            decide
          · by_cases h1 : x + 1 ≤ (k : ℤ)
            · unfold step
              rw [ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_T (by omega), ev_F (by omega),
                od_T (by omega)]
              decide
            · unfold step
              rw [ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega),
                od_T (by omega)]
              decide
        · unfold step
          rw [ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega), ev_F (by omega),
            od_T (by omega)]
          decide

lemma step_odd (k : ℕ) (hk : 3 ≤ k) : ∀ x y, step (oddState k) x y = evenState (k + 1) x y := by
  apply eq_of_sym_octant (sym_step (sym_odd k)) (sym_even (k + 1))
  intro x y hy hyx
  by_cases hx1 : x ≤ 1
  · rcases (show (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold step
      rw [od_F (by omega), od_F (by omega), od_F (by omega), od_F (by omega), od_F (by omega),
        ev_T (by omega)]
      decide
    · unfold step
      rw [od_F (by omega), od_F (by omega), od_F (by omega), od_F (by omega), od_F (by omega),
        ev_T (by omega)]
      decide
    · unfold step
      rw [od_F (by omega), od_F (by omega), od_T (by omega), od_F (by omega), od_T (by omega),
        ev_T (by omega)]
      decide
  · by_cases hy0 : y = 0
    · subst hy0
      by_cases h1 : x + 1 ≤ (k : ℤ)
      · unfold step
        rw [od_F (by omega), od_F (by omega), od_F (by omega), od_T (by omega), od_T (by omega),
          ev_T (by omega)]
        decide
      · by_cases h2 : x = (k : ℤ)
        · unfold step
          rw [od_F (by omega), od_F (by omega), od_T (by omega), od_T (by omega), od_T (by omega),
            ev_T (by omega)]
          decide
        · by_cases h3 : x = (k : ℤ) + 1
          · unfold step
            rw [od_T (by omega), od_F (by omega), od_T (by omega), od_T (by omega), od_T (by omega),
              ev_T (by omega)]
            decide
          · unfold step
            rw [od_T (by omega), od_T (by omega), od_T (by omega), od_T (by omega), od_T (by omega),
              ev_F (by omega)]
            decide
    · by_cases hy1 : y = 1
      · subst hy1
        by_cases hx2 : x = 2
        · subst hx2
          unfold step
          rw [od_T (by omega), od_F (by omega), od_T (by omega), od_F (by omega), od_T (by omega),
            ev_T (by omega)]
          decide
        · by_cases h1 : x ≤ (k : ℤ)
          · unfold step
            rw [od_T (by omega), od_T (by omega), od_T (by omega), od_F (by omega), od_T (by omega),
              ev_T (by omega)]
            decide
          · unfold step
            rw [od_T (by omega), od_T (by omega), od_T (by omega), od_T (by omega), od_T (by omega),
              ev_F (by omega)]
            decide
      · unfold step
        rw [od_T (by omega), od_T (by omega), od_T (by omega), od_T (by omega), od_T (by omega),
          ev_F (by omega)]
        decide

lemma state_0 : state 0 = s0 := rfl
lemma state_1 : state 1 = s1 := by
  funext x y; change step (state 0) x y = s1 x y; rw [state_0]; exact step_s0 x y
lemma state_2 : state 2 = s2 := by
  funext x y; change step (state 1) x y = s2 x y; rw [state_1]; exact step_s1 x y
lemma state_3 : state 3 = s3 := by
  funext x y; change step (state 2) x y = s3 x y; rw [state_2]; exact step_s2 x y
lemma state_4 : state 4 = s4 := by
  funext x y; change step (state 3) x y = s4 x y; rw [state_3]; exact step_s3 x y
lemma state_5 : state 5 = s5 := by
  funext x y; change step (state 4) x y = s5 x y; rw [state_4]; exact step_s4 x y
lemma state_6 : state 6 = evenState 3 := by
  funext x y; change step (state 5) x y = evenState 3 x y; rw [state_5]; exact step_s5 x y

lemma state_pair (m : ℕ) :
    state (2 * (m + 3)) = evenState (m + 3) ∧
    state (2 * (m + 3) + 1) = oddState (m + 3) := by
  induction m with
  | zero =>
    refine ⟨state_6, ?_⟩
    funext x y
    change step (state 6) x y = oddState 3 x y
    rw [state_6]
    exact step_even 3 (by omega) x y
  | succ m ih =>
    have hev : state (2 * (m + 4)) = evenState (m + 4) := by
      have hidx : 2 * (m + 4) = (2 * (m + 3) + 1) + 1 := by omega
      rw [hidx]
      funext x y
      change step (state (2 * (m + 3) + 1)) x y = evenState (m + 3 + 1) x y
      rw [ih.2]
      exact step_odd (m + 3) (by omega) x y
    refine ⟨hev, ?_⟩
    funext x y
    change step (state (2 * (m + 4))) x y = oddState (m + 4) x y
    rw [hev]
    exact step_even (m + 4) (by omega) x y

lemma a_0 : a 0 = 1 := by unfold a; rw [state_0]; decide
lemma a_1 : a 1 = 2 := by unfold a; rw [state_1]; decide
lemma a_2 : a 2 = 1 := by unfold a; rw [state_2]; decide
lemma a_3 : a 3 = 14 := by unfold a; rw [state_3]; decide
lemma a_4 : a 4 = 3 := by unfold a; rw [state_4]; decide
lemma a_5 : a 5 = 62 := by unfold a; rw [state_5]; decide

lemma a_even (n : ℕ) (hn : 5 < n) (he : n % 2 = 0) : a n = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * (m + 3) := ⟨n / 2 - 3, by omega⟩
  unfold a
  rw [(state_pair m).1]
  have hr : 2 * (m + 3) + 1 = (2 * m + 5) + 1 + 1 := by omega
  rw [hr, Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range (2 * m + 5),
      (evenState (m + 3) ((i : ℤ) - ↑(2 * (m + 3))) ((i : ℤ) - ↑(2 * (m + 3)))).toNat *
        2 ^ (2 * (m + 3) - i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ev_F (by omega)]
    simp
  rw [hz, ev_T (by omega), ev_T (by omega)]
  have hs1 : 2 * (m + 3) - (2 * m + 5) = 1 := by omega
  have hs0 : 2 * (m + 3) - (2 * m + 5 + 1) = 0 := by omega
  rw [hs1, hs0]
  decide

lemma sum_pow_two_rev (N : ℕ) :
    ∑ i ∈ Finset.range N, 2 ^ (N + 1 - i) = 2 * (2 ^ (N + 1) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ i ∈ Finset.range (N + 1), 2 ^ (N + 2 - i) =
        ∑ i ∈ Finset.range (N + 1), 2 * 2 ^ (N + 1 - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have he : N + 2 - i = (N + 1 - i) + 1 := by omega
      rw [he, pow_succ']
    rw [hsplit, ← Finset.mul_sum, Finset.sum_range_succ, ih]
    have hsub : N + 1 - N = 1 := by omega
    rw [hsub, pow_one, show N + 2 = (N + 1) + 1 by omega, pow_succ']
    have hge : 2 ≤ 2 ^ (N + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma a_odd (n : ℕ) (hn : 5 < n) (ho : n % 2 = 1) : a n = 2 * (2 ^ n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * (m + 3) + 1 := ⟨n / 2 - 3, by omega⟩
  unfold a
  rw [(state_pair m).2]
  have hr : (2 * (m + 3) + 1) + 1 = (2 * m + 6) + 1 + 1 := by omega
  rw [hr, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : ∑ i ∈ Finset.range (2 * m + 6),
      (oddState (m + 3) ((i : ℤ) - ↑(2 * (m + 3) + 1)) ((i : ℤ) - ↑(2 * (m + 3) + 1))).toNat *
        2 ^ ((2 * (m + 3) + 1) - i) =
      ∑ i ∈ Finset.range (2 * m + 6), 2 ^ ((2 * m + 6) + 1 - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [od_T (by omega)]
    have he : 2 * (m + 3) + 1 - i = (2 * m + 6) + 1 - i := by omega
    simp [he]
  rw [hsum, od_F (by omega), od_F (by omega), sum_pow_two_rev (2 * m + 6)]
  have hn_eq : 2 * (m + 3) + 1 = 2 * m + 6 + 1 := by omega
  simp [hn_eq]

lemma a_rec (n : ℕ) (hn : 9 < n) : (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  by_cases hp : n % 2 = 0
  · rw [a_even n (by omega) hp, a_even (n - 2) (by omega) (by omega),
      a_even (n - 4) (by omega) (by omega)]
    norm_num
  · have ho : n % 2 = 1 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e4 : m + 4 - 4 = m := by omega
    rw [e2, e4, a_odd (m + 4) (by omega) ho, a_odd (m + 2) (by omega) (by omega),
      a_odd m (by omega) (by omega)]
    have hge4 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hge2 : 2 ≤ 2 ^ (m + 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hge0 : 2 ≤ 2 ^ (m + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    zify [hge4, hge2, hge0]
    rw [pow_add, pow_add]
    ring

lemma a_6 : a 6 = 3 := a_even 6 (by omega) (by omega)
lemma a_7 : a 7 = 252 := by rw [a_odd 7 (by omega) (by omega)]; norm_num
lemma a_8 : a 8 = 3 := a_even 8 (by omega) (by omega)
lemma a_9 : a 9 = 1020 := by rw [a_odd 9 (by omega) (by omega)]; norm_num

lemma a_gf :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 2 * X - 4 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 - 8 * X ^ 6 - 2 * X ^ 7 + 8 * X ^ 9 := by
  let s : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hden : s * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      C (1 : ℤ) * (s * X ^ 0) + C (-5 : ℤ) * (s * X ^ 2) + C (4 : ℤ) * (s * X ^ 4) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hnum : (1 + 2 * X - 4 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 - 8 * X ^ 6 - 2 * X ^ 7 +
      8 * X ^ 9 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (2 : ℤ) * X ^ 1 + C (-4 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 3 +
      C (2 : ℤ) * X ^ 4 + C (-8 : ℤ) * X ^ 6 + C (-2 : ℤ) * X ^ 7 + C (8 : ℤ) * X ^ 9 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hden, hnum]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, s, coeff_mk]
  by_cases hn : n ≤ 9
  · interval_cases n <;> norm_num [a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9]
  · have h := a_rec n (by omega)
    simp (disch := omega) only [if_neg, if_pos, Nat.sub_zero]
    linarith only [h]

end OMA.P_oeis_a288762_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a288762_c2.main :=
  ⟨OMA.P_oeis_a288762_c2.a_gf,
   OMA.P_oeis_a288762_c2.a_even,
   OMA.P_oeis_a288762_c2.a_odd,
   OMA.P_oeis_a288762_c2.a_rec⟩

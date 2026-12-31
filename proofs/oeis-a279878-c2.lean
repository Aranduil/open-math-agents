import OMAStatements.S_oeis_a279878_c2
import Mathlib

namespace OMA.OEISA279878C2

open OMA.S_oeis_a279878_c2

open OMA.S_oeis_a279878_c2

open PowerSeries

def tb (c l r d u : Bool) : Bool :=
  Nat.testBit 213 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem state_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    tb (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

theorem tb_swap : ∀ c l r d u : Bool, tb c l r u d = tb c l r d u := by decide

theorem tb_off_le2 : ∀ l r d u : Bool, (l = false ∨ r = false) → (d = false ∨ u = false) →
    tb false l r d u = true := by decide

theorem tb_on_in : ∀ b : Bool, tb true true true b b = false := by decide

theorem tb_on_tip : ∀ l r : Bool, (l = false ∨ r = false) → tb true l r false false = false := by
  decide

theorem tb_off_in : ∀ b : Bool, tb false false false b b = true := by decide

theorem tb_off_3 : ∀ l r : Bool, (l = true ∧ r = false) ∨ (l = false ∧ r = true) →
    tb false l r true true = true := by decide

theorem tb_on_3 : ∀ l r : Bool, (l = true ∧ r = false) ∨ (l = false ∧ r = true) →
    tb true l r true true = true := by decide

theorem sym_y : ∀ (n : ℕ) (x y : ℤ), state n x (-y) = state n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (x = 0 ∧ -y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih (x - 1) y, ih (x + 1) y,
      show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, ih x (y + 1),
      ih x (y - 1)]
    exact tb_swap _ _ _ _ _

theorem sym_ud (n : ℕ) (x : ℤ) : state n x (0 - 1) = state n x (0 + 1) := by
  have h := sym_y n x 1
  rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
  exact h

theorem B1 (x y : ℤ) :
    tb (decide (x = 0 ∧ y = 0)) (decide (x - 1 = 0 ∧ y = 0)) (decide (x + 1 = 0 ∧ y = 0))
      (decide (x = 0 ∧ y - 1 = 0)) (decide (x = 0 ∧ y + 1 = 0)) =
      decide (1 ≤ x.natAbs + y.natAbs) := by
  by_cases h0 : x = 0 ∧ y = 0 <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : x - 1 = 0 ∧ y = 0 <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : x + 1 = 0 ∧ y = 0 <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : x = 0 ∧ y - 1 = 0 <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : x = 0 ∧ y + 1 = 0 <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  by_cases h5 : 1 ≤ x.natAbs + y.natAbs <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;>
  first | rfl | (exfalso; omega)

theorem B2 (x y : ℤ) :
    tb (decide (1 ≤ x.natAbs + y.natAbs)) (decide (1 ≤ (x - 1).natAbs + y.natAbs)) (decide (1 ≤ (x + 1).natAbs + y.natAbs))
      (decide (1 ≤ x.natAbs + (y - 1).natAbs)) (decide (1 ≤ x.natAbs + (y + 1).natAbs)) =
      decide (x.natAbs + y.natAbs = 1) := by
  by_cases h0 : 1 ≤ x.natAbs + y.natAbs <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : 1 ≤ (x - 1).natAbs + y.natAbs <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : 1 ≤ (x + 1).natAbs + y.natAbs <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : 1 ≤ x.natAbs + (y - 1).natAbs <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : 1 ≤ x.natAbs + (y + 1).natAbs <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  by_cases h5 : x.natAbs + y.natAbs = 1 <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;>
  first | rfl | (exfalso; omega)

theorem B3 (x y : ℤ) :
    tb (decide (x.natAbs + y.natAbs = 1)) (decide ((x - 1).natAbs + y.natAbs = 1)) (decide ((x + 1).natAbs + y.natAbs = 1))
      (decide (x.natAbs + (y - 1).natAbs = 1)) (decide (x.natAbs + (y + 1).natAbs = 1)) =
      decide (2 ≤ x.natAbs + y.natAbs) := by
  by_cases h0 : x.natAbs + y.natAbs = 1 <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : (x - 1).natAbs + y.natAbs = 1 <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : (x + 1).natAbs + y.natAbs = 1 <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : x.natAbs + (y - 1).natAbs = 1 <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : x.natAbs + (y + 1).natAbs = 1 <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  by_cases h5 : 2 ≤ x.natAbs + y.natAbs <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;>
  first | rfl | (exfalso; omega)

theorem s1 (x y : ℤ) : state 1 x y = decide (1 ≤ x.natAbs + y.natAbs) := by
  have e : state 1 x y = tb (state 0 x y) (state 0 (x - 1) y) (state 0 (x + 1) y)
      (state 0 x (y - 1)) (state 0 x (y + 1)) := state_succ 0 x y
  rw [e]
  exact B1 x y

theorem s2 (x y : ℤ) : state 2 x y = decide (x.natAbs + y.natAbs = 1) := by
  have e : state 2 x y = tb (state 1 x y) (state 1 (x - 1) y) (state 1 (x + 1) y)
      (state 1 x (y - 1)) (state 1 x (y + 1)) := state_succ 1 x y
  rw [e, s1 x y, s1 (x - 1) y, s1 (x + 1) y, s1 x (y - 1), s1 x (y + 1)]
  exact B2 x y

theorem s3 (x y : ℤ) : state 3 x y = decide (2 ≤ x.natAbs + y.natAbs) := by
  have e : state 3 x y = tb (state 2 x y) (state 2 (x - 1) y) (state 2 (x + 1) y)
      (state 2 x (y - 1)) (state 2 x (y + 1)) := state_succ 2 x y
  rw [e, s2 x y, s2 (x - 1) y, s2 (x + 1) y, s2 x (y - 1), s2 x (y + 1)]
  exact B3 x y

theorem stepEO (t : ℕ)
    (h1 : ∀ x : ℤ, x.natAbs ≤ t → state (2 * t) x 0 = true)
    (h2 : ∀ x y : ℤ, t + 1 ≤ x.natAbs + y.natAbs → state (2 * t) x y = false) :
    (∀ x : ℤ, x.natAbs ≤ t → state (2 * t + 1) x 0 = false) ∧
    (∀ x y : ℤ, t + 1 ≤ x.natAbs + y.natAbs → state (2 * t + 1) x y = true) := by
  constructor
  · intro x hx
    rw [state_succ, h1 x hx]
    by_cases hlt : x.natAbs + 1 ≤ t
    · rw [h1 (x - 1) (by omega), h1 (x + 1) (by omega), sym_ud]
      exact tb_on_in _
    · rw [h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
      apply tb_on_tip
      rcases le_total 0 x with hx0 | hx0
      · right
        exact h2 (x + 1) 0 (by omega)
      · left
        exact h2 (x - 1) 0 (by omega)
  · intro x y hd
    rw [state_succ, h2 x y hd]
    apply tb_off_le2
    · rcases le_total 0 x with hx0 | hx0
      · right
        exact h2 (x + 1) y (by omega)
      · left
        exact h2 (x - 1) y (by omega)
    · rcases le_total 0 y with hy0 | hy0
      · right
        exact h2 x (y + 1) (by omega)
      · left
        exact h2 x (y - 1) (by omega)

theorem stepOE (t : ℕ) (ht : 1 ≤ t)
    (h1 : ∀ x : ℤ, x.natAbs ≤ t → state (2 * t + 1) x 0 = false)
    (h2 : ∀ x y : ℤ, t + 1 ≤ x.natAbs + y.natAbs → state (2 * t + 1) x y = true) :
    (∀ x : ℤ, x.natAbs ≤ t + 1 → state (2 * (t + 1)) x 0 = true) ∧
    (∀ x y : ℤ, t + 1 + 1 ≤ x.natAbs + y.natAbs → state (2 * (t + 1)) x y = false) := by
  have e : ∀ x y : ℤ, state (2 * (t + 1)) x y =
      tb (state (2 * t + 1) x y) (state (2 * t + 1) (x - 1) y) (state (2 * t + 1) (x + 1) y)
        (state (2 * t + 1) x (y - 1)) (state (2 * t + 1) x (y + 1)) :=
    fun x y => state_succ (2 * t + 1) x y
  constructor
  · intro x hx
    rw [e]
    by_cases hA : x.natAbs + 1 ≤ t
    · rw [h1 x (by omega), h1 (x - 1) (by omega), h1 (x + 1) (by omega), sym_ud]
      exact tb_off_in _
    · by_cases hB : x.natAbs = t
      · rw [h1 x (by omega), h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
        apply tb_off_3
        rcases le_total 0 x with hx0 | hx0
        · right
          exact ⟨h1 (x - 1) (by omega), h2 (x + 1) 0 (by omega)⟩
        · left
          exact ⟨h2 (x - 1) 0 (by omega), h1 (x + 1) (by omega)⟩
      · rw [h2 x 0 (by omega), h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
        apply tb_on_3
        rcases le_total 0 x with hx0 | hx0
        · right
          exact ⟨h1 (x - 1) (by omega), h2 (x + 1) 0 (by omega)⟩
        · left
          exact ⟨h2 (x - 1) 0 (by omega), h1 (x + 1) (by omega)⟩
  · intro x y hd
    rw [e, h2 x y (by omega), h2 (x - 1) y (by omega), h2 (x + 1) y (by omega),
      h2 x (y - 1) (by omega), h2 x (y + 1) (by omega)]
    rfl

theorem base1 : (∀ x : ℤ, x.natAbs ≤ 1 → state (2 * 1 + 1) x 0 = false) ∧
    (∀ x y : ℤ, 1 + 1 ≤ x.natAbs + y.natAbs → state (2 * 1 + 1) x y = true) := by
  constructor
  · intro x hx
    show state 3 x 0 = false
    rw [s3]
    exact decide_eq_false (by omega)
  · intro x y h
    show state 3 x y = true
    rw [s3]
    exact decide_eq_true (by omega)

theorem invO : ∀ t : ℕ, 1 ≤ t →
    ((∀ x : ℤ, x.natAbs ≤ t → state (2 * t + 1) x 0 = false) ∧
    (∀ x y : ℤ, t + 1 ≤ x.natAbs + y.natAbs → state (2 * t + 1) x y = true)) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact base1
  | succ t ht ih =>
    have hE := stepOE t ht ih.1 ih.2
    exact stepEO (t + 1) hE.1 hE.2

theorem axO (t : ℕ) (ht : 1 ≤ t) (x : ℤ) : state (2 * t + 1) x 0 = decide (t + 1 ≤ x.natAbs) := by
  by_cases h : t + 1 ≤ x.natAbs
  · rw [(invO t ht).2 x 0 (by omega), decide_eq_true h]
  · rw [(invO t ht).1 x (by omega), decide_eq_false h]

theorem axE (t : ℕ) (ht : 2 ≤ t) (x : ℤ) : state (2 * t) x 0 = decide (x.natAbs ≤ t) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hE := stepOE s (by omega) (invO s (by omega)).1 (invO s (by omega)).2
  by_cases h : x.natAbs ≤ s + 1
  · rw [hE.1 x h, decide_eq_true h]
  · rw [hE.2 x 0 (by omega), decide_eq_false h]

theorem ax0 (x : ℤ) : state 0 x 0 = decide (x.natAbs = 0) := by
  show decide (x = 0 ∧ (0 : ℤ) = 0) = decide (x.natAbs = 0)
  exact decide_eq_decide.mpr (by omega)

theorem ax1 (x : ℤ) : state 1 x 0 = decide (1 ≤ x.natAbs) := by
  rw [s1]
  exact decide_eq_decide.mpr (by omega)

theorem ax2 (x : ℤ) : state 2 x 0 = decide (x.natAbs = 1) := by
  rw [s2]
  exact decide_eq_decide.mpr (by omega)

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ x : ℤ, state n x 0 = decide (p x.natAbs))
    (hR : ∀ j i : ℕ, j + i = n → (p j ↔ R i)) :
    a n = ∑ i ∈ Finset.range (n + 1), (if R i then (10 : ℤ) ^ i else 0) := by
  have hr := Finset.sum_range_reflect (fun i => if R i then (10 : ℤ) ^ i else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  unfold a
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  rw [h, show (j : ℤ).natAbs = j by omega, toNat_decide_mul]
  exact if_congr (hR j (n - j) (by omega)) rfl rfl

def G : ℕ → ℤ
  | 0 => 0
  | M + 1 => G M + 10 ^ M

theorem lowS (t : ℕ) : ∀ N : ℕ, N ≤ t + 1 →
    ∑ k ∈ Finset.range N, (if k ≤ t then (10 : ℤ) ^ k else 0) = G N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
    intro h
    rw [Finset.sum_range_succ, ih (by omega), if_pos (by omega)]
    rfl

theorem low (t : ℕ) : ∀ M : ℕ,
    ∑ k ∈ Finset.range (t + 1 + M), (if k ≤ t then (10 : ℤ) ^ k else 0) = G (t + 1) := by
  intro M
  induction M with
  | zero => exact lowS t (t + 1) (le_refl _)
  | succ M ih =>
    rw [show t + 1 + (M + 1) = (t + 1 + M) + 1 from rfl, Finset.sum_range_succ, ih,
      if_neg (by omega), add_zero]

theorem high (T : ℕ) : ∀ M : ℕ,
    ∑ k ∈ Finset.range (T + M), (if T ≤ k then (10 : ℤ) ^ k else 0) = 10 ^ T * G M := by
  intro M
  induction M with
  | zero =>
    rw [show T + 0 = T from rfl, Finset.sum_eq_zero (fun k hk => if_neg (by
      have := Finset.mem_range.mp hk
      omega))]
    exact (mul_zero _).symm
  | succ M ih =>
    rw [show T + (M + 1) = (T + M) + 1 from rfl, Finset.sum_range_succ, ih,
      if_pos (by omega), show G (M + 1) = G M + 10 ^ M from rfl, pow_add]
    ring

theorem GC : ∀ M : ℕ, 9 * G M + 1 = 10 ^ M := by
  intro M
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show G (M + 1) = G M + 10 ^ M from rfl, pow_succ]
    linarith

theorem aE (T : ℕ) (hT : 2 ≤ T) : a (2 * T) = 10 ^ T * G (T + 1) := by
  rw [a_of (2 * T) (fun j => j ≤ T) (fun i => T ≤ i) (axE T hT) (by intro j i h; omega),
    show 2 * T + 1 = T + (T + 1) by omega]
  exact high T (T + 1)

theorem aO (t : ℕ) (ht : 1 ≤ t) : a (2 * t + 1) = G (t + 1) := by
  rw [a_of (2 * t + 1) (fun j => t + 1 ≤ j) (fun i => i ≤ t) (axO t ht) (by intro j i h; omega),
    show 2 * t + 1 + 1 = t + 1 + (t + 1) by omega]
  exact low t (t + 1)

theorem a0 : a 0 = 1 := by
  rw [a_of 0 (fun j => j = 0) (fun i => i = 0) ax0 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem a1 : a 1 = 1 := by
  rw [a_of 1 (fun j => 1 ≤ j) (fun i => i = 0) ax1 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem a2 : a 2 = 10 := by
  rw [a_of 2 (fun j => j = 1) (fun i => i = 1) ax2 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem a3 : a 3 = 11 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, aO 1 (by norm_num)]
  norm_num [G]

theorem a4 : a 4 = 11100 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, aE 2 (by norm_num)]
  norm_num [G]

theorem a5 : a 5 = 111 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, aO 2 (by norm_num)]
  norm_num [G]

theorem a6 : a 6 = 1111000 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, aE 3 (by norm_num)]
  norm_num [G]

theorem a7 : a 7 = 1111 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by norm_num, aO 3 (by norm_num)]
  norm_num [G]

theorem a8 : a 8 = 111110000 := by
  rw [show (8 : ℕ) = 2 * 4 by norm_num, aE 4 (by norm_num)]
  norm_num [G]

theorem rec9 (n : ℕ) (hn : 8 < n) :
    a n = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6) := by
  rcases Nat.even_or_odd' n with ⟨i, hi | hi⟩
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * (s + 3) := ⟨i - 3, by omega⟩
    have h1 := GC (s + 1)
    have h2 := GC (s + 2)
    have h3 := GC (s + 3)
    have h4 := GC (s + 4)
    rw [show 2 * (s + 3) - 2 = 2 * (s + 2) by omega, show 2 * (s + 3) - 4 = 2 * (s + 1) by omega,
      show 2 * (s + 3) - 6 = 2 * s by omega, aE (s + 3) (by omega), aE (s + 2) (by omega),
      aE (s + 1) (by omega), aE s (by omega)]
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
    linear_combination 10 ^ (s + 3) * h4 - 111 * 10 ^ (s + 2) * h3 + 1110 * 10 ^ (s + 1) * h2 - 1000 * 10 ^ s * h1
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * (s + 3) + 1 := ⟨i - 3, by omega⟩
    have h1 := GC (s + 1)
    have h2 := GC (s + 2)
    have h3 := GC (s + 3)
    have h4 := GC (s + 4)
    rw [show 2 * (s + 3) + 1 - 2 = 2 * (s + 2) + 1 by omega,
      show 2 * (s + 3) + 1 - 4 = 2 * (s + 1) + 1 by omega,
      show 2 * (s + 3) + 1 - 6 = 2 * s + 1 by omega, aO (s + 3) (by omega), aO (s + 2) (by omega),
      aO (s + 1) (by omega), aO s (by omega)]
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
    linear_combination h4 - 111 * h3 + 1110 * h2 - 1000 * h1

def CF (n : ℕ) : Prop :=
    a (n) - 111 * (if 2 ≤ n then a (n - 2) else 0)
        + 1110 * (if 4 ≤ n then a (n - 4) else 0)
        - 1000 * (if 6 ≤ n then a (n - 6) else 0)
      = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - 101 * (if n = 2 then 1 else 0) - 100 * (if n = 3 then 1 else 0) + 11100 * (if n = 4 then 1 else 0) - 111000 * (if n = 6 then 1 else 0) + 100000 * (if n = 8 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
      (1 + X - 101 * X ^ 2 - 100 * X ^ 3 + 11100 * X ^ 4 - 111000 * X ^ 6 + 100000 * X ^ 8 : PowerSeries ℤ) := by
  have e1 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2))
      = PowerSeries.mk a - (111 : ℕ) • (PowerSeries.mk a * X ^ 2)
        + (1110 : ℕ) • (PowerSeries.mk a * X ^ 4) - (1000 : ℕ) • (PowerSeries.mk a * X ^ 6) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + X - 101 * X ^ 2 - 100 * X ^ 3 + 11100 * X ^ 4 - 111000 * X ^ 6 + 100000 * X ^ 8 : ℤ⟦X⟧)
      = 1 + X - (101 : ℕ) • X ^ 2 - (100 : ℕ) • X ^ 3 + (11100 : ℕ) • X ^ 4 - (111000 : ℕ) • X ^ 6 + (100000 : ℕ) • X ^ 8 := by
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
  norm_num [a0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [a1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [a0, a2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [a1, a3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [a0, a2, a4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [a1, a3, a5]

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [a0, a2, a4, a6]

theorem cf7 : CF 7 := by
  unfold CF
  norm_num [a1, a3, a5, a7]

theorem cf8 : CF 8 := by
  unfold CF
  norm_num [a2, a4, a6, a8]

theorem cf_ge (n : ℕ) (hn : 9 ≤ n) : CF n := by
  unfold CF
  have h := rec9 n (by omega)
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 6 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 8 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n)
    with h | h | h | h | h | h | h | h | h | h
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
  · exact cf_ge n h

theorem main' : 
    (∀ n : ℕ, 8 < n → a n = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
      (1 + X - 101 * X ^ 2 - 100 * X ^ 3 + 11100 * X ^ 4 - 111000 * X ^ 6
        + 100000 * X ^ 8 : PowerSeries ℤ))
    := by
  exact ⟨fun n hn => rec9 n hn, gf_lemma cf_all⟩

end OMA.OEISA279878C2

theorem OMA.solution : type_of% @OMA.S_oeis_a279878_c2.main := by
  exact OMA.OEISA279878C2.main'

import OMAStatements.S_oeis_a290527_c2
import Mathlib

namespace OMA.OEISA290527C2

open OMA.S_oeis_a290527_c2

open OMA.S_oeis_a290527_c2

open PowerSeries

def tt (c l r d u : Bool) : Bool :=
  Nat.testBit 833 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem tt_ax1 : ∀ c a b : Bool, tt c b a b b = tt c a b b b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_ax2 : ∀ c a b : Bool, tt c b b a b = tt c a b b b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_ax3 : ∀ c a b : Bool, tt c b b b a = tt c a b b b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_off1 : ∀ c a b : Bool, tt c a b b a = tt c a b a b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_off2 : ∀ c a b : Bool, tt c b a a b = tt c a b a b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_off3 : ∀ c a b : Bool, tt c b a b a = tt c a b a b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tt (s x y) (s (x - 1) y) (s (x + 1) y) (s x (y - 1)) (s x (y + 1))

theorem radial_b (f g : ℕ → Bool) (h0 : tt (f 0) (f 1) (f 1) (f 1) (f 1) = g 0)
    (hax : ∀ d : ℕ, tt (f (d + 1)) (f d) (f (d + 2)) (f (d + 2)) (f (d + 2)) = g (d + 1))
    (hoff : ∀ d : ℕ,
      tt (f (d + 2)) (f (d + 1)) (f (d + 3)) (f (d + 1)) (f (d + 3)) = g (d + 2)) :
    stp (fun x y => f (x.natAbs + y.natAbs)) = fun x y => g (x.natAbs + y.natAbs) := by
  funext x y
  show tt (f (x.natAbs + y.natAbs)) (f ((x - 1).natAbs + y.natAbs))
    (f ((x + 1).natAbs + y.natAbs)) (f (x.natAbs + (y - 1).natAbs))
    (f (x.natAbs + (y + 1).natAbs)) = g (x.natAbs + y.natAbs)
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 3 by omega,
      show (x + 1).natAbs + y.natAbs = d + 1 by omega,
      show x.natAbs + (y - 1).natAbs = d + 3 by omega,
      show x.natAbs + (y + 1).natAbs = d + 1 by omega,
      tt_off3]
    exact hoff d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 2 by omega,
      show (x + 1).natAbs + y.natAbs = d by omega,
      show x.natAbs + (y - 1).natAbs = d + 2 by omega,
      show x.natAbs + (y + 1).natAbs = d + 2 by omega,
      tt_ax1]
    exact hax d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 3 by omega,
      show (x + 1).natAbs + y.natAbs = d + 1 by omega,
      show x.natAbs + (y - 1).natAbs = d + 1 by omega,
      show x.natAbs + (y + 1).natAbs = d + 3 by omega,
      tt_off2]
    exact hoff d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 2 by omega,
      show (x + 1).natAbs + y.natAbs = d + 2 by omega,
      show x.natAbs + (y - 1).natAbs = d + 2 by omega,
      show x.natAbs + (y + 1).natAbs = d by omega,
      tt_ax3]
    exact hax d
  · rw [show x.natAbs + y.natAbs = 0 by omega, show (x - 1).natAbs + y.natAbs = 1 by omega,
      show (x + 1).natAbs + y.natAbs = 1 by omega, show x.natAbs + (y - 1).natAbs = 1 by omega,
      show x.natAbs + (y + 1).natAbs = 1 by omega]
    exact h0
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 2 by omega,
      show (x + 1).natAbs + y.natAbs = d + 2 by omega,
      show x.natAbs + (y - 1).natAbs = d by omega,
      show x.natAbs + (y + 1).natAbs = d + 2 by omega,
      tt_ax2]
    exact hax d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 1 by omega,
      show (x + 1).natAbs + y.natAbs = d + 3 by omega,
      show x.natAbs + (y - 1).natAbs = d + 3 by omega,
      show x.natAbs + (y + 1).natAbs = d + 1 by omega,
      tt_off1]
    exact hoff d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d by omega,
      show (x + 1).natAbs + y.natAbs = d + 2 by omega,
      show x.natAbs + (y - 1).natAbs = d + 2 by omega,
      show x.natAbs + (y + 1).natAbs = d + 2 by omega]
    exact hax d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 1 by omega,
      show (x + 1).natAbs + y.natAbs = d + 3 by omega,
      show x.natAbs + (y - 1).natAbs = d + 1 by omega,
      show x.natAbs + (y + 1).natAbs = d + 3 by omega]
    exact hoff d

theorem radial_t (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h0 : tt (decide (p 0)) (decide (p 1)) (decide (p 1)) (decide (p 1)) (decide (p 1)) =
      decide (q 0))
    (hax : ∀ d : ℕ, tt (decide (p (d + 1))) (decide (p d)) (decide (p (d + 2)))
      (decide (p (d + 2))) (decide (p (d + 2))) = decide (q (d + 1)))
    (hoff : ∀ d : ℕ, tt (decide (p (d + 2))) (decide (p (d + 1))) (decide (p (d + 3)))
      (decide (p (d + 1))) (decide (p (d + 3))) = decide (q (d + 2))) :
    stp (fun x y => decide (p (x.natAbs + y.natAbs))) =
      fun x y => decide (q (x.natAbs + y.natAbs)) :=
  radial_b (fun d => decide (p d)) (fun d => decide (q d)) h0 hax hoff

theorem state_succ (n : ℕ) : state (n + 1) = stp (state n) := by
  funext x y
  rfl

theorem s0 : state 0 = fun x y => decide (x.natAbs + y.natAbs = 0) := by
  funext x y
  show decide (x = 0 ∧ y = 0) = decide (x.natAbs + y.natAbs = 0)
  exact decide_eq_decide.mpr (by omega)

theorem T01 :
    stp (fun x y => decide (x.natAbs + y.natAbs = 0)) =
      fun x y => decide (2 ≤ x.natAbs + y.natAbs) :=
  radial_t (fun d => d = 0) (fun d => 2 ≤ d)
    (by
      by_cases h0 : 0 = 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 = 0 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d = 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 1 = 0 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 2 = 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d + 1 = 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 2 = 0 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 3 = 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem T12 :
    stp (fun x y => decide (2 ≤ x.natAbs + y.natAbs)) =
      fun x y => decide (¬ (x.natAbs + y.natAbs = 2)) :=
  radial_t (fun d => 2 ≤ d) (fun d => ¬ (d = 2))
    (by
      by_cases h0 : 2 ≤ 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 2 ≤ 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : ¬ (0 = 2) <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : 2 ≤ d <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : ¬ (d + 1 = 2) <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ d + 3 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : ¬ (d + 2 = 2) <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem T23 :
    stp (fun x y => decide (¬ (x.natAbs + y.natAbs = 2))) =
      fun x y => decide (3 < x.natAbs + y.natAbs ∨ (x.natAbs + y.natAbs + 3) % 2 = 1) :=
  radial_t (fun d => ¬ (d = 2)) (fun d => 3 < d ∨ (d + 3) % 2 = 1)
    (by
      by_cases h0 : ¬ (0 = 2) <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : ¬ (1 = 2) <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 3 < 0 ∨ (0 + 3) % 2 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : ¬ (d = 2) <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : ¬ (d + 1 = 2) <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : ¬ (d + 2 = 2) <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 3 < d + 1 ∨ (d + 1 + 3) % 2 = 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : ¬ (d + 1 = 2) <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : ¬ (d + 2 = 2) <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : ¬ (d + 3 = 2) <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 3 < d + 2 ∨ (d + 2 + 3) % 2 = 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem Tgen (n : ℕ) :
    stp (fun x y => decide (n < x.natAbs + y.natAbs ∨ (x.natAbs + y.natAbs + n) % 2 = 1)) =
      fun x y => decide (n + 1 < x.natAbs + y.natAbs ∨ (x.natAbs + y.natAbs + (n + 1)) % 2 = 1) :=
  radial_t (fun d => n < d ∨ (d + n) % 2 = 1) (fun d => n + 1 < d ∨ (d + (n + 1)) % 2 = 1)
    (by
      by_cases h0 : n < 0 ∨ (0 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : n < 1 ∨ (1 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : n + 1 < 0 ∨ (0 + (n + 1)) % 2 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : n < d ∨ (d + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : n < d + 1 ∨ (d + 1 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : n < d + 2 ∨ (d + 2 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : n + 1 < d + 1 ∨ (d + 1 + (n + 1)) % 2 = 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : n < d + 1 ∨ (d + 1 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : n < d + 2 ∨ (d + 2 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : n < d + 3 ∨ (d + 3 + n) % 2 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : n + 1 < d + 2 ∨ (d + 2 + (n + 1)) % 2 = 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem s1 : state 1 = fun x y => decide (2 ≤ x.natAbs + y.natAbs) := by
  have h : state 1 = stp (state 0) := state_succ 0
  rw [h, s0, T01]

theorem s2 : state 2 = fun x y => decide (¬ (x.natAbs + y.natAbs = 2)) := by
  have h : state 2 = stp (state 1) := state_succ 1
  rw [h, s1, T12]

theorem s3 : state 3 = fun x y => decide (3 < x.natAbs + y.natAbs ∨ (x.natAbs + y.natAbs + 3) % 2 = 1) := by
  have h : state 3 = stp (state 2) := state_succ 2
  rw [h, s2, T23]

theorem st_gen : ∀ n : ℕ, 3 ≤ n → state n = fun x y => decide (n < x.natAbs + y.natAbs ∨ (x.natAbs + y.natAbs + n) % 2 = 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact s3
  | succ n _ ih =>
    rw [state_succ, ih]
    exact Tgen n

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℕ) :
    (decide p).toNat * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of_state (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (R : ℕ → Prop) [DecidablePred R]
    (h : state n = fun x y => decide (p (x.natAbs + y.natAbs)))
    (hR : ∀ i : ℕ, i ≤ n → (p (2 * (n - i)) ↔ R i)) :
    a n = ∑ i ∈ Finset.range (n + 1), (if R i then 2 ^ (n - i) else 0) := by
  unfold a
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  show (decide (p (((i : ℤ) - n).natAbs + ((i : ℤ) - n).natAbs))).toNat * 2 ^ (n - i) = _
  rw [show ((i : ℤ) - n).natAbs + ((i : ℤ) - n).natAbs = 2 * (n - i) by omega, toNat_decide_mul]
  exact if_congr (hR i hi') rfl rfl

def TT (n j : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (if j ≤ i then 2 ^ (n - i) else 0)

theorem TT_eq : ∀ n j : ℕ, j ≤ n + 1 → TT n j + 1 = 2 ^ (n + 1 - j) := by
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
      have e : 2 ^ (n + 1 + 1 - (n + 2)) = 1 := by
        rw [show n + 1 + 1 - (n + 2) = 0 by omega, pow_zero]
      omega
    · have hstep : TT (n + 1) j = 2 * TT n j + 1 := by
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
      have e : 2 ^ (n + 1 + 1 - j) = 2 ^ (n + 1 - j) * 2 := by
        rw [show n + 1 + 1 - j = (n + 1 - j) + 1 by omega, pow_succ]
      omega

theorem sum_lt (n j : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (if i < j then 2 ^ (n - i) else 0)) + TT n j = TT n 0 := by
  unfold TT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem a_odd (m : ℕ) : a (2 * m + 3) + 1 = 2 ^ (2 * m + 4) := by
  have h := a_of_state (2 * m + 3) (fun d => 2 * m + 3 < d ∨ (d + (2 * m + 3)) % 2 = 1)
    (fun i => 0 ≤ i) (st_gen (2 * m + 3) (by omega)) (by intro i hi; omega)
  have h2 := TT_eq (2 * m + 3) 0 (by omega)
  have h3 : a (2 * m + 3) = TT (2 * m + 3) 0 := h
  rw [h3]
  rw [show 2 * m + 3 + 1 - 0 = 2 * m + 4 by omega] at h2
  exact h2

theorem a_even (m : ℕ) : a (2 * m + 4) + 2 ^ (m + 3) = 2 ^ (2 * m + 5) := by
  have h := a_of_state (2 * m + 4) (fun d => 2 * m + 4 < d ∨ (d + (2 * m + 4)) % 2 = 1)
    (fun i => i < m + 2) (st_gen (2 * m + 4) (by omega)) (by intro i hi; omega)
  have h1 := sum_lt (2 * m + 4) (m + 2)
  have h2 := TT_eq (2 * m + 4) (m + 2) (by omega)
  have h3 := TT_eq (2 * m + 4) 0 (by omega)
  rw [show 2 * m + 4 + 1 - (m + 2) = m + 3 by omega] at h2
  rw [show 2 * m + 4 + 1 - 0 = 2 * m + 5 by omega] at h3
  rw [← h] at h1
  omega

theorem a0 : a 0 = 1 := by
  rw [a_of_state 0 (fun d => d = 0) (fun i => i = 0) s0 (by intro i hi; omega)]
  simp

theorem a1 : a 1 = 2 := by
  rw [a_of_state 1 (fun d => 2 ≤ d) (fun i => i = 0) s1 (by intro i hi; omega)]
  norm_num [Finset.sum_range_succ]

theorem a2 : a 2 = 5 := by
  rw [a_of_state 2 (fun d => ¬ (d = 2)) (fun i => ¬ (i = 1)) s2 (by intro i hi; omega)]
  norm_num [Finset.sum_range_succ]

theorem a3 : a 3 = 15 := by
  have h := a_odd 0
  norm_num at h
  omega

theorem a4 : a 4 = 24 := by
  have h := a_even 0
  norm_num at h
  omega

theorem a5 : a 5 = 63 := by
  have h := a_odd 1
  norm_num at h
  omega

theorem a6 : a 6 = 112 := by
  have h := a_even 1
  norm_num at h
  omega

theorem a7 : a 7 = 255 := by
  have h := a_odd 2
  norm_num at h
  omega

theorem hO (m : ℕ) : (a (2 * m + 3) : ℤ) = 2 ^ (2 * m + 4) - 1 := by
  have h := a_odd m
  have h' : (a (2 * m + 3) : ℤ) + 1 = 2 ^ (2 * m + 4) := by exact_mod_cast h
  linarith

theorem hE (m : ℕ) : (a (2 * m + 4) : ℤ) = 2 ^ (2 * m + 5) - 2 ^ (m + 3) := by
  have h := a_even m
  have h' : (a (2 * m + 4) : ℤ) + 2 ^ (m + 3) = 2 ^ (2 * m + 5) := by exact_mod_cast h
  linarith

theorem rec8 (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 6 * a (n - 3) - 2 * a (n - 4) +
      4 * a (n - 5) := by
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 8 := ⟨j - 4, by omega⟩
    rw [show 2 * k + 8 - 1 = 2 * (k + 2) + 3 by omega,
      show 2 * k + 8 - 2 = 2 * (k + 1) + 4 by omega,
      show 2 * k + 8 - 3 = 2 * (k + 1) + 3 by omega, show 2 * k + 8 - 4 = 2 * k + 4 by omega,
      show 2 * k + 8 - 5 = 2 * k + 3 by omega, show 2 * k + 8 = 2 * (k + 2) + 4 by omega,
      hE (k + 2), hO (k + 2), hE (k + 1), hO (k + 1), hE k, hO k]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 9 := ⟨j - 4, by omega⟩
    rw [show 2 * k + 9 - 1 = 2 * (k + 2) + 4 by omega,
      show 2 * k + 9 - 2 = 2 * (k + 2) + 3 by omega,
      show 2 * k + 9 - 3 = 2 * (k + 1) + 4 by omega,
      show 2 * k + 9 - 4 = 2 * (k + 1) + 3 by omega, show 2 * k + 9 - 5 = 2 * k + 4 by omega,
      show 2 * k + 9 = 2 * (k + 3) + 3 by omega,
      hO (k + 3), hE (k + 2), hO (k + 2), hE (k + 1), hO (k + 1), hE k]
    ring

theorem gf_lemma
    (h : ∀ n : ℕ, (a n : ℤ) - 2 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0)
        - 3 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0) + 6 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0)
        + 2 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0) - 4 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0)
      = (if n = 0 then 1 else 0) - 2 * (if n = 2 then 1 else 0) + 5 * (if n = 3 then 1 else 0)
        - 7 * (if n = 4 then 1 else 0) + 6 * (if n = 6 then 1 else 0)
        - 4 * (if n = 7 then 1 else 0)) :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
      1 - 2 * X ^ 2 + 5 * X ^ 3 - 7 * X ^ 4 + 6 * X ^ 6 - 4 * X ^ 7 := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2))
      = PowerSeries.mk (fun n => (a n : ℤ))
        - (2 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1)
        - (3 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        + (6 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3)
        + (2 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4)
        - (4 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 5) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 - 2 * X ^ 2 + 5 * X ^ 3 - 7 * X ^ 4 + 6 * X ^ 6 - 4 * X ^ 7 : ℤ⟦X⟧)
      = 1 - (2 : ℕ) • X ^ 2 + (5 : ℕ) • X ^ 3 - (7 : ℕ) • X ^ 4 + (6 : ℕ) • X ^ 6
        - (4 : ℕ) • X ^ 7 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow, nsmul_eq_mul, Nat.cast_ofNat]
  linarith [h n]

def CF (n : ℕ) : Prop :=
    (a n : ℤ) - 2 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0)
        - 3 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0) + 6 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0)
        + 2 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0) - 4 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0)
      = (if n = 0 then 1 else 0) - 2 * (if n = 2 then 1 else 0) + 5 * (if n = 3 then 1 else 0)
        - 7 * (if n = 4 then 1 else 0) + 6 * (if n = 6 then 1 else 0)
        - 4 * (if n = 7 then 1 else 0)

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
  norm_num [a0, a1, a2, a3, a4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [a0, a1, a2, a3, a4, a5]

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [a1, a2, a3, a4, a5, a6]

theorem cf7 : CF 7 := by
  unfold CF
  norm_num [a2, a3, a4, a5, a6, a7]

theorem cf_ge (n : ℕ) (hn : 8 ≤ n) : CF n := by
  unfold CF
  have h8 := rec8 n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
    if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_neg (show ¬ n = 0 by omega),
    if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega),
    if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 6 by omega),
    if_neg (show ¬ n = 7 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n)
    with h | h | h | h | h | h | h | h | h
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
  · exact cf_ge n h

theorem main' : 
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
      1 - 2 * X ^ 2 + 5 * X ^ 3 - 7 * X ^ 4 + 6 * X ^ 6 - 4 * X ^ 7 ∧
    (∀ n : ℕ, 2 < n → n % 2 = 0 → a n = 2 ^ (n / 2 + 1) * (2 ^ (n / 2) - 1)) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 → a n = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 6 * a (n - 3) - 2 * a (n - 4) +
        4 * a (n - 5))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact gf_lemma cf_all
  · intro n hn he
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 4 := ⟨(n - 4) / 2, by omega⟩
    have h := a_even m
    rw [show (2 * m + 4) / 2 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega]
    have h1 : 2 ^ (m + 3) * (2 ^ (m + 2) - 1) + 2 ^ (m + 3) = 2 ^ (2 * m + 5) := by
      have hp : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
      have e : 2 ^ (m + 3) * (2 ^ (m + 2) - 1) + 2 ^ (m + 3)
          = 2 ^ (m + 3) * (2 ^ (m + 2) - 1 + 1) := by ring
      rw [e, Nat.sub_add_cancel hp, ← pow_add]
      congr 1
      omega
    exact Nat.add_right_cancel (h.trans h1.symm)
  · intro n hn ho
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨(n - 3) / 2, by omega⟩
    have h := a_odd m
    rw [show 2 * m + 3 + 1 = 2 * m + 4 by omega]
    omega
  · intro n hn
    exact rec8 n hn

end OMA.OEISA290527C2

theorem OMA.solution : type_of% @OMA.S_oeis_a290527_c2.main := by
  exact OMA.OEISA290527C2.main'

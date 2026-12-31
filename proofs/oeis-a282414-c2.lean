import OMAStatements.S_oeis_a282414_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_oeis_a282414_c2

namespace OMA.P_oeis_a282414_c2

open PowerSeries

private def rule467 (c : Bool) (k : ℕ) : Bool :=
  Nat.testBit 467 (c.toNat + 2 * k)

private lemma state_succ (t : ℕ) (x y : ℤ) :
    state (t + 1) x y =
      rule467 (state t x y)
        ((state t (x - 1) y).toNat + (state t (x + 1) y).toNat +
         (state t x (y - 1)).toNat + (state t x (y + 1)).toNat) := by
  simp only [state, step, rule467]

private lemma state_neg_y (t : ℕ) (x y : ℤ) : state t x (-y) = state t x y := by
  induction t generalizing x y with
  | zero => simp [state, neg_eq_zero]
  | succ t ih =>
    rw [state_succ, state_succ,
        show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring,
        ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1
    omega

private lemma state_outside (t : ℕ) :
    ∀ x y : ℤ, (t : ℤ) < |x| + |y| → state t x y = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro x y h
    have hd : decide (0 % 2 = 1) = false := by decide
    rw [hd]
    simp only [state, decide_eq_false_iff_not]
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ t ih =>
    intro x y h
    rw [state_succ]
    have h0 : (t : ℤ) < |x| + |y| := by push_cast at h; omega
    have h1 : (t : ℤ) < |x - 1| + |y| := by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega
    have h2 : (t : ℤ) < |x + 1| + |y| := by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega
    have h3 : (t : ℤ) < |x| + |y - 1| := by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega
    have h4 : (t : ℤ) < |x| + |y + 1| := by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega
    rw [ih x y h0, ih (x - 1) y h1, ih (x + 1) y h2, ih x (y - 1) h3, ih x (y + 1) h4]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have hd0 : decide (t % 2 = 1) = false := decide_eq_false (by omega)
      have hd1 : decide ((t + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [hd0, hd1]
      decide
    · have hd0 : decide (t % 2 = 1) = true := decide_eq_true ht
      have hd1 : decide ((t + 1) % 2 = 1) = false := decide_eq_false (by omega)
      rw [hd0, hd1]
      decide

private lemma xaxis_step_even (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0)
    (ih : ∀ x : ℤ, state n x 0 = decide (|x| ≤ (n : ℤ))) :
    ∀ x : ℤ, state (n + 1) x 0 = decide ((n : ℤ) + 1 < |x|) := by
  intro x
  by_cases hgt : (n : ℤ) + 1 < |x|
  · have hout := state_outside (n + 1) x 0 (by
      rw [abs_zero, add_zero, Nat.cast_add, Nat.cast_one]; exact hgt)
    have hodd : (n + 1) % 2 = 1 := by omega
    rw [hout, decide_eq_true hodd, decide_eq_true hgt]
  · rw [decide_eq_false hgt]
    by_cases heq1 : |x| = (n : ℤ) + 1
    · rw [state_succ, ih x, ih (x - 1), ih (x + 1)]
      simp only [zero_sub, zero_add]
      have hN : state n x 1 = false := by
        rw [state_outside n x 1 (by rw [show |(1 : ℤ)| = 1 by decide]; omega),
            decide_eq_false (by omega)]
      have hS : state n x (-1) = false := by
        rw [state_outside n x (-1) (by rw [show |(-1 : ℤ)| = 1 by decide]; omega),
            decide_eq_false (by omega)]
      rw [hN, hS, decide_eq_false (by omega : ¬ |x| ≤ (n : ℤ))]
      rcases le_or_gt 0 x with hx | hx
      · have hxm : |x - 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        have hxp : ¬ |x + 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        rw [decide_eq_true hxm, decide_eq_false hxp]
        decide
      · have hxm : ¬ |x - 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        have hxp : |x + 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        rw [decide_eq_false hxm, decide_eq_true hxp]
        decide
    · by_cases heq0 : |x| = (n : ℤ)
      · rw [state_succ, ih x, ih (x - 1), ih (x + 1)]
        simp only [zero_sub, zero_add]
        have hN : state n x 1 = false := by
          rw [state_outside n x 1 (by rw [show |(1 : ℤ)| = 1 by decide]; omega),
              decide_eq_false (by omega)]
        have hS : state n x (-1) = false := by
          rw [state_outside n x (-1) (by rw [show |(-1 : ℤ)| = 1 by decide]; omega),
              decide_eq_false (by omega)]
        rw [hN, hS, decide_eq_true (by omega : |x| ≤ (n : ℤ))]
        rcases le_or_gt 0 x with hx | hx
        · have hxm : |x - 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          have hxp : ¬ |x + 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          rw [decide_eq_true hxm, decide_eq_false hxp]
          decide
        · have hxm : ¬ |x - 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          have hxp : |x + 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          rw [decide_eq_false hxm, decide_eq_true hxp]
          decide
      · have hlt : |x| < (n : ℤ) := by omega
        rw [state_succ, ih x, ih (x - 1), ih (x + 1)]
        simp only [zero_sub, zero_add]
        rw [state_neg_y n x 1]
        have hc : |x| ≤ (n : ℤ) := by omega
        have hxm : |x - 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at hlt ⊢; omega
        have hxp : |x + 1| ≤ (n : ℤ) := by simp only [abs_eq_max_neg] at hlt ⊢; omega
        rw [decide_eq_true hc, decide_eq_true hxm, decide_eq_true hxp]
        cases state n x 1 <;> decide

private lemma xaxis_step_odd (n : ℕ) (hn : 1 ≤ n) (ho : n % 2 = 1)
    (ih : ∀ x : ℤ, state n x 0 = decide ((n : ℤ) < |x|)) :
    ∀ x : ℤ, state (n + 1) x 0 = decide (|x| ≤ (n : ℤ) + 1) := by
  intro x
  by_cases hgt : (n : ℤ) + 1 < |x|
  · have hout := state_outside (n + 1) x 0 (by
      rw [abs_zero, add_zero, Nat.cast_add, Nat.cast_one]; exact hgt)
    have hev : (n + 1) % 2 ≠ 1 := by omega
    rw [hout, decide_eq_false hev, decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega : |x| ≤ (n : ℤ) + 1)]
    by_cases heq1 : |x| = (n : ℤ) + 1
    · rw [state_succ, ih x, ih (x - 1), ih (x + 1)]
      simp only [zero_sub, zero_add]
      have hN : state n x 1 = true := by
        rw [state_outside n x 1 (by rw [show |(1 : ℤ)| = 1 by decide]; omega),
            decide_eq_true ho]
      have hS : state n x (-1) = true := by
        rw [state_outside n x (-1) (by rw [show |(-1 : ℤ)| = 1 by decide]; omega),
            decide_eq_true ho]
      rw [hN, hS, decide_eq_true (by omega : (n : ℤ) < |x|)]
      rcases le_or_gt 0 x with hx | hx
      · have hxm : ¬ (n : ℤ) < |x - 1| := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        have hxp : (n : ℤ) < |x + 1| := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        rw [decide_eq_false hxm, decide_eq_true hxp]
        decide
      · have hxm : (n : ℤ) < |x - 1| := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        have hxp : ¬ (n : ℤ) < |x + 1| := by simp only [abs_eq_max_neg] at heq1 ⊢; omega
        rw [decide_eq_true hxm, decide_eq_false hxp]
        decide
    · by_cases heq0 : |x| = (n : ℤ)
      · rw [state_succ, ih x, ih (x - 1), ih (x + 1)]
        simp only [zero_sub, zero_add]
        have hN : state n x 1 = true := by
          rw [state_outside n x 1 (by rw [show |(1 : ℤ)| = 1 by decide]; omega),
              decide_eq_true ho]
        have hS : state n x (-1) = true := by
          rw [state_outside n x (-1) (by rw [show |(-1 : ℤ)| = 1 by decide]; omega),
              decide_eq_true ho]
        rw [hN, hS, decide_eq_false (by omega : ¬ (n : ℤ) < |x|)]
        rcases le_or_gt 0 x with hx | hx
        · have hxm : ¬ (n : ℤ) < |x - 1| := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          have hxp : (n : ℤ) < |x + 1| := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          rw [decide_eq_false hxm, decide_eq_true hxp]
          decide
        · have hxm : (n : ℤ) < |x - 1| := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          have hxp : ¬ (n : ℤ) < |x + 1| := by simp only [abs_eq_max_neg] at heq0 ⊢; omega
          rw [decide_eq_true hxm, decide_eq_false hxp]
          decide
      · have hlt : |x| < (n : ℤ) := by omega
        rw [state_succ, ih x, ih (x - 1), ih (x + 1)]
        simp only [zero_sub, zero_add]
        rw [state_neg_y n x 1]
        have hc : ¬ (n : ℤ) < |x| := by omega
        have hxm : ¬ (n : ℤ) < |x - 1| := by simp only [abs_eq_max_neg] at hlt ⊢; omega
        have hxp : ¬ (n : ℤ) < |x + 1| := by simp only [abs_eq_max_neg] at hlt ⊢; omega
        rw [decide_eq_false hc, decide_eq_false hxm, decide_eq_false hxp]
        cases state n x 1 <;> decide

private lemma xaxis_two (x : ℤ) : state 2 x 0 = decide (|x| ≤ (2 : ℤ)) := by
  by_cases hgt : (2 : ℤ) < |x|
  · have hout := state_outside 2 x 0 (by rw [abs_zero, add_zero]; exact hgt)
    rw [hout]
    have h1 : ¬ ((2 : ℕ) % 2 = 1) := by decide
    have h2 : ¬ (|x| ≤ (2 : ℤ)) := by omega
    rw [decide_eq_false h1, decide_eq_false h2]
  · have hle : |x| ≤ (2 : ℤ) := by omega
    rw [decide_eq_true hle]
    have h1 : -2 ≤ x := by simp only [abs_eq_max_neg] at hgt; omega
    have h2 : x ≤ 2 := by simp only [abs_eq_max_neg] at hgt; omega
    interval_cases x <;> simp only [state, step] <;> decide

private lemma xaxis_char (m : ℕ) (hm : 1 ≤ m) :
    (∀ x : ℤ, state (2 * m) x 0 = decide (|x| ≤ ((2 * m : ℕ) : ℤ))) ∧
    (∀ x : ℤ, state (2 * m + 1) x 0 = decide (((2 * m + 1 : ℕ) : ℤ) < |x|)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨xaxis_two, ?_⟩
    intro x
    have h := xaxis_step_even 2 (by omega) (by omega) xaxis_two x
    rw [h]
    apply decide_eq_decide.mpr
    omega
  | succ m hm ih =>
    have hev : ∀ x : ℤ, state (2 * (m + 1)) x 0 = decide (|x| ≤ ((2 * (m + 1) : ℕ) : ℤ)) := by
      intro x
      have h := xaxis_step_odd (2 * m + 1) (by omega) (by omega) ih.2 x
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, h]
      apply decide_eq_decide.mpr
      omega
    refine ⟨hev, ?_⟩
    intro x
    have h := xaxis_step_even (2 * (m + 1)) (by omega) (by omega) hev x
    rw [h]
    apply decide_eq_decide.mpr
    omega

private lemma geom2_asc (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℕ) m]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

private lemma geom2_nat (k : ℕ) : ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) = 2 ^ (k + 1) - 1 := by
  rw [← geom2_asc (k + 1), ← Finset.sum_range_reflect (fun j => 2 ^ j) (k + 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + 1 - 1 - i = k - i by omega]

private lemma a_even_nat (n : ℕ) (h1 : 1 < n) (h2 : n % 2 = 0) :
    a n = 2 ^ (n + 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hax := (xaxis_char m hm).1
  unfold a
  have hsum : (∑ i ∈ Finset.range (2 * m + 1), (state (2 * m) (i : ℤ) 0).toNat * 2 ^ (2 * m - i)) =
      ∑ i ∈ Finset.range (2 * m + 1), 2 ^ (2 * m - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hax (i : ℤ), abs_of_nonneg (Int.natCast_nonneg i),
        decide_eq_true (by exact_mod_cast (by omega : i ≤ 2 * m))]
    simp
  rw [hsum, geom2_nat]

private lemma a_even_int (n : ℕ) (h1 : 1 < n) (h2 : n % 2 = 0) :
    (a n : ℤ) = 2 ^ (n + 1) - 1 := by
  rw [a_even_nat n h1 h2]
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
  rw [Nat.cast_sub hpos]
  push_cast
  rfl

private lemma a_odd_nat (n : ℕ) (h1 : 1 < n) (h2 : n % 2 = 1) :
    a n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hax := (xaxis_char m hm).2
  unfold a
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hax (i : ℤ), abs_of_nonneg (Int.natCast_nonneg i),
      decide_eq_false (by exact_mod_cast (by omega : ¬ 2 * m + 1 < i))]
  simp

private lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [a_even_int n (by omega) h2,
        a_even_int (n - 2) (by omega) (by omega),
        a_even_int (n - 4) (by omega) (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 + 1 = k + 1 + 4 by omega,
        show k + 4 - 2 + 1 = k + 1 + 2 by omega,
        show k + 4 - 4 + 1 = k + 1 by omega,
        pow_add (2 : ℤ) (k + 1) 4,
        pow_add (2 : ℤ) (k + 1) 2]
    ring
  · rw [a_odd_nat n (by omega) h2,
        a_odd_nat (n - 2) (by omega) (by omega),
        a_odd_nat (n - 4) (by omega) (by omega)]
    simp

private lemma hr (m : ℕ) : (a (m + 6) : ℤ) = 5 * a (m + 4) - 4 * a (m + 2) := by
  have h := recurrence (m + 6) (by omega)
  simpa using h

private lemma generating_function :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 2 * X + 2 * X ^ 2 - 10 * X ^ 3 + 8 * X ^ 5 := by
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : PowerSeries ℤ),
      PowerSeries.coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * PowerSeries.coeff k p :=
    fun c _ k p => by rw [← map_ofNat PowerSeries.C, PowerSeries.coeff_C_mul]
  have ha0 : a 0 = 1 := by
    simp [a, state]
  have ha1 : a 1 = 2 := by
    simp only [a, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, state, step]
    decide
  have ha2 : a 2 = 7 := a_even_nat 2 (by omega) (by omega)
  have ha3 : a 3 = 0 := a_odd_nat 3 (by omega) (by omega)
  have ha4 : a 4 = 31 := a_even_nat 4 (by omega) (by omega)
  have ha5 : a 5 = 0 := a_odd_nat 5 (by omega) (by omega)
  ext k
  rw [show ∀ g : PowerSeries ℤ,
      g * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      g - 5 * (g * X ^ 2) + 4 * (g * X ^ 4) by intro g; ring]
  rcases k with _|_|_|_|_|_|k <;>
    simp [e, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      ha0, ha1, ha2, ha3, ha4, ha5, hr, -PowerSeries.coeff_zero_eq_constantCoeff]

private lemma a_eq_a282413 (n : ℕ) (hn : 2 ≤ n) : a n = a282413 n := by
  unfold a a282413
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 2
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm : 1 ≤ m := by omega
    have hax := (xaxis_char m hm).1
    rw [hax (i : ℤ), hax ((i : ℤ) - ((2 * m : ℕ) : ℤ))]
    have h1 : |(i : ℤ)| ≤ ((2 * m : ℕ) : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg i)]; exact_mod_cast (by omega : i ≤ 2 * m)
    have h2 : |(i : ℤ) - ((2 * m : ℕ) : ℤ)| ≤ ((2 * m : ℕ) : ℤ) := by
      simp only [abs_eq_max_neg]; omega
    rw [decide_eq_true h1, decide_eq_true h2]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hm : 1 ≤ m := by omega
    have hax := (xaxis_char m hm).2
    rw [hax (i : ℤ), hax ((i : ℤ) - ((2 * m + 1 : ℕ) : ℤ))]
    have h1 : ¬ (((2 * m + 1 : ℕ) : ℤ) < |(i : ℤ)|) := by
      rw [abs_of_nonneg (Int.natCast_nonneg i)]; exact_mod_cast (by omega : ¬ 2 * m + 1 < i)
    have h2 : ¬ (((2 * m + 1 : ℕ) : ℤ) < |(i : ℤ) - ((2 * m + 1 : ℕ) : ℤ)|) := by
      simp only [abs_eq_max_neg]; omega
    rw [decide_eq_false h1, decide_eq_false h2]

end OMA.P_oeis_a282414_c2

open OMA.P_oeis_a282414_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282414_c2.main :=
  ⟨a_even_int, a_odd_nat, recurrence, generating_function, a_eq_a282413⟩

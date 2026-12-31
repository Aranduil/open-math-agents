import OMAStatements.S_oeis_a221212_c2

open OMA.S_oeis_a221212_c2 PowerSeries

private noncomputable def p : ℝ := Real.goldenRatio
private noncomputable def q : ℝ := 3 - p ^ 2

private theorem p_sq : p ^ 2 = p + 1 := by
  unfold p
  exact Real.goldenRatio_sq

private theorem p_bounds : (1618 : ℝ) / 1000 < p ∧ p < 1619 / 1000 := by
  have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  unfold p Real.goldenRatio
  constructor <;> nlinarith

private theorem q_bounds : 0 < q ∧ q < 1 / 2 := by
  unfold q
  rw [p_sq]
  have := p_bounds
  constructor <;> linarith [this.1, this.2]

private def e : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | k + 2 => 3 * e (k + 1) - e k

private theorem e_formula (k : ℕ) : (e k : ℝ) = (p ^ 2) ^ k + q ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [e]
  | one => simp [e, q]
  | more k ih₀ ih₁ =>
    have hp : (p ^ 2) ^ 2 = 3 * p ^ 2 - 1 := by
      calc
        (p ^ 2) ^ 2 = (p + 1) ^ 2 := by rw [p_sq]
        _ = 3 * p ^ 2 - 1 := by nlinarith [p_sq]
    have hq : q ^ 2 = 3 * q - 1 := by unfold q; nlinarith [hp]
    simp only [e, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ih₀, ih₁]
    rw [pow_add (p ^ 2) k 2, pow_add q k 2, hp, hq, pow_succ (p ^ 2) k, pow_succ q k]
    ring

private theorem fib_power (n : ℕ) :
    p ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * p + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    calc
      ((Nat.fib (n + 1) : ℝ) * p + Nat.fib n) * p =
          (Nat.fib (n + 1) : ℝ) * (p ^ 2) + Nat.fib n * p := by ring
      _ = _ := by rw [p_sq]; ring

private theorem x_even (k : ℕ) : x (2 * (k + 1)) = (p ^ 2) ^ (k + 1) := by
  cases k with
  | zero => simpa [x, p] using p_sq.symm
  | succ k =>
    have hn : 2 * (k + 1 + 1) = (2 * k) + 4 := by omega
    rw [hn, x, if_pos (by omega)]
    change (Nat.fib (2 * k + 3 + 1) : ℝ) * p + Nat.fib (2 * k + 3) = _
    rw [← fib_power, ← pow_mul]
    congr 1
private theorem x_odd (k : ℕ) :
    x (2 * (k + 2) + 1) = (p ^ 2) ^ (k + 2) + (p ^ 2) ^ (k + 1) := by
  have hn : 2 * (k + 2) + 1 = (2 * k + 1) + 4 := by omega
  rw [hn, x, if_neg (by omega)]
  rw [show 2 * k + 1 + 3 = 2 * (k + 1 + 1) by omega,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, x_even, x_even]

private theorem round_close (y : ℝ) (z : ℤ)
    (hl : (z : ℝ) - 1 / 2 ≤ y) (hu : y < (z : ℝ) + 1 / 2) :
    round y = z := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

private theorem q_small (k : ℕ) : q ^ (k + 1) < 1 / 2 := by
  have h := q_bounds
  induction k with
  | zero => simpa using h.2
  | succ k ih =>
    rw [pow_succ]
    nlinarith [pow_nonneg h.1.le (k + 1)]

private theorem q_smaller (k : ℕ) : q ^ (k + 2) < 1 / 4 := by
  rw [pow_succ]
  nlinarith [q_small k, q_bounds.1, q_bounds.2, pow_nonneg q_bounds.1.le (k + 1)]

private theorem a_even (k : ℕ) : a (2 * (k + 1)) = e (k + 1) := by
  unfold a
  rw [x_even]
  apply round_close <;> rw [e_formula]
  · linarith [q_small k]
  · linarith [pow_nonneg q_bounds.1.le (k + 1)]

private theorem a_odd (k : ℕ) : a (2 * (k + 3) + 1) = e (k + 3) + e (k + 2) := by
  unfold a
  rw [show k + 3 = (k + 1) + 2 by omega, x_odd]
  apply round_close <;> push_cast <;> rw [e_formula, e_formula]
  · linarith [q_smaller k, q_smaller (k + 1)]
  · linarith [pow_nonneg q_bounds.1.le (k + 2), pow_nonneg q_bounds.1.le (k + 3)]

private theorem recurrence (n : ℕ) (hn : 9 < n) : a n = 3 * a (n - 2) - a (n - 4) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 3) := ⟨n / 2 - 3, by omega⟩
    rw [show k + 3 = (k + 2) + 1 by omega, a_even,
      show 2 * (k + 2 + 1) - 2 = 2 * ((k + 1) + 1) by omega,
      show 2 * (k + 2 + 1) - 4 = 2 * (k + 1) by omega, a_even, a_even]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 3 + 2) + 1 := ⟨n / 2 - 5, by omega⟩
    rw [show k + 3 + 2 = (k + 2) + 3 by omega, a_odd,
      show 2 * (k + 2 + 3) + 1 - 2 = 2 * ((k + 1) + 3) + 1 by omega,
      show 2 * (k + 2 + 3) + 1 - 4 = 2 * (k + 3) + 1 by omega, a_odd, a_odd]
    change 3 * e (k + 4) - e (k + 3) + (3 * e (k + 3) - e (k + 2)) = _
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a221212_c2.main := by
  change (∀ n : ℕ, 9 < n → a n = 3 * a (n - 2) - a (n - 4)) ∧ _
  refine ⟨recurrence, ?_⟩
  classical
  have h₁ : a 0 = 0 := by norm_num [a, x, round]
  have h₂ : a 1 = 1 := by norm_num [a, x, round]
  have h₃ : a 3 = 4 := by
    unfold a
    change round (p + 2) = 4
    apply round_close <;> norm_num <;> linarith [p_bounds.1, p_bounds.2]
  have h₅ : a 5 = 9 := by
    unfold a
    rw [show 5 = 2 * (0 + 2) + 1 by norm_num, x_odd]
    have hp4 : (p ^ 2) ^ 2 = 3 * p + 2 := by
      calc
        (p ^ 2) ^ 2 = (p + 1) ^ 2 := by rw [p_sq]
        _ = 3 * p + 2 := by nlinarith [p_sq]
    simp only [Nat.zero_add, pow_one]
    rw [hp4, p_sq]
    apply round_close <;> norm_num <;> linarith [p_bounds.1, p_bounds.2]
  have hc (m : ℕ) : C (m : ℤ) = (m : PowerSeries ℤ) := by simp
  have c₂ : C (2 : ℤ) = (2 : PowerSeries ℤ) := hc 2
  have c₃ : C (3 : ℤ) = (3 : PowerSeries ℤ) := hc 3
  have hnum : (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : PowerSeries ℤ) =
      -(X ^ 9) + C 2 * X ^ 7 - C 2 * X ^ 5 - C 2 * X ^ 4 + X ^ 3 + C 3 * X ^ 2 + X := by
    rw [c₂, c₃]
    ring
  rw [hnum]
  have hden : ((X ^ 2 - X - 1) * (X ^ 2 + X - 1) : PowerSeries ℤ) = X ^ 4 - C 3 * X ^ 2 + 1 := by rw [c₃]; ring
  rw [hden, mul_add, mul_sub, mul_one,
    show (mk fun n => a n) * (C 3 * X ^ 2) = C 3 * ((mk fun n => a n) * X ^ 2) by ac_rfl]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_X]
  by_cases hn : 9 < n
  · simp [show n ≠ 9 by omega, show n ≠ 7 by omega, show n ≠ 5 by omega,
      show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega,
      show 4 ≤ n by omega, show 2 ≤ n by omega, recurrence n hn]
    <;> ring
  · have ha2 := a_even 0
    have ha4 := a_even 1
    have ha6 := a_even 2
    have ha8 := a_even 3
    have ha7 := a_odd 0
    have ha9 := a_odd 1
    norm_num [e] at ha2 ha4 ha6 ha8 ha7 ha9
    interval_cases n <;> norm_num [h₁, h₂, h₃, h₅, ha2, ha4, ha6, ha7, ha8, ha9]

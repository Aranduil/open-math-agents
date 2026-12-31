import OMAStatements.S_oeis_a273312_c2

open OMA.S_oeis_a273312_c2 PowerSeries

private abbrev box (x : ℤ) : Prop := -1 ≤ x ∧ x ≤ 1

private theorem decide_as_ite (P : Prop) [Decidable P] :
    decide P = (if P then true else false) := by
  by_cases h : P <;> simp [h]

private def pattern (p : Bool) (x y : ℤ) : Bool :=
  !decide (box x ∧ box y ∧ (p = true ∨ x ≠ 0 ∨ y ≠ 0))

private theorem evolve (p : Bool) (x y : ℤ) :
    (641 : ℕ).testBit ((pattern p x y).toNat +
      2 * ((pattern p (x-1) y).toNat + (pattern p (x+1) y).toNat +
      (pattern p x (y-1)).toNat + (pattern p x (y+1)).toNat)) =
    pattern (!p) x y := by
  have casesInt (z : ℤ) :
      z < -2 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ 2 < z := by omega
  rcases casesInt x with hx|rfl|rfl|rfl|rfl|rfl|hx <;>
    rcases casesInt y with hy|rfl|rfl|rfl|rfl|rfl|hy <;> cases p <;>
    simp only [pattern, Bool.not_false, Bool.not_true, decide_as_ite,
      Bool.false_eq_true, eq_self, true_or, false_or] <;>
    (try simp (disch := omega) only [if_pos, if_neg]) <;> decide

private theorem start (x y : ℤ) : state 641 2 x y = pattern false x y := by
  have casesInt (z : ℤ) :
      z < -2 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ 2 < z := by omega
  rcases casesInt x with hx|rfl|rfl|rfl|rfl|rfl|hx <;>
    rcases casesInt y with hy|rfl|rfl|rfl|rfl|rfl|hy <;>
    simp only [state, pattern, decide_as_ite, Bool.false_eq_true, false_or] <;>
    (try simp (disch := omega) only [if_pos, if_neg]) <;> decide

private theorem shape (t : ℕ) (ht : 2 ≤ t) (x y : ℤ) :
    state 641 t x y = pattern (decide (t % 2 = 1)) x y := by
  induction t generalizing x y with
  | zero => omega
  | succ t ih =>
    by_cases h : 2 ≤ t
    · have hp : decide ((t+1) % 2 = 1) = !decide (t % 2 = 1) := by
        by_cases h' : t % 2 = 1 <;> simp [h', show ((t+1)%2 = 1) ↔ ¬t%2 = 1 by omega]
      rw [state, hp]
      simp only [ih h]
      exact evolve _ _ _
    · have : t = 1 := by omega
      subst t
      exact start x y

private def indicator (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private theorem count (t : ℕ) (ht : 2 ≤ t) :
    countOn 641 t = (2 * (t : ℤ) + 1)^2 - 9 + indicator (t % 2 = 0) := by
  let S := Finset.range (2*t+1)
  let B (i : ℕ) := indicator (box ((i : ℤ)-t))
  let C (i : ℕ) := indicator (i = t)
  have hB : ∑ i ∈ S, B i = 3 := by
    have H (i : ℕ) : B i = indicator (i = t-1) + indicator (i = t) + indicator (i = t+1) := by
      have hb : box ((i : ℤ)-t) ↔ i = t-1 ∨ i = t ∨ i = t+1 := by
        unfold box
        omega
      simp only [B, indicator, hb]
      by_cases h₁ : i = t-1 <;> by_cases h₂ : i = t <;> by_cases h₃ : i = t+1 <;>
        simp [h₁, h₂, h₃] <;> omega
    simp [H, Finset.sum_add_distrib, indicator, S, show t-1 < 2*t+1 by omega,
      show t < 2*t+1 by omega, show t+1 < 2*t+1 by omega]
  have hC : ∑ i ∈ S, C i = 1 := by
    simp [C, indicator, S, show t < 2*t+1 by omega]
  have H (i j : ℕ) :
      ((state 641 t ((i : ℤ)-t) ((j : ℤ)-t)).toNat : ℤ) =
        1 - B i * B j + indicator (t%2 = 0) * C i * C j := by
    rw [shape t ht]
    have hz (k : ℕ) : (k : ℤ) - t = 0 ↔ k = t := by omega
    have hb (k : ℕ) (hk : k = t) : box ((k : ℤ)-t) := by
      subst k
      simp [box]
    by_cases hp : t % 2 = 1
    · have he : t % 2 ≠ 0 := by omega
      by_cases hi : box ((i : ℤ)-t) <;> by_cases hj : box ((j : ℤ)-t) <;>
        simp only [B, C, indicator, hi, hj, he, if_true, if_false] <;>
        simp [pattern, hi, hj, hp] <;> simp only [if_pos hi, if_pos hj] <;> decide
    · have he : t % 2 = 0 := by omega
      by_cases hci : i = t <;> by_cases hcj : j = t <;>
        by_cases hi : box ((i : ℤ)-t) <;> by_cases hj : box ((j : ℤ)-t) <;>
        first | exact False.elim (hi (hb i hci)) | exact False.elim (hj (hb j hcj))
              | (simp only [B, C, indicator, hi, hj, he, hci, hcj, if_true, if_false]
                 simp [pattern, hi, hj, hp, hz, hci, hcj] <;>
                   simp only [if_pos hi, if_pos hj, if_pos (show box (0 : ℤ) by decide)] <;>
                   decide)
  change (∑ i ∈ S, ∑ j ∈ S, _) = _
  simp only [H, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hB, hC,
    mul_one, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  simp [hB, hC, S]
  push_cast
  ring

private theorem diff (n : ℕ) (h : 1 < n) :
    a n = 8 * (n : ℤ) + if n % 2 = 0 then 7 else 9 := by
  unfold a
  rw [count _ (by omega), count _ (by omega)]
  by_cases he : n % 2 = 0
  · simp [indicator, he, show (n+1)%2 ≠ 0 by omega]
    ring
  · simp [indicator, he, show (n+1)%2 = 0 by omega]
    ring

private theorem initial0 : a 0 = 3 := by decide
private theorem initial1 : a 1 = 13 := by decide

private theorem rec (n : ℕ) (h : 4 < n) :
    a n = a (n-1) + a (n-2) - a (n-3) := by
  rw [diff n (by omega), diff (n-1) (by omega), diff (n-2) (by omega), diff (n-3) (by omega)]
  by_cases he : n % 2 = 0
  · simp [he, show (n-1)%2 ≠ 0 by omega, show (n-2)%2 = 0 by omega,
      show (n-3)%2 ≠ 0 by omega]
    omega
  · simp [he, show (n-1)%2 = 0 by omega, show (n-2)%2 ≠ 0 by omega,
      show (n-3)%2 = 0 by omega]
    omega

private theorem gf : PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X)) =
      3 + 10 * X + 7 * X ^ 2 - 4 * X ^ 4 := by
  rw [show ((1 - X : ℤ⟦X⟧)^2 * (1 + X)) = 1 - X^1 - X^2 + X^3 by ring]
  rw [show (3 + 10 * X + 7 * X ^ 2 - 4 * X ^ 4 : ℤ⟦X⟧) =
    C 3 * X^0 + C 10 * X^1 + C 7 * X^2 - C 4 * X^4 by simp]
  rw [mul_add, mul_sub, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mk, coeff_mul_X_pow']
  have h2 := diff 2 (by decide)
  have h3 := diff 3 (by decide)
  have h4 := diff 4 (by decide)
  norm_num at h2 h3 h4
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [initial0, initial1, h2, h3, h4]
  · have hr := rec n (by omega)
    simp [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 4 by omega]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a273312_c2.main := by
  refine ⟨?_, ?_, ?_, rec, gf⟩
  · intro n hn
    rw [diff n hn]
    have hpow : (-1 : ℤ)^n = (-1)^ (n%2) := by
      conv_lhs => rw [show n = 2 * (n/2) + n%2 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow]
    by_cases hp : n % 2 = 0
    · simp [hp]
      omega
    · simp [hp, show n%2 = 1 by omega]
      omega
  · intro n hn hp
    simp [diff n hn, hp]
  · intro n hn hp
    simp [diff n hn, show n%2 ≠ 0 by omega]

import OMAStatements.S_oeis_a286770_c2

open OMA.S_oeis_a286770_c2 PowerSeries

-- The two periodic configurations are described in chalu72's review, issue 160975.
private def origin (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)

private def cross (x y : ℤ) : Bool :=
  decide ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)))

private def oddShape (x y : ℤ) : Bool := !(origin x y || cross x y)

private def evenShape (x y : ℤ) : Bool :=
  origin x y || cross x y ||
    decide ((x = 0 ∧ (y = 2 ∨ y = -2)) ∨ (y = 0 ∧ (x = 2 ∨ x = -2)))

private theorem outside (x y : ℤ)
    (h : x < -2 ∨ 2 < x ∨ y < -2 ∨ 2 < y) :
    origin x y = false ∧ cross x y = false ∧
    oddShape x y = true ∧ evenShape x y = false := by
  have h₀ : origin x y = false := by
    simp [origin]
    omega
  have h₁ : cross x y = false := by
    simp [cross]
    omega
  simp [oddShape, evenShape, h₀, h₁]
  omega

set_option maxHeartbeats 1000000 in
private theorem transitions :
    step origin = (fun x y => !origin x y) ∧
    step (fun x y => !origin x y) = cross ∧
    step cross = oddShape ∧
    step oddShape = evenShape ∧ step evenShape = oddShape := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    funext x y
    by_cases h : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3
    · obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := h
      interval_cases x <;> interval_cases y <;> decide
    · have hc := outside x y (by omega)
      have hl := outside (x - 1) y (by omega)
      have hr := outside (x + 1) y (by omega)
      have hd := outside x (y - 1) (by omega)
      have hu := outside x (y + 1) (by omega)
      simp [step, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
        hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
        hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2] <;> decide

private theorem periodic (n : ℕ) (hn : 2 < n) :
    state n = if n % 2 = 0 then evenShape else oddShape := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero =>
    change step (step (step origin)) = oddShape
    rw [transitions.1, transitions.2.1, transitions.2.2.1]
  | succ k ih =>
    change step (state (k + 3)) = if (k + 1 + 3) % 2 = 0 then evenShape else oddShape
    rw [ih (by omega)]
    by_cases h : (k + 3) % 2 = 0
    · rw [if_pos h, if_neg (by omega), transitions.2.2.2.2]
    · rw [if_neg h, if_pos (by omega), transitions.2.2.2.1]

private theorem even_value (n : ℕ) (hn : 2 < n) (h : n % 2 = 0) : a n = 1 := by
  unfold a
  rw [periodic n hn, if_pos h, Finset.sum_range_succ]
  have hz : (∑ i ∈ Finset.range n, (evenShape ((i : ℤ) - n) ((i : ℤ) - n)).toNat *
      10 ^ (n - i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : (i : ℤ) - n ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    simp [evenShape, cross, origin, hi']
  rw [hz]
  norm_num [evenShape, cross, origin]

private theorem odd_sum (n : ℕ) (hn : 2 < n) (h : n % 2 = 1) :
    a n = 10 * ∑ i ∈ Finset.range n, 10 ^ i := by
  unfold a
  rw [periodic n hn, if_neg (by omega), Finset.sum_range_succ]
  have hs : ∑ i ∈ Finset.range n, (oddShape ((i : ℤ) - n) ((i : ℤ) - n)).toNat *
      10 ^ (n - i) = ∑ i ∈ Finset.range n, 10 ^ ((n - 1 - i) + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    have hi' : (i : ℤ) - n ≠ 0 := by omega
    have hex : n - i = n - 1 - i + 1 := by omega
    simp [oddShape, cross, origin, hi', hex]
  rw [hs, Finset.sum_range_reflect (fun i => 10 ^ (i + 1))]
  rw [Finset.mul_sum]
  simp [oddShape, origin, cross, pow_succ, mul_comm]

private theorem odd_scaled (n : ℕ) (hn : 2 < n) (h : n % 2 = 1) :
    9 * a n + 10 = 10 * 10 ^ n := by
  rw [odd_sum n hn h]
  have hg := geom_sum_mul_add (9 : ℕ) n
  change (∑ i ∈ Finset.range n, 10 ^ i) * 9 + 1 = 10 ^ n at hg
  omega

private theorem odd_value (n : ℕ) (hn : 2 < n) (h : n % 2 = 1) :
    a n = 10 * (10 ^ n - 1) / 9 := by
  have := odd_scaled n hn h
  omega

private theorem recur (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  by_cases h : n % 2 = 0
  · rw [even_value n (by omega) h, even_value (n - 2) (by omega) (by omega),
      even_value (n - 4) (by omega) (by omega)]
    norm_num
  · have transfer (k : ℕ) (hk : 2 < k) (hp : k % 2 = 1) :
        9 * (a k : ℤ) + 10 = 10 * (10 : ℤ) ^ k := by
      exact_mod_cast odd_scaled k hk hp
    have h₀ := transfer n (by omega) (by omega)
    have h₂ := transfer (n - 2) (by omega) (by omega)
    have h₄ := transfer (n - 4) (by omega) (by omega)
    have p₀ : (10 : ℤ) ^ n = 10 ^ (n - 4) * 10 ^ 4 := by
      conv_lhs => rw [show n = n - 4 + 4 by omega]
      rw [pow_add]
    have p₂ : (10 : ℤ) ^ (n - 2) = 10 ^ (n - 4) * 10 ^ 2 := by
      conv_lhs => rw [show n - 2 = n - 4 + 2 by omega]
      rw [pow_add]
    rw [p₀] at h₀
    rw [p₂] at h₂
    norm_num at h₀ h₂
    linarith

private theorem values :
    a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 0 ∧ a 3 = 1110 ∧ a 4 = 1 ∧ a 5 = 111110 ∧ a 6 = 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · norm_num [odd_value 3 (by decide) (by decide)]
  · exact even_value 4 (by decide) (by decide)
  · norm_num [odd_value 5 (by decide) (by decide)]
  · exact even_value 6 (by decide) (by decide)

private theorem generating :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 101 * X ^ 4 - 100 * X ^ 6 := by
  let f := PowerSeries.mk (fun n => (a n : ℤ))
  change f * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = _
  rw [show f * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      f - (f * C 101) * X ^ 2 + (f * C 100) * X ^ 4 by simp; ring]
  rw [show (1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 101 * X ^ 4 - 100 * X ^ 6 :
      PowerSeries ℤ) = 1 + C 10 * X ^ 1 - C 101 * X ^ 2 +
        C 100 * X ^ 3 + C 101 * X ^ 4 - C 100 * X ^ 6 by simp]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_one, coeff_C_mul_X_pow, coeff_C,
    f, coeff_mk]
  by_cases hn : n ≤ 6
  · obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅, v₆⟩ := values
    interval_cases n <;> norm_num [v₀, v₁, v₂, v₃, v₄, v₅, v₆]
  · simp [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 6 ≤ n by omega, show n ≠ 0 by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 6 by omega,
      show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega,
      show n - 4 ≠ 0 by omega, show n - 6 ≠ 0 by omega]
    rw [recur n (by omega)]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a286770_c2.main :=
  ⟨generating, even_value, odd_value, recur⟩

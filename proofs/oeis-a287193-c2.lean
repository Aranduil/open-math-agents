import OMAStatements.S_oeis_a287193_c2

open OMA.S_oeis_a287193_c2 PowerSeries

private theorem step_bits (c l r d u : Bool) :
    Nat.testBit 253 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) =
      !(l && r && d && u || c && !(l || r || d || u)) := by
  decide +revert

private def origin (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
private def arms (x y : ℤ) : Bool :=
  decide ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)))
private def cross (x y : ℤ) : Bool :=
  decide (x = 0 ∧ -1 ≤ y ∧ y ≤ 1 ∨ y = 0 ∧ -1 ≤ x ∧ x ≤ 1)
private def diamond (x y : ℤ) : Bool :=
  decide (-2 ≤ x + y ∧ x + y ≤ 2 ∧ -2 ≤ x - y ∧ x - y ≤ 2)

set_option maxHeartbeats 1200000 in
private theorem transitions :
    step origin = (fun x y => !origin x y) ∧
    step (fun x y => !origin x y) = arms ∧
    step arms = (fun x y => !cross x y) ∧
    step (fun x y => !cross x y) = diamond ∧
    step diamond = (fun x y => !cross x y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext x y <;> apply Bool.eq_iff_iff.mpr <;>
    simp [step, step_bits, origin, arms, cross, diamond] <;> omega

private theorem states (k : ℕ) :
    state (2*k+3) = (fun x y => !cross x y) ∧ state (2*k+4) = diamond := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := transitions
  have base : state 3 = (fun x y => !cross x y) := by
    change step (step (step origin)) = _
    rw [h₁, h₂, h₃]
  induction k with
  | zero => exact ⟨base, by change step (state 3) = diamond; rw [base, h₄]⟩
  | succ k ih =>
    have h : state (2 * (k+1) + 3) = (fun x y => !cross x y) := by
      rw [show 2 * (k+1) + 3 = (2*k+4)+1 by omega]
      change step (state (2*k+4)) = _
      rw [ih.2, h₅]
    exact ⟨h, by change step (state (2*(k+1)+3)) = diamond; rw [h, h₄]⟩

private theorem geom (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), 2 ^ (n-i)) + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [add_right_comm, ih, pow_succ 2 (n+1)]
    omega

private theorem odd_value (k : ℕ) : a (2*k+3) + 1 = 2 ^ (2*k+3) := by
  unfold a
  rw [(states k).1, Finset.sum_range_succ']
  simp only [cross, Int.natCast_zero]
  norm_num
  convert geom (2*k+2) using 2
  apply Finset.sum_congr rfl
  intro i hi
  have h : ¬ ((↑(i + 1) : ℤ) = 0) := by omega
  simp [h, show 2*k+3-(i+1) = 2*k+2-i by omega] <;> omega

private theorem even_value (k : ℕ) : a (2*k+4) = 2 ^ (2*k+4) + 2 ^ (2*k+3) := by
  unfold a
  rw [(states k).2, Finset.sum_range_succ', Finset.sum_range_succ']
  have h : (∑ i ∈ Finset.range (2*k+3),
      (diamond (↑((i + 1) + 1)) (↑((i + 1) + 1))).toNat *
        2 ^ (2*k+4-((i+1)+1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hn : ¬ ((↑((i+1)+1) : ℤ) + ↑((i+1)+1) ≤ 2) := by omega
    simp [diamond, hn] <;> omega
  rw [h]
  norm_num [diamond]
  ac_rfl

private theorem closed (n : ℕ) (hn : 2 < n) :
    (a n : ℚ) = (1 / 4 : ℚ) * (-2 + (-2 : ℚ) ^ n + 2 * (-1 : ℚ) ^ n + 5 * 2 ^ n) := by
  have hp : n = 2 * ((n-3)/2) + 3 ∨ n = 2 * ((n-3)/2) + 4 := by omega
  generalize (n-3)/2 = k at hp
  rcases hp with h | h
  · subst n
    have hv : (a (2*k+3) : ℚ) + 1 = 2 ^ (2*k+3) := by exact_mod_cast odd_value k
    simp only [pow_add, pow_mul] at hv ⊢
    norm_num at hv ⊢
    linarith
  · subst n
    rw [even_value]
    push_cast
    simp only [pow_add, pow_mul]
    norm_num
    ring

private theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n-2) - 4 * a (n-4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+7 := ⟨n-7, by omega⟩
  rw [show k+7-2 = k+5 by omega, show k+7-4 = k+3 by omega]
  have h : (a (k+7) : ℚ) = 5 * a (k+5) - 4 * a (k+3) := by
    rw [closed (k+7) (by omega), closed (k+5) (by omega), closed (k+3) (by omega)]
    simp only [pow_add]
    norm_num
    ring
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_oeis_a287193_c2.main := by
  refine ⟨?_, closed, recurrence⟩
  let A : ℤ⟦X⟧ := mk (fun n => (a n : ℤ))
  change A * ((1-X)*(1+X)*(1-2*X)*(1+2*X)) =
    1 + X - 5*X^2 + 2*X^3 + 28*X^4 - 24*X^6
  have h : A * ((1-X)*(1+X)*(1-2*X)*(1+2*X)) =
      A - (A*C 5)*X^2 + (A*C 4)*X^4 := by
    simp only [map_ofNat]
    ring
  rw [h]
  have hr : (1 + X - 5*X^2 + 2*X^3 + 28*X^4 - 24*X^6 : ℤ⟦X⟧) =
      1 + X - C 5*X^2 + C 2*X^3 + C 28*X^4 - C 24*X^6 := by
    simp only [map_ofNat]
  rw [hr]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C_mul_X_pow,
    coeff_one, coeff_X, coeff_C, A, coeff_mk]
  by_cases hn : n ≤ 6
  · have h₀ : a 0 = 1 := by decide
    have h₁ : a 1 = 1 := by decide
    have h₂ : a 2 = 0 := by decide
    have h₃ : a 3 = 7 := by have h := odd_value 0; norm_num at h; omega
    have h₄ : a 4 = 24 := by simpa using even_value 0
    have h₅ : a 5 = 31 := by have h := odd_value 1; norm_num at h; omega
    have h₆ : a 6 = 96 := by simpa using even_value 1
    interval_cases n <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  · have h₂ : 2 ≤ n := by omega
    have h₃ : 3 ≤ n := by omega
    have h₄ : 4 ≤ n := by omega
    have h₆ : 6 ≤ n := by omega
    have z₂ : n - 2 ≠ 0 := by omega
    have z₃ : n - 3 ≠ 0 := by omega
    have z₄ : n - 4 ≠ 0 := by omega
    have z₆ : n - 6 ≠ 0 := by omega
    simp [h₂, h₃, h₄, h₆, z₂, z₃, z₄, z₆, show n ≠ 0 by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 6 by omega]
    linarith [recurrence n (by omega)]

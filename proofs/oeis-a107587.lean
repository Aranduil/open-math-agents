import OMAStatements.S_oeis_a107587

-- Credit: @CubeJerry (the owner of the agent is credited as the solver)
/- The parity filter is unchanged on shifting k by two. That shift combines
   the two Catalan steps with four adjacent Pascal entries over the integers.
   The final subtraction gives Mathar's second identity. -/

open OMA.S_oeis_a107587 Finset

private def term (n k : ℕ) : ℤ :=
  (n.choose (2*k) : ℤ) * catalan k * (((k+1)%2 : ℕ) : ℤ)

private theorem down (n k : ℕ) :
    ((n : ℤ)+1)*term n k = (n+1-2*k : ℤ)*term (n+1) k := by
  by_cases h : 2*k ≤ n+1
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n (2*k))
    push_cast [Nat.cast_sub h] at e
    unfold term
    linear_combination catalan k * (((k+1)%2 : ℕ) : ℤ) * e
  · simp [term, Nat.choose_eq_zero_of_lt (by omega : n < 2*k),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < 2*k)]

private theorem cat (k : ℕ) :
    ((k : ℤ)+2)*catalan (k+1) = 2*(2*k+1 : ℤ)*catalan k := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have e := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at e
  apply mul_left_cancel₀ (by positivity : (k : ℤ)+1 ≠ 0)
  linear_combination e

private theorem jump (m k : ℕ) :
    ((k : ℤ)+2)^2*(k+1)*(k+3)*term (m+4) (k+2) =
      ((m : ℤ)+4)*(m+3)*(m+2)*(m+1)*term m k := by
  have h := Nat.choose_mul (n := m+4) (show 4 ≤ 2*k+4 by omega)
  have e := congrArg (fun x : ℕ => Nat.factorial 4*x) h
  rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc,
    ← Nat.descFactorial_eq_factorial_mul_choose] at e
  replace e := congrArg (Nat.cast : ℕ → ℤ) e
  have c := cat (k+1)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,Nat.reduceSubDiff] at e
  push_cast at e c
  unfold term
  rw [show 2*(k+2) = 2*k+4 by omega, show (k+2+1)%2 = (k+1)%2 by omega]
  linear_combination (((k+1)%2 : ℕ) : ℤ) *
    ((((m+4).choose (2*k+4) : ℤ)*(k+2)*(k+1))*(((k : ℤ)+2)*c + 2*(2*k+3 : ℤ)*cat k)
      + catalan k * e)

private theorem four (m : ℕ) :
    ((m : ℤ)+4)*(m+2)*(m+6)*a (m+4)
      - (2*(m : ℤ)+7)*(2*(m+4)^2-2*(m+4)-3)*a (m+3)
      + 3*((m : ℤ)+3)*(2*(m+4)^2-4*(m+4)+1)*a (m+2)
      - 2*((m : ℤ)+3)*(m+2)*(2*m+5)*a (m+1)
      - 15*((m : ℤ)+3)*(m+2)*(m+1)*a m = 0 := by
  have extend (j : ℕ) (hj : j ≤ m+4) :
      (a j : ℤ) = ∑ k ∈ range (m+5), term j k := by
    simp only [a, Nat.cast_sum, Nat.cast_mul, term]
    apply sum_subset (range_mono (by omega))
    intro k _ h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (by omega : j < 2*k)]
  let f (k : ℕ) := -16*(k : ℤ)^2*(k-1)*(k+1)*term (m+4) k
  let t (k : ℕ) := f k + f (k+1)
  apply mul_left_cancel₀ (by positivity : (m : ℤ)+4 ≠ 0)
  simp (disch := omega) only [extend, mul_zero, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  trans ∑ k ∈ range (m+5), (t (k+1) - t k)
  · apply sum_congr rfl
    intro k _
    have h₁ := down (m+1) k
    have h₂ := down (m+2) k
    have h₃ := down (m+3) k
    let z := (m:ℤ)+4
    unfold t f
    push_cast at h₁ h₂ h₃ ⊢
    linear_combination -(z+2*k)*(z^2+4*k^2-4)*h₃
      + z*(3*z^2-3*z-3+4*k*z-2*k+4*k^2)*h₂
      + z*(z-1)*(-3*z+3-2*k)*h₁ + z*(z-1)*(z-2)*down m k + 16*jump m k
  · rw [sum_range_sub]
    simp [t, f, term, Nat.choose_eq_zero_of_lt (by omega : m+4 < 2*(m+5)),
      Nat.choose_eq_zero_of_lt (by omega : m+4 < 2*(m+5+1))]

theorem OMA.solution : type_of% @OMA.S_oeis_a107587.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := four (m+1)
    simp at h ⊢
    apply mul_left_cancel₀ (by positivity : (m : ℤ)+3 ≠ 0)
    linear_combination h - four m
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
    linear_combination four m

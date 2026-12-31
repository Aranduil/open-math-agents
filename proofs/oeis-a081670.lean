import OMAStatements.S_oeis_a081670

theorem OMA.solution : type_of% @OMA.S_oeis_a081670.main := by
  rintro (_|_|_|k) hn <;> try omega
  have h (j : ℕ) : ((j:ℤ)+1) * (j+1).centralBinom = 2*(2*j+1)*j.centralBinom :=
    mod_cast Nat.succ_mul_centralBinom_succ j
  have h2 := h (k+2)
  have h1 := h (k+1)
  simp [OMA.S_oeis_a081670.a, add_assoc] at h1 h2 ⊢
  linear_combination (3*(k:ℤ)^2+k+2)*h2 - 4*(3*(k:ℤ)^2+4*k+2)*h1
    + 3*(3*(k:ℤ)^2+7*k+6)*h k

import OMAStatements.S_oeis_a176830

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a176830.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a176967.lean (via LTS Wiki)

/-! The original formalization in PR #15989 uses the square of the series obtained from
the quadratic convolution. Differentiating that square and eliminating it
gives a linear equation whose coefficients yield Mathar's recurrence. -/
open PowerSeries OMA.S_oeis_a176830

-- Describe the whole prefix in one induction so each convolution index is a list lookup.
private theorem conv (k : ℕ) :
    a (k+1+1) - ∑ j ∈ Finset.range (k+1+1), a j * a (k+1-j) = (k : ℤ) + 1 := by
  have L : ∀ n, aList n = (List.range (n + 1)).map a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rcases n with _ | n
      · rfl
      simp [aList, ih]
      conv_rhs => unfold a; simp [aList, ih]
  rw [sub_eq_iff_eq_add']
  show (aList (k + 2)).getD (k + 2) 0 = _
  simp [aList, L]
  exact Finset.sum_congr rfl fun p hp => by simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a176830.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  let D := PowerSeries.derivative (R := ℤ)
  have z (k : ℕ) [k.AtLeastTwo] : D (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  set F : ℤ⟦X⟧ := mk a
  set B : ℤ⟦X⟧ := mk fun n => a (n+1) - ∑ j ∈ Finset.range (n+1), a j * a (n-j)
  have e1 : F = 1 + X * (F*F + B) := by
    ext (_ | n)
    · simp [F, a, aList]
    · rw [map_add, coeff_succ_X_mul, map_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [F, B]
  have e2 : (1-X) * ((1-X) * B) = 3 - 5*X + 3*X^2 := by
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | n) <;>
      simp [sub_mul, mul_sub, coeff_succ_X_mul, B, conv, -eq_intCast]
    all_goals decide
  let P : ℤ⟦X⟧ := 1 - 6*X - 3*X^2 + 16*X^3 - 12*X^4
  set S : ℤ⟦X⟧ := (1-X) * (1-2*X*F)
  have hs : S^2 = P := by
    dsimp [S, P]
    linear_combination (-4*X) * ((1-X)^2*e1 + X*e2)
  -- Differentiate the discriminant without inverting S.
  have E : 2 * P * D S - D P * S = 0 := by
    rw [← hs]
    simp [D]
    ring
  have dS : D S = -(1-2*X*F) + (1-X)*(-2*F - 2*(X*D F)) := by
    simp [D, S, z]
    ring
  rw [dS] at E
  simp [D, S, P, z] at E
  simp only [← map_ofNat (C (R := ℤ))] at E
  have f (i : ℕ) : coeff i F = a i := by simp [F]
  have t (i : ℕ) : coeff i (X*PowerSeries.derivative (R := ℤ) F) = i*a i := by
    cases i <;> simp [coeff_derivative, F, mul_comm]
  have h := congrArg (coeff (m+5)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, f, coeff_X, -eq_intCast] at h ⊢
  linarith

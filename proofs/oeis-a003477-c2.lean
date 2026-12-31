import OMAStatements.S_oeis_a003477_c2

open OMA.S_oeis_a003477_c2
open PowerSeries Finset
open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a003477_c2.main := by
  let D : ℤ⟦X⟧ := (1 - C 2 * X) * (1 + X ^ 2)
  let F : ℤ⟦X⟧ := 1 - X - C 2 * X ^ 3
  let G : ℤ⟦X⟧ := 1 - X
  let A := invOfUnit (D * F) 1
  let B := invOfUnit (D * G) 1
  have hA : (D * F) * A = 1 := by
    apply mul_invOfUnit
    simp [D, F]
  have hB : (D * G) * B = 1 := by
    apply mul_invOfUnit
    simp [D, G]
  have hFA : F * A = G * B := by
    apply mul_left_cancel₀ (a := D)
    · intro h
      have hc := congrArg constantCoeff h
      simpa [D] using hc
    · rw [← mul_assoc, ← mul_assoc, hA, hB]
  have hrec : (A - B) - X * (A - B) = X ^ 3 * (C 2 * A) := by
    change (1 - X - C 2 * X ^ 3) * A = (1 - X) * B at hFA
    linear_combination hFA
  have hsum : ∀ n : ℕ, coeff n (A - B) = 2 * ∑ j ∈ range (n - 2), coeff j A := by
    intro n
    induction n with
    | zero =>
      have h := congrArg (coeff 0) hrec
      simpa [coeff_X_pow_mul] using h
    | succ n ih =>
      have h := congrArg (coeff (n + 1)) hrec
      rw [map_sub, coeff_succ_X_mul, ih, coeff_X_pow_mul', coeff_C_mul] at h
      by_cases hn : 3 ≤ n + 1
      · rw [if_pos hn] at h
        rw [show n + 1 - 2 = (n - 2) + 1 by omega, sum_range_succ, mul_add]
        rw [show n + 1 - 3 = n - 2 by omega] at h
        linarith
      · rw [if_neg hn] at h
        rw [show n + 1 - 2 = n - 2 by omega]
        linarith
  intro n _
  change coeff n A = coeff n B + 2 * ∑ j ∈ range (n - 2), coeff j A
  have h := hsum n
  rw [map_sub] at h
  linarith

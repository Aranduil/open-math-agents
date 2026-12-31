import OMAStatements.S_oeis_a267622

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a267622.lean (via LTS Wiki)
-- The elementary rule is checked on its eight Boolean inputs.
open OMA.S_oeis_a267622 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267622.main := by
  have r : ∀ l c b, rule l c b = (!c || b) := by decide
  have gap (n : ℕ) : state (n+1) = fun x => decide (x ≠ -(n : ℤ)) := by
    induction n with
    | zero =>
      funext x
      by_cases h : x = 0 <;> simp [state, step, r, initial, h]
    | succ n ih =>
      funext x
      change step (state (n+1)) x = _
      rw [ih]
      by_cases h : x = -(n : ℤ) <;> by_cases q : x+1 = -(n : ℤ) <;>
        simp [step, r, h, q] <;> omega
  -- The second digit is always zero. Increasing the crop appends two ones.
  have jump (n : ℕ) : a (n+2) = 100 * a (n+1) + 11 := by
    have same (m : ℕ) :
        encode (state (n+2)) (-((n+2 : ℕ) : ℤ)) m =
        encode (state (n+1)) (-((n+1 : ℕ) : ℤ)) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [encode, encode, ih, gap (n+1), gap n]
        congr 2
        exact decide_eq_decide.mpr (by omega)
    rw [a, a, show 2*(n+2)+1 = 2*(n+1)+1+1+1 by omega, encode, encode, same, gap (n+1)]
    simp only [bit, decide_eq_true_iff]
    split_ifs <;> omega
  have recu (n : ℕ) (hn : 2 < n) :
      (a n : ℤ) = 101 * (a (n-1) : ℤ) - 100 * (a (n-2) : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change (a (m+3) : ℤ) = 101 * (a (m+2) : ℤ) - 100 * (a (m+1) : ℤ)
    have h₁ := jump m
    have h₂ : a (m+3) = 100 * a (m+2) + 11 := jump (m+1)
    omega
  refine ⟨recu, ?_⟩
  rw [show series * ((1-X)*(1-100*X)) =
    series - C 101 * (series * X^1) + C 100 * (series * X^2) by simp; ring,
    show (1 + 10 * X^2 : ℤ⟦X⟧) = 1 + C 10 * X^2 by simp]
  ext n
  simp only [series, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_C]
  by_cases h : n < 3
  · interval_cases n <;> decide
  · have := recu n (by omega)
    split_ifs <;> omega

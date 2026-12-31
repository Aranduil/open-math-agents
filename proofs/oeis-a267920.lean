import OMAStatements.S_oeis_a267920

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a267920.lean (via LTS Wiki)
-- The elementary rule is checked on its eight Boolean inputs.
open OMA.S_oeis_a267920 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267920.main := by
  have r : ∀ l c b, rule l c b = (!c || l) := by decide
  have gap (n : ℕ) : state (n+1) = fun x => decide (x ≠ (n : ℤ)) := by
    induction n with
    | zero =>
      funext x
      by_cases h : x = 0 <;> simp [state, step, r, initial, h]
    | succ n ih =>
      funext x
      change step (state (n+1)) x = _
      rw [ih]
      by_cases h : x = (n : ℤ) <;> by_cases q : x-1 = (n : ℤ) <;>
        simp [step, r, h, q] <;> omega
  -- For Colin Barker's formula, separate the final 01 from the preceding string of ones.
  have ones (n m : ℕ) (h : m ≤ 2*n+1) :
      encode (state (n+1)) (-((n+1 : ℕ) : ℤ)) m = encode (fun _ => true) 0 m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [encode, encode, ih (by omega), gap n]
      simp only [bit, decide_eq_true_iff, if_true]
      split_ifs <;> omega
  have f (n : ℕ) : a (n+1) = 100 * encode (fun _ => true) 0 (2*n+1) + 1 := by
    rw [a, show 2*(n+1)+1 = 2*n+1+1+1 by omega, encode, encode, ones n _ le_rfl, gap n]
    simp only [bit, decide_eq_true_iff]
    split_ifs <;> omega
  have jump (n : ℕ) : a (n+2) = 100 * a (n+1) + 1001 := by
    rw [f (n+1), f n, show 2*(n+1)+1 = 2*n+1+1+1 by omega, encode, encode]
    simp only [bit, if_true]
    omega
  have recu (n : ℕ) (hn : 2 < n) :
      (a n : ℤ) = 101 * (a (n-1) : ℤ) - 100 * (a (n-2) : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change (a (m+3) : ℤ) = 101 * (a (m+2) : ℤ) - 100 * (a (m+1) : ℤ)
    have h₁ := jump m
    have h₂ : a (m+3) = 100 * a (m+2) + 1001 := jump (m+1)
    omega
  refine ⟨recu, ?_⟩
  rw [show series * ((1-X)*(1-100*X)) =
    series - C 101 * (series * X^1) + C 100 * (series * X^2) by simp; ring,
    show (1 + 1000 * X^2 : ℤ⟦X⟧) = 1 + C 1000 * X^2 by simp]
  ext n
  simp only [series, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_C]
  by_cases h : n < 3
  · interval_cases n <;> decide
  · have := recu n (by omega)
    split_ifs <;> omega

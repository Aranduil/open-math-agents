import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Proof of OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1

With `q = 4 * k + 3`, the bound `p ^ a * q ≤ 600` leaves only `p ≤ 9`, `a < 5` and `k < 16`.
In every case in the range `(300, 600]` the condition `σ (n + 12) = σ n + 12` fails.
-/

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n p q a hlo hhi _ hA _ _ _ _ hp _ hpq hp4 hq4 ha hn
  have hσ := hA.2.2.2
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  subst hn
  have h3 : 3 ≤ p := by omega
  have h7 : p ^ a * 7 ≤ 600 := (Nat.mul_le_mul_left _ (by omega)).trans hhi
  have h3a := Nat.pow_le_pow_left h3 a
  have h2a := Nat.pow_le_pow_right hp.pos ha
  have h9 := (Nat.pow_le_pow_left h3 2).trans h2a
  have hk : k < 16 := by nlinarith
  have hp9 : p ≤ 9 := by nlinarith
  have ha5 : a < 5 := (Nat.pow_lt_pow_iff_right (a := 3) (by norm_num)).1 (by omega)
  interval_cases p <;> try omega
  all_goals interval_cases a <;> interval_cases k <;> first
    | omega
    | simp [ArithmeticFunction.sigma_one_apply, Nat.divisors_ofNat] at hσ

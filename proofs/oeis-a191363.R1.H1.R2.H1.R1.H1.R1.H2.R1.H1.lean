import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1

-- Step oeis-a191363.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1
-- Credit: @op200

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/oeis-a233793.R1.H2.R1.H2.R1.H2.R1.H1.lean#L60-L62 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma sum441 : ArithmeticFunction.sigma 1 441 = 741 := by decide +kernel

private lemma square_case {m : ℕ} (lo : 300 < m) (hi : m ≤ 600) (odd : Odd m)
    (sq : IsSquare m) (h : ¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q ^ e) : m = 441 := by
  obtain ⟨a, rfl⟩ := sq
  have lower : 17 < a := Nat.mul_self_lt_mul_self_iff.mp (by omega)
  have upper : a < 25 := Nat.mul_self_lt_mul_self_iff.mp (by omega)
  have parity := Nat.odd_iff.mp (Nat.odd_mul.mp odd).1
  have cases_a : a = 19 ∨ a = 21 ∨ a = 23 := by omega
  rcases cases_a with rfl | rfl | rfl
  · exact (h ⟨19, 2, by decide, by decide, rfl⟩).elim
  · rfl
  · exact (h ⟨23, 2, by decide, by decide, rfl⟩).elim

theorem OMA.solution : OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro m p lo hi _ odd _ _ _ sq _ h
  rw [square_case lo hi odd sq h, sum441]
  -- Equality would force 141 * p = 743.
  omega

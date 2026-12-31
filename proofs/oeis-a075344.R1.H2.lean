import OMAReductions.R_oeis_a075344_R1

-- Step oeis-a075344.R1.H2: hypothesis H2 of reduction oeis-a075344.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ (b : ℕ → ℕ), ¬ Function.Injective b → b 0 = 1 →       (∀ n : ℕ, IsLeast {v : ℕ | b n < v ∧ compositeCountBetween (b n) v = n + 1} (b (n + 1))) →       ∀ n : ℕ, ∃ p : ℕ, b n < p ∧ p < b (n + 1) ∧ Nat.Prime p

theorem OMA.solution : OMA.R_oeis_a075344_R1.H2 := by
  intro b hn _ step
  have inc : StrictMono b := strictMono_nat_of_lt_succ fun n => (step n).1.1
  exact (hn inc.injective).elim

import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a114785.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a114785.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → prime 100 < p → p % 4 = 3 →     ¬ ((p - 1) / 2).Prime →     (¬ ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (10 : ZMod p) ∧       (∀ q, q.Prime → q < p → ¬ r ∣ q - 1)) →     ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial

theorem OMA.solution : OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hp _ h
  change Nat.nth Nat.Prime 99 < p at h
  have le := Nat.monotone_primeCounting' (h.le.trans hp)
  rw [Nat.primeCounting'_nth_eq] at le
  have count : Nat.primeCounting' 300 = 62 := by decide +kernel
  omega

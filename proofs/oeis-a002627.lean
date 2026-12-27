import OMAStatements.S_oeis_a002627

-- A002627. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a002627.lean#L5-L31 (via LTS Wiki)
open OMA.S_oeis_a002627 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a002627.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a]
    ring
  intro n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), Nat.div_self (Nat.factorial_pos _), one_mul]
    rw [Finset.sum_congr (s₂ := Icc 1 n) rfl (g := fun k =>
      (n+1) * (n.factorial / k.factorial * a k)) fun k hk => by
        rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (mem_Icc.mp hk).2),
          mul_assoc]]
    rw [← mul_sum, Nat.factorial_succ]
    simp only [a] at ih ⊢
    nlinarith [congrArg (fun x => (n+1)*x) ih]

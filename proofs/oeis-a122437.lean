import OMAStatements.S_oeis_a122437
open OMA.S_oeis_a122437

theorem OMA.solution : type_of% @OMA.S_oeis_a122437.main := by
  intro h n hn d hd
  obtain ⟨hi, first⟩ := (h n hn d).mp hd
  cases d with
  | zero => simp [oddSteps] at hi
  | succ d =>
    let u := oddSteps n (d+1)
    have lo : 2^d ≤ 3^oddSteps n d := by
      by_contra! h'
      have := first h'
      omega
    refine ⟨u, ?_⟩
    rw [Nat.succ_add, Nat.succ.injEq, eq_comm]
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> rw [(by decide : 6 = 3*2), mul_pow]
    · rw [pow_add]; gcongr 1; exact lo.trans (by dsimp [u, oddSteps]; gcongr <;> omega)
    · rw [Nat.add_right_comm, pow_add]; gcongr 1; exact hi

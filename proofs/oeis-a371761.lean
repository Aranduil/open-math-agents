import OMAStatements.S_oeis_a371761

open OMA.S_oeis_a371761

private lemma logpred (n : ℕ) : (2^(n+1)-1).log2 = n := by
  have hp : 0 < 2^n := by positivity
  apply (Nat.log2_eq_iff (by rw [pow_succ]; omega)).2
  constructor <;> rw [pow_succ] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a371761.main := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [A, B]
  | succ n ih =>
    have hp : 1 < 2 ^ (n + 1) := Nat.one_lt_pow' n 0
    intro k
    rw [B]
    simp only [hp.not_ge, if_false, logpred]
    cases k with
    | zero => simp [A]
    | succ k =>
      simp only [if_neg (by omega : ¬ n + 1 + (k + 1) ≤ n + 1),
        show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ]; omega,
        show n + 1 + (k + 1) - n - 1 = k + 1 by omega]
      rw [A]
      simp [ih]

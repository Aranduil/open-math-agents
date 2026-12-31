import OMAReductions.R_wp_feit_thompson_conjecture_R1

-- Step wp-feit-thompson-conjecture.R1.H1
-- Credit: @charlesbreeze
-- Credit: @mwhuss for the Lean statement and @adavidzh for the parity reduction
-- Credit: GPT-6 for the quotient comparison and Lean proof
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3753263abadf7ef1202f4bcce93b05ed7625836b/reductions/wp-feit-thompson-conjecture.R1.lean
-- Source: https://en.wikipedia.org/wiki/Feit–Thompson_conjecture
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420806
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-feit-thompson-conjecture.R1.lean

-- At p = 2 the right quotient is q+1, strictly below 2^q-1 for every q ≥ 3.
private lemma quotient_gap (q : ℕ) (h : 3 ≤ q) :
    0 < (q ^ 2 - 1) / (q - 1) ∧ (q ^ 2 - 1) / (q - 1) < 2 ^ q - 1 := by
  have fac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    rw [Nat.mul_sub, add_mul, one_mul, mul_one, sq]
    omega
  have large : q + 2 < 2 ^ q := by
    clear fac
    induction q, h using Nat.le_induction with
    | base => decide
    | succ q _ ih =>
      rw [pow_succ]
      omega
  rw [fac, Nat.mul_div_cancel _ (show 0 < q - 1 by omega)]
  omega

theorem OMA.solution : OMA.R_wp_feit_thompson_conjecture_R1.H1 := by
  intro p q even hp hq diff dvd
  have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right (by omega)
  subst p
  obtain ⟨pos,lt⟩ := quotient_gap q (by have := hq.two_le; omega)
  rw [show (2:ℕ) - 1 = 1 by decide, Nat.div_one] at dvd
  exact lt.not_ge (Nat.le_of_dvd pos dvd)

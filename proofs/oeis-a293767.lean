import OMAStatements.S_oeis_a293767

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a293767.lean#L5-L26 (via LTS Wiki)
-- Clark Kimberling's conjecture, formalized by @schulzee.
-- Retain the linked proof's gap argument and golden-ratio estimate.
-- At the induction step the exact recurrence and b(n) ≥ n + b(0)
-- account directly for the subtraction in the correction term.
open goldenRatio Real Filter

set_option maxHeartbeats 520000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293767.main := by
  intro a b A B c _ h _ k r
  have P n := r (n + 2) (by lia)
  have R n := B.add_le_nat n 0
  simp at P R
  have Q n : ¬b n + 2 < b (n+1) := by
    intro u
    have Y d := (c (b n + 1 + d % 2) (by lia)).2 fun ⟨j, _⟩ => by
      have := @B j n
      have := @B (n+1) j
      lia +mbtc
    obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := Y 0, Y 1
    clear h k u
    have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨R n, @A j i, @A (i+1) j, R i, r (i+1)⟩
    lia +mbtc
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm ?_ (by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 p).comp
      (tendsto_add_atTop_nat 2)).const_mul (4 * φ * φ)))
  intro n
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 4 * (n+2)^2 ∧
      φ < 2 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;>
      nlinarith [P n, Q n, R (n+1), goldenRatio_sq]
  have ⟨q, g, t, _⟩ := H n
  simp [div_sub' (q.trans_le g).ne']
  exact (div_le_div₀ (by positivity) t q g).trans_eq (by field)

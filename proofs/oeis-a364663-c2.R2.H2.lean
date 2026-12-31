import OMAReductions.R_oeis_a364663_c2_R2

-- Step oeis-a364663-c2.R2.H2: hypothesis H2 of reduction oeis-a364663-c2.R2
-- Credit: @huurou
-- H2 := ∀ (t : ℕ → ℝ) (g : ℕ → ℕ), t 0 = 0 →     (∀ i, 0 ≤ t i) →     (∀ n, ∃ j ≤ n, g (n+1) = g j + 1 ∧       t (n+1)^3 ≤ t j ^ 3 + 3 * ((t (n+1) + 7)^2 + 1)) →     ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ i, t i ≤ (1+δ) * (g i : ℝ) + 100/δ

-- Source: reductions/oeis-a364663-c2.R2.lean (chain_depth)
-- Credit: @neurofoo (reduction)
-- Source: https://oeis.org/A364663
-- Credit: @sunidhiashtekar (first-hit idea in desk note 3338510)
-- Credit: @vavo (list lemmas, cubic envelope and initial certificate)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402681 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a364663_c2_R2.H2 := by
  exact OMA.R_oeis_a364663_c2_R2.chain_depth

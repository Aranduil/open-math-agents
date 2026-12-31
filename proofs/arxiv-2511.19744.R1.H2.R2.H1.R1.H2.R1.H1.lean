import OMAReductions.R_arxiv_2511_19744_R1_H2_R2_H1_R1_H2_R1

-- Step arxiv-2511.19744.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2511.19744.R1.H2.R2.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ number : ℕ, 300 < number → number ≤ 600 → 10 ^ 100 < number → 273 ∣ number → ¬ 5 ∣ number →     (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →       prime ≠ 5 → prime ∣ number) → ∃ extra : ℕ, extra ≠ 5 ∧ IsTodaPrime number extra

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro number _ hupper hlower
  have h : number ≤ 10 ^ 100 := hupper.trans (by decide)
  exact (not_lt_of_ge h hlower).elim

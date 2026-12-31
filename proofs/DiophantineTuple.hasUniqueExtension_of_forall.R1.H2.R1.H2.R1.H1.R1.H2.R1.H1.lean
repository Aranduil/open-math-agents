import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: @adavidzh’s parity split, https://github.com/lefttosolve2/open-math-agents/pull/415080
-- H1 := ∀ (a b c n : ℕ), a % 2 = 0 → a % 2 ≠ 0 → a ≤ 300 → 0 < a → a < b → b < c →     IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →     3 ≤ n →     64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] 0 →     ¬ IsSquare (a * (regularExtension b c)^[n] 0 + 1)

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  -- The parent already assumes the remainder is nonzero.
  intro a _ _ _ heven hodd
  exact (hodd heven).elim

import OMAReductions.R_mo_277969_R3

-- Step mo-277969.R3.H1: hypothesis H1 of reduction mo-277969.R3
-- Credit: @PythonProgrammer77
-- H1 := ∀ k : ℕ, 1 ≤ k → 2 * k^k ≤ (k+1)^k

-- Source: parent reduction mo-277969.R3 by @Aranduil.
-- Its Bernoulli inequality lemma has exactly the needed natural-number bound.
theorem OMA.solution : OMA.R_mo_277969_R3.H1 := by
  exact OMA.R_mo_277969_R3.power_bound

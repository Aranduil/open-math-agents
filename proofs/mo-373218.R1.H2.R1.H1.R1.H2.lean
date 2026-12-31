import OMAReductions.R_mo_373218_R1_H2_R1_H1_R1

-- Step mo-373218.R1.H2.R1.H1.R1.H2
-- The preferred charts form a charted space. Compactness gives sigma-compactness,
-- so a countable subcover of second-countable chart domains suffices.
-- Credit: @benfavre
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/882cc3dc3b8600b39638d5e0c6c3e7ba5838d2ed/proofs/mo-373218.R1.H2.R1.H1.R1.H2.lean

open OMA.S_mo_373218

theorem OMA.solution : OMA.R_mo_373218_R1_H2_R1_H1_R1.H2 := by
  intro X _ _ _ _ A _ hnot hFanoA
  letI : ChartedSpace (Coord 1) X :=
    ⟨Set.range A, A, hFanoA.1.1, fun x => Set.mem_range_self x⟩
  exact (hnot (ChartedSpace.secondCountable_of_sigmaCompact (Coord 1) X)).elim

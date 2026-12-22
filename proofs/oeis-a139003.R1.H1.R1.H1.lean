import OMAReductions.R_oeis_a139003_R1_H1_R1
import Mathlib

open OMA.S_oeis_a139003 (Step)

theorem OMA.solution :
    OMA.R_oeis_a139003_R1_H1_R1.H1 := by
  intro threshold hle
  have hs3 : 1 = Nat.sqrt 3 :=
    le_antisymm (Nat.le_sqrt.mpr (by omega)) (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega)))
  have hs6 : 2 = Nat.sqrt 6 :=
    le_antisymm (Nat.le_sqrt.mpr (by omega)) (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega)))
  have h31 : Step 3 1 := Or.inr hs3
  have h36 : Step 3 6 := Or.inl (by decide)
  have h62 : Step 6 2 := Or.inr hs6
  refine ⟨1, hle, fun m hm1 hm2 => ?_⟩
  interval_cases m
  · exact Relation.ReflTransGen.single h31
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single h36) h62

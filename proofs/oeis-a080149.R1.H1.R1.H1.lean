import OMAReductions.R_oeis_a080149_R1_H1_R1
import Mathlib

open Polynomial

theorem OMA.solution :
    OMA.R_oeis_a080149_R1_H1_R1.H1 := by
  intro fs hfs _ _
  subst hfs
  have huniv : {n : ℕ | ∀ f ∈ (∅ : Finset ℤ[X]), (Polynomial.eval (n : ℤ) f).natAbs.Prime} =
      Set.univ := by
    ext n
    simp
  rw [huniv]
  exact Set.infinite_univ

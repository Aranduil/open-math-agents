import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1_H3_R1

/-!
# Vacuous Branch for Nonempty Real Polynomial Ring

Since the ring of real polynomials `ℝ[X]` is nonempty (witnessed by any given
polynomial `P`), the hypothesis `¬ Nonempty (ℝ[X])` yields an immediate contradiction.
-/

theorem OMA.solution :
    OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1_H3_R1.H2 := by
  intro P _ hne
  exact False.elim (hne ⟨P⟩)

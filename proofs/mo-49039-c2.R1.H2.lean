import OMAReductions.R_mo_49039_c2_R1

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : OMA.R_mo_49039_c2_R1.H2 := by
  intro k _ C c p hsec
  refine ⟨fun s => ⟨p.base s, ?_⟩⟩
  have hcomp : c.base (p.base s) = s := by
    change (p ≫ c).base s = s
    rw [hsec]
    rfl
  exact hcomp

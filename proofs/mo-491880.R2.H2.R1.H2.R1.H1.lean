import OMAReductions.R_mo_491880_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set MeasureTheory

theorem OMA.solution : OMA.R_mo_491880_R2_H2_R1_H2_R1.H1 := by
  intro A hConv hRat
  let E (q : ℚ) : Set ℝ := {x : ℝ | (x, (q : ℝ)) ∈ A}
  have hcover : {p : ℝ × ℝ | p.2 ∈ interior {y : ℝ | (p.1, y) ∈ A}} =
      ⋃ p : ℚ, ⋃ q : ℚ, (E p ∩ E q) ×ˢ Ioo (p : ℝ) (q : ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_Ioo, E]
    constructor
    · intro hy
      obtain ⟨l, u, hyI, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy)
      obtain ⟨p, hlp, hpy⟩ := exists_rat_btwn hyI.1
      obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hyI.2
      exact ⟨p, q,
        ⟨(interior_subset (hsub ⟨hlp, hpy.trans hyI.2⟩) : (p : ℝ) ∈ {z : ℝ | (x, z) ∈ A}),
         (interior_subset (hsub ⟨hyI.1.trans hyq, hqu⟩) : (q : ℝ) ∈ {z : ℝ | (x, z) ∈ A})⟩,
        hpy, hyq⟩
    · rintro ⟨p, q, ⟨hp, hq⟩, hpy, hyq⟩
      have hsub : Ioo (p : ℝ) (q : ℝ) ⊆ {z : ℝ | (x, z) ∈ A} := fun z hz =>
        (hConv x).ordConnected.out hp hq ⟨hz.1.le, hz.2.le⟩
      exact interior_maximal hsub isOpen_Ioo ⟨hpy, hyq⟩
  have hdom : {x : ℝ | (interior {y : ℝ | (x, y) ∈ A}).Nonempty} =
      ⋃ p : ℚ, ⋃ q : ℚ, if (p : ℝ) < (q : ℝ) then E p ∩ E q else ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, E]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨l, u, hyI, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy)
      obtain ⟨p, hlp, hpy⟩ := exists_rat_btwn hyI.1
      obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hyI.2
      refine ⟨p, q, ?_⟩
      rw [if_pos (hpy.trans hyq)]
      exact ⟨(interior_subset (hsub ⟨hlp, hpy.trans hyI.2⟩) : (p : ℝ) ∈ {z : ℝ | (x, z) ∈ A}),
             (interior_subset (hsub ⟨hyI.1.trans hyq, hqu⟩) : (q : ℝ) ∈ {z : ℝ | (x, z) ∈ A})⟩
    · rintro ⟨p, q, hpq⟩
      split_ifs at hpq with hlt
      · refine ⟨((p : ℝ) + (q : ℝ)) / 2, ?_⟩
        have hsub : Ioo (p : ℝ) (q : ℝ) ⊆ {z : ℝ | (x, z) ∈ A} := fun z hz =>
          (hConv x).ordConnected.out hpq.1 hpq.2 ⟨hz.1.le, hz.2.le⟩
        exact interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
      · exact False.elim hpq
  constructor
  · rw [hcover]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
      ((hRat p).inter (hRat q)).prod measurableSet_Ioo
  · rw [hdom]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => by
      split_ifs
      · exact (hRat p).inter (hRat q)
      · exact MeasurableSet.empty

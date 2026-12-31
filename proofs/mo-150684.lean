import OMAStatements.S_mo_150684

-- Source: https://mathoverflow.net/questions/150684 (Changyu Guo)
-- Source: https://mathoverflow.net/a/381894 (Liangpan Li, CC BY-SA 4.0)
-- Credit: @dogaozden for the statement and original disproof, @Oceanswave for a shortening.
-- Credit: @hb6026-blip for the two-coordinate square map and projection argument.

open MeasureTheory Set
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150684.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 2)
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let f := fun x : E => e.symm (fun i => x i ^ 2)
  have smooth : ContDiff ℝ ∞ f := by
    apply e.symm.contDiff.comp
    exact contDiff_pi.mpr fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.pow 2
  have null : ∀ y, μH[1] (f ⁻¹' {y}) = 0 := by
    intro y
    haveI := Measure.noAtoms_hausdorff (X := E) (d := 1) one_pos
    -- Each coordinate has at most two choices, even when the fiber is empty.
    have hs : {u : Fin 2 → ℝ | ∀ i, u i ∈ ({√(y i), -√(y i)} : Set ℝ)}.Finite :=
      Set.Finite.pi' fun _ => Set.toFinite _
    refine ((hs.preimage e.injective.injOn).subset ?_).measure_zero _
    rintro x (rfl : f x = y) i
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (Real.sq_sqrt (sq_nonneg (x i))).symm
  -- An open range would have open projection, but zero is its minimum.
  have ho : IsOpen (range fun x : E => x 0 ^ 2) :=
    ((isOpenMap_eval (0 : Fin 2)).comp (e.toHomeomorph.isOpenMap.comp (h f smooth null))).isOpen_range
  have hp : range (fun x : E => x 0 ^ 2) ⊆ Ioi 0 := by
    rw [← interior_Ici]
    exact interior_maximal (range_subset_iff.mpr fun x => mem_Ici.mpr (sq_nonneg (x 0))) ho
  exact lt_irrefl (0 : ℝ) (hp ⟨0, by simp⟩)

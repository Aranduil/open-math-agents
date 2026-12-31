import OMAReductions.R_wp_woodall_s_conjecture_R2_H2_R1

-- Step wp-woodall-s-conjecture.R2.H2.R1.H2: hypothesis H2 of reduction wp-woodall-s-conjecture.R2.H2.R1
-- Credit: @csjune

open Finset

theorem OMA.solution : OMA.R_wp_woodall_s_conjecture_R2_H2_R1.H2 := by
  classical
  intro B L _ P p k M hcap
  let fiber (b : B) : Finset L := P.filter fun a => p a = b
  let eM (b : B) : ↥(M b) ≃ Fin (M b).card := (M b).equivFin
  let eF (b : B) : ↥(fiber b) ≃ Fin (fiber b).card := (fiber b).equivFin
  let assign (b : B) (i : ↥(M b)) : ↥(fiber b) :=
    (eF b).symm (Fin.castLE (hcap b) (eM b i))
  have assign_inj (b : B) : Function.Injective (assign b) := by
    intro x y h
    exact (eM b).injective (Fin.castLE_injective (hcap b) ((eF b).symm.injective h))
  let J (i : Fin k) : Finset L :=
    P.filter fun a => ∃ hi : i ∈ M (p a), (assign (p a) ⟨i, hi⟩).val = a
  refine ⟨J, fun i => filter_subset _ _, ?_, ?_⟩
  · intro b i hi
    let y := assign b ⟨i, hi⟩
    have hy : y.val ∈ fiber b := y.property
    obtain ⟨hyP, hyp⟩ := mem_filter.mp hy
    refine ⟨y.val, mem_filter.mpr ⟨hyP, ?_⟩, hyp⟩
    rw [hyp]
    exact ⟨hi, rfl⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨hi, hai⟩ := (mem_filter.mp ha).2
    obtain ⟨hj, haj⟩ := (mem_filter.mp hb).2
    have hsub : (⟨i, hi⟩ : ↥(M (p a))) = ⟨j, hj⟩ :=
      assign_inj (p a) (Subtype.ext (hai.trans haj.symm))
    exact hij (congrArg Subtype.val hsub)

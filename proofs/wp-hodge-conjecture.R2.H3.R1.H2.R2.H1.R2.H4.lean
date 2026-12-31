import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2
import Mathlib.LinearAlgebra.Dual.Lemmas

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f21b69c4f36344976a37debe8729cf8458c15c4e/reductions/wp-hodge-conjecture.R2.H3.R1.H2.R2.H1.R2.lean
/-!
# Extending a local cochain modulo cycles

The annihilator of the intersection splits as a sum even in infinite
dimension. The summand annihilating all cycles already agrees with the
given functional on every chain supported in the specified set.
-/

open OMA.S_wp_hodge_conjecture in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2.H4 := by
  intro n m U φ vanish
  obtain ⟨Z,hZ⟩ : ∃ Z : Submodule ℚ (Chain m (HSpace n)), ∀ a, a ∈ Z ↔ IsCycle a := by
    cases m with
    | zero => exact ⟨⊤, fun _ => iff_of_true (Submodule.mem_top) trivial⟩
    | succ j => exact ⟨(boundary j).ker, fun _ => Iff.rfl⟩
  let S := {s : Simplex m (HSpace n) | ∀ t, s t ∈ U}
  let C := Finsupp.supported ℚ ℚ S
  have h : φ ∈ (C ⊓ Z).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro a ha
    apply vanish a _ ((hZ a).mp ha.2)
    intro s hs
    exact (Finsupp.mem_supported ℚ a).mp ha.1 (Finsupp.mem_support_iff.mpr hs)
  rw [Subspace.dualAnnihilator_inf_eq] at h
  obtain ⟨f,hf,g,hg,rfl⟩ := Submodule.mem_sup.mp h
  refine ⟨g, fun a ha => (Submodule.mem_dualAnnihilator _).mp hg a ((hZ a).mpr ha), ?_⟩
  intro s hs
  have hmem : Finsupp.single s (1 : ℚ) ∈ C := Finsupp.single_mem_supported ℚ 1 hs
  rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator _).mp hf _ hmem, zero_add]

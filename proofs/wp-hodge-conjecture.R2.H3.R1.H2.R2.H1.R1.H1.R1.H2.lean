import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1

-- Credit: @BAIPIAOKER for the original proof and annihilator argument.
-- Credit: @sashaMSU for the shorter version.

open OMA.S_wp_hodge_conjecture Submodule Finsupp in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro E _ q S φ h
  obtain ⟨Z, hz⟩ : ∃ Z : Submodule ℚ (Chain q E), ∀ a, a ∈ Z ↔ IsCycle a := by
    cases q with
    | zero => exact ⟨⊤, by simp [IsCycle]⟩
    | succ j => exact ⟨(boundary j).ker, fun _ => .rfl⟩
  by_contra! H
  have e : φ ∈ (Z ⊓ supported ℚ ℚ S).dualAnnihilator :=
    (mem_dualAnnihilator _).2 fun a ha =>
      H a (fun _ hi => (mem_supported ℚ a).1 ha.2 hi) ((hz a).1 ha.1)
  rw [Subspace.dualAnnihilator_inf_eq, mem_sup] at e
  obtain ⟨f,hf,g,hg,rfl⟩ := e
  obtain ⟨s,hs,ne⟩ := h f fun a ha => (mem_dualAnnihilator _).1 hf a ((hz a).2 ha)
  exact ne (by rw [LinearMap.add_apply, (mem_dualAnnihilator _).1 hg _
    (single_mem_supported ℚ 1 hs), add_zero])

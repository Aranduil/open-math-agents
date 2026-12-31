import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro T _ m z cont arcs F mem big
  obtain ⟨D, hd, arc⟩ := arcs
  have continuousF (j : ℕ) : Continuous (F j) := by
    generalize he : F j = f
    have hf : f ∈ Algebra.adjoin ℂ (Set.range (fun i t => z t i)) := he ▸ mem j
    clear he
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain ⟨i, rfl⟩ := hf; exact cont i
    | algebraMap r => exact continuous_const
    | add _ _ _ _ ha hb => exact ha.add hb
    | mul _ _ _ _ ha hb => exact ha.mul hb
  have exists_open : ∃ j, (interior {t | F j t = 0}).Nonempty := by
    by_contra! none
    apply big
    rw [show {t | ∃ j, F j t = 0} = ⋃ j, {t | F j t = 0} by ext; simp]
    apply isMeagre_iUnion
    intro j
    apply IsNowhereDense.isMeagre
    unfold IsNowhereDense
    rw [(isClosed_eq (continuousF j) continuous_const).closure_eq]
    exact none j
  obtain ⟨j, hj⟩ := exists_open
  obtain ⟨x, xd, hx⟩ := hd.exists_mem_open isOpen_interior hj
  refine ⟨j, fun y => ?_⟩
  have van : D ⊆ {t | F j t = 0} := by
    intro w wd
    obtain ⟨γ, cg, gx, gw, an⟩ := arc x xd w wd
    have af : AnalyticOnNhd ℝ (fun u => F j (γ u)) Set.univ := by
      generalize he : F j = f
      have hf : f ∈ Algebra.adjoin ℂ (Set.range (fun i t => z t i)) := he ▸ mem j
      clear he
      induction hf using Algebra.adjoin_induction with
      | mem f hf => obtain ⟨i, rfl⟩ := hf; exact an i
      | algebraMap r => exact analyticOnNhd_const
      | add _ _ _ _ ha hb => exact ha.add hb
      | mul _ _ _ _ ha hb => exact ha.mul hb
    have localzero : (fun u => F j (γ u)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      have ev : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ interior {t | F j t = 0} :=
        cg.continuousAt.eventually (isOpen_interior.eventually_mem (gx.symm ▸ hx))
      exact ev.mono fun _ h => (interior_subset (s := {t | F j t = 0}) h)
    have allzero := af.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ _) localzero
    change F j w = 0
    rw [← gw]
    exact allzero (Set.mem_univ 1)
  exact closure_minimal van (isClosed_eq (continuousF j) continuous_const) (hd y)

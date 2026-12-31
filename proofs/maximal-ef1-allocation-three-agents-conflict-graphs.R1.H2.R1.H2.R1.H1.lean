import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1
import Mathlib

open Finset

-- Target step: maximal-ef1-allocation-three-agents-conflict-graphs.R1.H2.R1.H2.R1.H1
theorem OMA.solution : OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1.H1
  classical
  intro m A w hw hno
  set acc : Fin 3 → Fin 3 → Prop := fun i j => ∀ j', A j' = ∅ ∨ ∃ g ∈ A j',
    (∑ h ∈ (A j').erase g, w i h) ≤ ∑ h ∈ A j, w i h with hacc
  let t : Fin 3 → Finset (Fin 3) := fun i => univ.filter (fun j => acc i j)
  have hall : ¬ ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
    intro hs
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hs
    apply hno
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i j => ?_⟩
    have := hft i
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this j
  push_neg at hall
  obtain ⟨s, hs⟩ := hall
  have hN : (s.biUnion t).card ≤ 3 := by simpa using card_le_univ (s.biUnion t)
  have hs3 : s.card ≤ 3 := by simpa using card_le_univ s
  have hc : (s.biUnion t)ᶜ.card = 3 - (s.biUnion t).card := by
    rw [card_compl, Fintype.card_fin]
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq
    (s := (s.biUnion t)ᶜ) (n := 4 - s.card) (by omega)
  refine ⟨s, J, by omega, ?_⟩
  intro i hi
  have hJne : J.Nonempty := by rw [← card_pos]; omega
  obtain ⟨j0, hj0, hmax⟩ := J.exists_max_image (fun j => ∑ h ∈ A j, w i h) hJne
  have hmax' : ∀ j ∈ J, ∑ h ∈ A j, w i h ≤ ∑ h ∈ A j0, w i h := hmax
  have hrej : ∀ j ∈ J, ¬ acc i j := by
    intro j hj ha
    have := hJsub hj
    rw [mem_compl, mem_biUnion] at this
    exact this ⟨i, hi, by simp [t, ha]⟩
  have hr0 := hrej j0 hj0
  simp only [hacc, not_forall, not_or, not_exists, not_and, not_le] at hr0
  obtain ⟨k, hkne, hk⟩ := hr0
  have pos : ∀ S : Finset (Fin m), 0 ≤ ∑ h ∈ S, w i h :=
    fun S => sum_nonneg (fun h _ => (hw i h).le)
  have hsub : ∀ g, ∑ h ∈ (A k).erase g, w i h ≤ ∑ h ∈ A k, w i h := fun g =>
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun h _ _ => (hw i h).le)
  obtain ⟨g0, hg0⟩ := nonempty_iff_ne_empty.2 hkne
  refine ⟨k, ?_, ?_, ?_⟩
  · intro hkJ
    have h1 := hmax' k hkJ
    have h2 := hk g0 hg0
    linarith [hsub g0]
  · have h2 := hk g0 hg0
    have hne : ((A k).erase g0).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [he, sum_empty] at h2
      linarith [pos (A j0)]
    have e1 := card_erase_add_one hg0
    have e2 := hne.card_pos
    omega
  · intro j hj g hg
    exact lt_of_le_of_lt (hmax' j hj) (hk g hg)

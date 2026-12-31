import OMAReductions.R_e_reach_sc_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_e_reach_sc_R1.H1 := by
  unfold OMA.R_e_reach_sc_R1.H1
  intro n g s t h
  suffices aux : ∃ V : Finset (Fin n), t ∈ V ∧
      ∀ w ∈ V, ∃ E : Finset (Fin n × Fin n), E.card < V.card ∧
        (∀ e ∈ E, g e.1 e.2 = true ∧ e.2 ∈ V) ∧
        ∀ x : Fin n → ℝ, (∑ e ∈ E, (x e.1 - x e.2)) = x s - x w by
    obtain ⟨V, ht, paths⟩ := aux
    obtain ⟨E, hc, he, hf⟩ := paths t ht
    have hv : V.card ≤ n := by simpa using card_le_univ V
    exact ⟨E, lt_of_lt_of_le hc hv, fun e hmem => (he e hmem).1, hf⟩
  induction h with
  | refl =>
    refine ⟨{s}, by simp, ?_⟩
    intro w hw
    have hws := mem_singleton.mp hw
    subst w
    exact ⟨∅, by simp, by simp, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨V, ha, paths⟩ := ih
    by_cases hb : b ∈ V
    · exact ⟨V, hb, paths⟩
    refine ⟨insert b V, mem_insert_self _ _, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with hwb | hwV
    · subst w
      obtain ⟨E, hc, he, hf⟩ := paths a ha
      have fresh : (a, b) ∉ E := fun hmem => hb (he (a, b) hmem).2
      refine ⟨insert (a, b) E, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem fresh, card_insert_of_notMem hb]
        exact Nat.succ_lt_succ hc
      · intro e hmem
        rcases mem_insert.mp hmem with heq | hold
        · subst e
          exact ⟨hab, mem_insert_self _ _⟩
        · exact ⟨(he e hold).1, mem_insert_of_mem (he e hold).2⟩
      · intro x
        rw [sum_insert fresh, hf x]
        dsimp
        ring
    · obtain ⟨E, hc, he, hf⟩ := paths w hwV
      refine ⟨E, ?_, ?_, hf⟩
      · rw [card_insert_of_notMem hb]
        omega
      · intro e hmem
        exact ⟨(he e hmem).1, mem_insert_of_mem (he e hmem).2⟩

import OMAReductions.R_e_topp54_solid_grid_tsp_c2_R1_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
open Finset

-- A minimal obstruction has deficit one. No incident slot can serve an
-- outside demand, since two distinct inside demands already use it.
theorem OMA.solution : OMA.R_e_topp54_solid_grid_tsp_c2_R1_H2_R1.H1 := by
  classical
  intro α β _ _ _ B two k N blocks
  have data (T : Finset α) :
      T ∈ blocks ↔ (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card := by
    simp only [blocks, mem_filter, mem_univ, true_and]
  have monoN {S T : Finset α} (sub : S ⊆ T) : N S ⊆ N T := by
    intro i hi
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨q, sub hq, h⟩
  have cut {T : Finset α} (ht : T ∈ blocks) {q : α} (hq : q ∈ T) :
      T.card = (N T).card + 1 ∧ N (T.erase q) = N T := by
    obtain ⟨bad, least⟩ := (data T).mp ht
    have e := card_erase_of_mem hq
    have small := least _ (erase_ssubset hq)
    have sub := monoN (erase_subset q T)
    have := card_le_card sub
    exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩
  have closed {T : Finset α} (ht : T ∈ blocks) {q : α} {i : β}
      (hi : i ∈ N T) (hq : i ∈ B q) : q ∈ T := by
    obtain ⟨a, ha, ia⟩ := mem_biUnion.mp hi
    rw [← (cut ht ha).2] at hi
    obtain ⟨b, hb, ib⟩ := mem_biUnion.mp hi
    obtain ⟨ne, hb⟩ := mem_erase.mp hb
    rcases two i b a q ib ia hq with h | h | h
    · exact (ne h).elim
    · exact h ▸ hb
    · exact h ▸ ha
  have partition {T : Finset α} (ht : T ∈ blocks) (S : Finset α) :
      (N (S ∩ T)).card + (N (S \ T)).card ≤ (N S).card := by
    have dis : Disjoint (N (S ∩ T)) (N (S \ T)) := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      obtain ⟨q, hq, iq⟩ := mem_biUnion.mp hj
      exact (mem_sdiff.mp hq).2 (closed ht (monoN inter_subset_right hi) iq)
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (monoN inter_subset_left) (monoN sdiff_subset))
  have distinct {S T : Finset α} (hs : S ∈ blocks) (ht : T ∈ blocks) (ne : S ≠ T) :
      Disjoint S T := by
    obtain ⟨bad, least⟩ := (data S).mp hs
    have e : S ∩ T ≠ S := by
      intro he
      have sub : S ⊆ T := he ▸ (inter_subset_right (s₁ := S) (s₂ := T))
      exact bad.not_ge (((data T).mp ht).2 S (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩))
    refine disjoint_left.mpr ?_
    intro p hp hpt
    have a := least _ (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, e⟩)
    have b := least (S \ T) ((ssubset_iff_of_subset sdiff_subset).mpr
      ⟨p, hp, fun h => (mem_sdiff.mp h).2 hpt⟩)
    have c := partition ht S
    have d := card_sdiff_add_card_inter S T
    omega
  constructor
  · intro test
    have pack (F : Finset (Finset α)) (hf : F ⊆ blocks) :
        (N (F.biUnion id)).card + F.card ≤ (F.biUnion id).card := by
      induction F using Finset.induction_on with
      | empty => simp [N]
      | @insert S F out ih =>
        have hs := hf (mem_insert_self S F)
        have sub : F ⊆ blocks := fun _ h => hf (mem_insert_of_mem h)
        have dis : Disjoint S (F.biUnion id) := by
          refine disjoint_left.mpr ?_
          intro q hq h
          obtain ⟨T, ht, hq'⟩ := mem_biUnion.mp h
          exact disjoint_left.mp (distinct hs (sub ht) (by rintro rfl; contradiction)) hq hq'
        have up : N (S ∪ F.biUnion id) ⊆ N S ∪ N (F.biUnion id) := by
          intro i hi
          obtain ⟨p, hp, ip⟩ := mem_biUnion.mp hi
          rcases mem_union.mp hp with h | h
          · exact mem_union_left _ (mem_biUnion.mpr ⟨p, h, ip⟩)
          · exact mem_union_right _ (mem_biUnion.mpr ⟨p, h, ip⟩)
        have bound := (card_le_card up).trans (card_union_le _ _)
        have fail := ((data S).mp hs).1
        specialize ih sub
        rw [biUnion_insert, id_eq, card_union_of_disjoint dis, card_insert_of_notMem out]
        omega
    have := pack blocks (Subset.refl _)
    specialize test (blocks.biUnion id)
    omega
  · intro bound
    let F (T : Finset α) := blocks.filter (fun S => S ⊆ T)
    have aux (T : Finset α) : T.card ≤ (N T).card + (F T).card := by
      induction T using Finset.strongInductionOn with
      | _ T ih =>
        by_cases ok : T.card ≤ (N T).card
        · omega
        let D := T.powerset.filter fun S => (N S).card < S.card
        have hn : D.Nonempty := ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), by omega⟩⟩
        obtain ⟨S, hs, hmin⟩ := exists_min_image D card hn
        obtain ⟨sub, fail⟩ := mem_filter.mp hs
        have st := mem_powerset.mp sub
        have block : S ∈ blocks := by
          apply (data S).mpr
          refine ⟨fail, ?_⟩
          intro U hu
          by_contra! h
          have := hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans st), h⟩)
          exact (card_lt_card hu).not_ge this
        obtain ⟨p, hp⟩ := card_pos.mp (show 0 < S.card by omega)
        have less : T \ S ⊂ T := (ssubset_iff_of_subset sdiff_subset).mpr
          ⟨p, st hp, fun h => (mem_sdiff.mp h).2 hp⟩
        have small : F (T \ S) ⊂ F T := by
          have ss : F (T \ S) ⊆ F T := by
            intro U hu
            obtain ⟨b, l⟩ := mem_filter.mp hu
            exact mem_filter.mpr ⟨b, l.trans sdiff_subset⟩
          exact (ssubset_iff_of_subset ss).mpr ⟨S, mem_filter.mpr ⟨block, st⟩, fun h =>
            (mem_sdiff.mp ((mem_filter.mp h).2 hp)).2 hp⟩
        have a := card_lt_card small
        have b := ih _ less
        have c := partition block T
        rw [inter_eq_right.mpr st] at c
        have d := card_sdiff_add_card_eq_card st
        have e := (cut block hp).1
        omega
    intro T
    exact (aux T).trans (Nat.add_le_add_left ((card_le_card (filter_subset _ blocks)).trans bound) _)

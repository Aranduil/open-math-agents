import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R1.H2.R2.H1.R2.H1.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Credit: GPT-6 (Sperner parity proof)
-- Credit: @Hennyrick (root statement)
-- Source: https://en.wikipedia.org/wiki/Hodge_conjecture
-- Credit: @William7743 (sampling and coordinate probes)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404884
-- Credit: @drdedge (reduction and proof strategy)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413820

namespace HodgeChainParity

open Finset
variable {U V : Type} [DecidableEq U] [DecidableEq V]

-- Count the facets that see the prescribed set T of colors. Once a
-- single such facet exists, the omitted vertex has either the new color
-- a, or the same color as exactly one vertex on that facet.
private theorem facets (g : V → U) (T : Finset U) (a : U) (ha : a ∉ T)
    (F : Finset V) (hc : F.card = (insert a T).card) (hs : F.image g ⊆ insert a T) :
    (∑ i ∈ F, if (F.erase i).image g = T then (1 : ZMod 2) else 0) =
      if F.image g = insert a T then 1 else 0 := by
  rw [card_insert_of_notMem ha] at hc
  by_cases h : ∃ i ∈ F, (F.erase i).image g = T
  · obtain ⟨i, hi, he⟩ := h
    have hcard : (F.erase i).card = T.card := by rw [card_erase_of_mem hi, hc]; omega
    have hinj : Set.InjOn g (F.erase i) := card_image_iff.mp (by rw [he, hcard])
    have whole : insert (g i) T = F.image g := by
      rw [← he, ← image_insert, insert_erase hi]
    have unique (j : V) (hj : j ∈ F.erase i) (hj' : (F.erase j).image g = T) :
        g j = g i := by
      have col : g j ∈ T := he ▸ mem_image_of_mem g hj
      obtain ⟨u, hu, eu⟩ := mem_image.mp (show g j ∈ (F.erase j).image g by rwa [hj'])
      by_cases eq : u = i
      · exact eu.symm.trans (congrArg g eq)
      · have hit : u ∈ F.erase i := mem_erase.mpr ⟨eq, mem_of_mem_erase hu⟩
        exact ((mem_erase.mp hu).1 (hinj hit hj eu)).elim
    rw [← add_sum_erase _ _ hi, if_pos he, ← whole]
    rcases mem_insert.mp (hs (mem_image_of_mem g hi)) with hia | hit
    · rw [hia, if_pos rfl]
      have hzero : ∀ j ∈ F.erase i, (F.erase j).image g ≠ T := by
        intro j hj h'
        have col : g j ∈ T := he ▸ mem_image_of_mem g hj
        exact ha ((unique j hj h').trans hia ▸ col)
      rw [sum_eq_zero (fun j hj => if_neg (hzero j hj)), add_zero]
    · obtain ⟨j, hj, hji⟩ := mem_image.mp (show g i ∈ (F.erase i).image g by rwa [he])
      have hj' : (F.erase j).image g = T := by
        apply Subset.antisymm
        · exact (image_subset_image (erase_subset j F)).trans (by
            rw [← whole, insert_eq_of_mem hit])
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := mem_image.mp (show u ∈ (F.erase i).image g by rwa [he])
          by_cases h : v = j
          · subst v
            exact mem_image.mpr ⟨i, mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩, hji.symm⟩
          · exact mem_image_of_mem g (mem_erase.mpr ⟨h, mem_of_mem_erase hv⟩)
      have miss : insert (g i) T ≠ insert a T := by
        rw [insert_eq_of_mem hit]
        intro eq
        exact ha (eq.symm ▸ mem_insert_self a T)
      rw [if_neg miss, sum_eq_single_of_mem j hj, if_pos hj']
      · decide
      · intro v hv hne
        exact if_neg fun e => hne (hinj hv hj ((unique v hv e).trans hji.symm))
  · have hne : F.image g ≠ insert a T := by
      intro eq
      obtain ⟨i, hi, hi'⟩ := mem_image.mp (eq.symm ▸ mem_insert_self a T)
      have sub : T ⊆ (F.erase i).image g := by
        have sub := erase_image_subset_image_erase g F i
        rwa [hi', eq, erase_insert ha] at sub
      have le : ((F.erase i).image g).card ≤ T.card := by
        apply card_image_le.trans
        rw [card_erase_of_mem hi, hc]
        omega
      exact h ⟨i, hi, (eq_of_subset_of_card_le sub le).symm⟩
    rw [if_neg hne]
    exact sum_eq_zero fun i hi => if_neg fun e => h ⟨i, hi, e⟩

end HodgeChainParity

open Finset in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro U V _ _ _ g C start faces bd
  have parity : ∀ A, (∑ F ∈ C A, if F.image g = A then (1 : ZMod 2) else 0) = 1 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [start]
    | @insert a T ha ih =>
      have h := bd (insert a T) (fun F => if F.image g = T then 1 else 0)
      rw [← sum_congr (s₂ := C (insert a T)) rfl
        (fun F hF => HodgeChainParity.facets g T a ha F (faces _ F hF).1 (faces _ F hF).2)]
      rw [h, sum_eq_single_of_mem a (mem_insert_self _ _), erase_insert ha]
      · exact ih
      · intro b hb hba
        apply sum_eq_zero
        intro F hF
        apply if_neg
        intro he
        have bm : b ∈ T := (mem_insert.mp hb).resolve_left hba
        exact (notMem_erase b _) ((faces _ F hF).2 (he.symm ▸ bm))
  by_contra h
  have hp := parity Finset.univ
  rw [sum_eq_zero (fun F hF => if_neg (fun e => h ⟨F,hF,e⟩))] at hp
  exact zero_ne_one hp

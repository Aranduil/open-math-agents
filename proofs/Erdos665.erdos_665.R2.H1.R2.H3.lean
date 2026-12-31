import OMAReductions.R_Erdos665_erdos_665_R2_H1_R2

-- Step Erdos665.erdos_665.R2.H1.R2.H3: hypothesis H3 of reduction Erdos665.erdos_665.R2.H1.R2
-- Credit: @Stewasev

open Finset

theorem OMA.solution : OMA.R_Erdos665_erdos_665_R2_H1_R2.H3 := by
  classical
  intro P L _ F K
  have hex : ∀ l : L, ∃ G : Finset P, G ⊆ F l ∧ G.card = (F l).card - K :=
    fun l => exists_subset_card_eq (Nat.sub_le (F l).card K)
  choose G hGsub hGcard using hex
  refine ⟨univ.biUnion G, ?_, ?_⟩
  · calc (univ.biUnion G).card
        ≤ ∑ l : L, (G l).card := card_biUnion_le
      _ = ∑ l : L, ((F l).card - K) := sum_congr rfl fun l _ => hGcard l
  · intro l
    have hsub : F l \ univ.biUnion G ⊆ F l \ G l :=
      sdiff_subset_sdiff Subset.rfl (subset_biUnion_of_mem G (mem_univ l))
    have hle : (F l \ univ.biUnion G).card ≤ (F l \ G l).card := card_le_card hsub
    have hsd : (F l \ G l).card = (F l).card - (G l).card := by rw [card_sdiff, inter_eq_left.mpr (hGsub l)]
    have hc := hGcard l
    omega

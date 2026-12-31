import OMAReductions.R_Erdos665_erdos_665_R2_H1_R2_H3_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8935e01a48755e0b5a19049c6d7611e3359204f5/reductions/Erdos665.erdos_665.R2.H1.R2.H3.R1.lean

theorem OMA.solution : OMA.R_Erdos665_erdos_665_R2_H1_R2_H3_R1.H1 := by
  classical
  intro P L _ F K _
  have pick : ∀ l : L, ∃ s ⊆ F l, s.card = (F l).card - K :=
    fun l => Finset.exists_subset_card_eq (Nat.sub_le (F l).card K)
  choose E hsub hcard using pick
  refine ⟨Finset.univ.biUnion E, ?_, ?_⟩
  · calc
      (Finset.univ.biUnion E).card ≤ ∑ l : L, (E l).card := Finset.card_biUnion_le
      _ = ∑ l : L, ((F l).card - K) := Finset.sum_congr rfl fun l _ => hcard l
  · intro l
    have h : E l ⊆ Finset.univ.biUnion E :=
      Finset.subset_biUnion_of_mem E (Finset.mem_univ l)
    calc
      (F l \ Finset.univ.biUnion E).card ≤ (F l \ E l).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (fun _ hx => hx) h)
      _ = (F l).card - ((F l).card - K) := by
        rw [Finset.card_sdiff_of_subset (hsub l), hcard l]
      _ ≤ K := by omega

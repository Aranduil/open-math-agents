import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro U W _ _ H R _ t hsupply S x hx hdeg ⟨f⟩
  let used : Finset W := (Finset.univ : Finset (↥(S.erase x : Set U))).image (fun u => f u)
  have hused_card : used.card < Fintype.card U := by
    calc
      used.card ≤ (Finset.univ : Finset (↥(S.erase x : Set U))).card := Finset.card_image_le
      _ = (S.erase x).card := by simp
      _ < S.card := Finset.card_erase_lt_of_mem hx
      _ ≤ Fintype.card U := Finset.card_le_univ S
  let nearSet : Finset (↥(S.erase x : Set U)) := Finset.univ.filter (fun u => H.Adj x u.1)
  let near : Finset W := nearSet.image (fun u => f u)
  have hnear_card : near.card ≤ t := by
    have hle : nearSet.card ≤ (S.filter (H.Adj x)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu
        simp only [nearSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp u.2).2, hu⟩)
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
    exact Finset.card_image_le.trans (hle.trans hdeg)
  obtain ⟨w, hw_used, hw_near⟩ := hsupply used near hused_card hnear_card
  let g : ↥(S : Set U) → W := fun u =>
    if hu : u.1 = x then w else f ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
  have hinj : Function.Injective g := by
    intro u v huv
    by_cases hu : u.1 = x <;> by_cases hv : v.1 = x
    · exact Subtype.ext (hu.trans hv.symm)
    · exfalso
      apply hw_used
      dsimp only [g] at huv
      rw [dif_pos hu, dif_neg hv] at huv
      rw [huv]
      exact Finset.mem_image.mpr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, Finset.mem_univ _, rfl⟩
    · exfalso
      apply hw_used
      dsimp only [g] at huv
      rw [dif_neg hu, dif_pos hv] at huv
      rw [← huv]
      exact Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, Finset.mem_univ _, rfl⟩
    · dsimp only [g] at huv
      rw [dif_neg hu, dif_neg hv] at huv
      have heq : (⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ : ↥(S.erase x : Set U)) =
          ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ := f.injective huv
      exact Subtype.ext (Subtype.mk.inj heq)
  refine ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  intro u v huv
  rw [SimpleGraph.compl_adj]
  refine ⟨hinj.ne huv.ne, ?_⟩
  by_cases hu : u.1 = x <;> by_cases hv : v.1 = x
  · exfalso
    exact huv.ne (Subtype.ext (hu.trans hv.symm))
  · dsimp only [g]
    rw [dif_pos hu, dif_neg hv]
    have hadj : H.Adj x v.1 := hu ▸ (show H.Adj u.1 v.1 from huv)
    have hmem : f ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ ∈ near :=
      Finset.mem_image.mpr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    exact fun h => hw_near _ hmem h.symm
  · dsimp only [g]
    rw [dif_neg hu, dif_pos hv]
    have hadj : H.Adj x u.1 := (hv ▸ (show H.Adj u.1 v.1 from huv)).symm
    have hmem : f ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ ∈ near :=
      Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    exact hw_near _ hmem
  · dsimp only [g]
    rw [dif_neg hu, dif_neg hv]
    have hadj : (H.induce (↑(S.erase x) : Set U)).Adj
        ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ := huv
    have hrc : Rᶜ.Adj (f ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩)
        (f ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩) := f.toHom.map_rel' hadj
    exact (SimpleGraph.compl_adj _ _ _).mp hrc |>.2

import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-! The size-two class contributes one extra large block to the total of
seven nonempty classes. The quad budget bounds the other cases by twelve
large blocks. -/

open Finset
open scoped Classical

open private I Triples csz cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.i3 suba2_lm_le_13 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.frame
  Circumstances.core Circumstances.labels Circumstances.nonemptyColors
  colorSize oneQuadThirteen from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

private def largeCount (D : Circumstances) := (Triples (Circumstances.M D)).card

private def quadCount (D : Circumstances) :=
  ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card

private lemma largeCount_ge (D : Circumstances) (h : colorSize D = 2) : 8 ≤ largeCount D := by
  let i := SubA2Frame.i3 (Circumstances.labels D)
  have hc : csz (Circumstances.c D) i = 2 := h
  have hs : ∑ i : I, csz (Circumstances.c D) i = largeCount D := by
    symm
    simpa only [largeCount, csz, cblk, card_attach] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _))
  have hrest : 6 ≤ ∑ j ∈ (univ : Finset I).erase i, csz (Circumstances.c D) j := by
    calc
      6 = ∑ _j ∈ (univ : Finset I).erase i, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Circumstances.nonemptyColors D j
  rw [← add_sum_erase _ _ (mem_univ i), hc] at hs
  omega

private def smallerCase (D : Circumstances) : Prop :=
  8 ≤ largeCount D ∧ largeCount D ≤ 12 ∧
    2 * largeCount D + 3 * quadCount D ≤ 30 ∧ quadCount D ≤ 4

private lemma smallerCase_of_counts (D : Circumstances) (hc : colorSize D = 2)
    (hn : ¬ oneQuadThirteen D) : smallerCase D := by
  have h := largeCount_ge D hc
  obtain ⟨hmax, hb, hzero⟩ := suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)
  change largeCount D ≤ 13 at hmax
  change 2 * largeCount D + 3 * quadCount D ≤ 30 at hb
  change quadCount D = 0 → largeCount D ≤ 12 at hzero
  change ¬ (quadCount D = 1 ∧ largeCount D = 13) at hn
  have hsmall : largeCount D ≤ 12 := by
    by_contra hlt
    have h13 : largeCount D = 13 := by omega
    have hpos : quadCount D ≠ 0 := fun hq => (Nat.not_le_of_gt (by omega : 12 < largeCount D)) (hzero hq)
    exact hn ⟨by omega, h13⟩
  exact ⟨h, hsmall, hb, by omega⟩

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D →
  largeCount D ≤ 9 → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D →
  10 ≤ largeCount D → quadCount D = 0 → False

def H3 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D →
  10 ≤ largeCount D → quadCount D = 1 → False

def H4 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D →
  10 ≤ largeCount D → 2 ≤ quadCount D → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 D hc hn
  have hs := smallerCase_of_counts D hc hn
  by_cases h9 : largeCount D ≤ 9
  · exact h1 D hc hs h9
  have h10 : 10 ≤ largeCount D := by omega
  by_cases h0 : quadCount D = 0
  · exact h2 D hc hs h10 h0
  by_cases hq : quadCount D = 1
  · exact h3 D hc hs h10 hq
  · exact h4 D hc hs h10 (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

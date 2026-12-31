import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-! The color containing the block at the distinguished vertex has at most
three large blocks. This removes the four-block class before the remaining
three-block cases are split by the number of quads. -/

open Finset
open scoped Classical

open private QuadFrame.maxSize QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private I Triples csz cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.i3 suba2_color_cover_card suba2_lm_le_13 suba2_bal_move from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.L Circumstances.c Circumstances.A
  Circumstances.labels Circumstances.proper Circumstances.valid Circumstances.frame Circumstances.core
  Circumstances.balanced Circumstances.nonemptyColors colorSize from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

private def color0 (D : Circumstances) : I := SubA2Frame.i3 (Circumstances.labels D)

private def quads (D : Circumstances) := (Triples (Circumstances.M D)).filter fun T => T.card = 4

private lemma singleHit (D : Circumstances) (i : I) (hi : i ≠ color0 D)
    (hi1 : csz (Circumstances.c D) i = 1) (hl : 4 ≤ colorSize D) :
    ∃ T : ↑(Triples (Circumstances.M D)), cblk (Circumstances.c D) i = {T} ∧ T.1 ∈ quads D := by
  obtain ⟨T, hT⟩ := card_eq_one.mp hi1
  have hTc : (Circumstances.c D) T = i := (mem_filter.mp (show T ∈ cblk (Circumstances.c D) i by rw [hT]; simp)).2
  have hmeet (U : ↑(Triples (Circumstances.M D))) (hU : U ∈ cblk (Circumstances.c D) (color0 D)) :
      (U.1 ∩ T.1).Nonempty := by
    by_contra hnone
    have hdisj : ∀ B ∈ cblk (Circumstances.c D) i, Disjoint U.1 B.1 := by
      intro B hB
      rw [hT, mem_singleton] at hB
      subst B
      simpa only [disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty] using hnone
    have hmove := suba2_bal_move (Circumstances.proper D) (Circumstances.balanced D) hi.symm (mem_filter.mp hU).2 hdisj
    change 4 ≤ csz (Circumstances.c D) (color0 D) at hl
    omega
  have h := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) (color0 D) (cblk (Circumstances.c D) (color0 D))
    (fun U hU => (mem_filter.mp hU).2) ∅ (by simp) T.1
  simp only [biUnion_empty, union_empty, sum_empty, add_zero] at h
  have hsub : (cblk (Circumstances.c D) (color0 D)).biUnion (fun U => U.1 ∩ T.1) ⊆ T.1 :=
    fun _ hv => by obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv; exact (mem_inter.mp hv).2
  have hsum : csz (Circumstances.c D) (color0 D) ≤ ∑ U ∈ cblk (Circumstances.c D) (color0 D), (U.1 ∩ T.1).card := by
    simpa [csz] using
      (sum_le_sum (s := cblk (Circumstances.c D) (color0 D))
        (f := fun _ => 1) (g := fun U => (U.1 ∩ T.1).card)
        (fun U hU => card_pos.mpr (hmeet U hU)))
  have hcard := card_le_card hsub
  rw [h] at hcard
  have hTm : T.1 ∈ (Circumstances.M D) := (mem_filter.mp T.2).1
  have hle := QuadFrame.maxSize (Circumstances.frame D) T.1 (QuadCore.subset (Circumstances.core D) hTm)
  change 4 ≤ csz (Circumstances.c D) (color0 D) at hl
  exact ⟨T, hT, mem_filter.mpr ⟨T.2, by omega⟩⟩

private lemma size_le_three (D : Circumstances) : colorSize D ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ colorSize D := by omega
  let i := color0 D
  let U : Finset I := univ.erase i
  let S := U.filter fun j => csz (Circumstances.c D) j = 1
  have hUi : i ∈ (univ : Finset I) := mem_univ _
  have hU : U.card = 6 := by simp [U]
  have hsum : ∑ j : I, csz (Circumstances.c D) j = (Triples (Circumstances.M D)).card := by
    have h := card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
      (t := (univ : Finset I)) (f := (Circumstances.c D)) (fun _ _ => mem_univ _)
    simpa only [card_attach, csz, cblk] using h.symm
  have hsumU : csz (Circumstances.c D) i + ∑ j ∈ U, csz (Circumstances.c D) j = (Triples (Circumstances.M D)).card := by
    rw [add_sum_erase _ _ hUi, hsum]
  have hS : S ⊆ U := filter_subset _ _
  have hsle : ∀ j ∈ U, 2 ≤ csz (Circumstances.c D) j + (if j ∈ S then 1 else 0) := by
    intro j hj
    have := (Circumstances.nonemptyColors D) j
    by_cases he : csz (Circumstances.c D) j = 1
    · simp [S, hj, he]
    · simp [S, he]; omega
  have hs := sum_le_sum hsle
  rw [sum_add_distrib] at hs
  have hcount : (∑ j ∈ U, (if j ∈ S then 1 else 0 : Nat)) = S.card := by
    rw [← sum_filter]
    rw [sum_const, smul_eq_mul, mul_one]
    congr 1
    ext j
    exact mem_filter.trans ⟨And.right, fun hj => ⟨hS hj, hj⟩⟩
  rw [hcount, sum_const, smul_eq_mul, hU] at hs
  have hsingle (j : S) := singleHit D j ((mem_erase.mp (mem_filter.mp j.2).1).1)
    (mem_filter.mp j.2).2 h4
  let f : S → ↑(Triples (Circumstances.M D)) := fun j => Classical.choose (hsingle j)
  have hf (j : S) : cblk (Circumstances.c D) j = {f j} ∧ (f j).1 ∈ quads D :=
    Classical.choose_spec (hsingle j)
  have hcolor (j : S) : (Circumstances.c D) (f j) = j := by
    apply (mem_filter.mp (show f j ∈ cblk (Circumstances.c D) j by rw [(hf j).1]; simp)).2
  let g : S → ↑(quads D) := fun j => ⟨(f j).1, (hf j).2⟩
  have hg : Function.Injective g := by
    intro y z h
    have hval : f y = f z := Subtype.ext (congrArg (fun q : ↑(quads D) => q.1) h)
    exact Subtype.ext (by rw [← hcolor y, hval, hcolor z])
  have hQ : S.card ≤ (quads D).card := by simpa using Fintype.card_le_of_injective g hg
  have hb := (suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)).2.1
  change 2 * (Triples (Circumstances.M D)).card + 3 * (quads D).card ≤ 30 at hb
  change 4 ≤ csz (Circumstances.c D) i at h4
  omega

def H1 : Prop := ∀ D : Circumstances, colorSize D = 3 → (quads D).card = 0 → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 3 → (quads D).card = 1 → False

def H3 : Prop := ∀ D : Circumstances, colorSize D = 3 → 2 ≤ (quads D).card → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 D h
  have hc : colorSize D = 3 := le_antisymm (size_le_three D) h
  by_cases h0 : (quads D).card = 0
  · exact h1 D hc h0
  by_cases hq : (quads D).card = 1
  · exact h2 D hc hq
  exact h3 D hc (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

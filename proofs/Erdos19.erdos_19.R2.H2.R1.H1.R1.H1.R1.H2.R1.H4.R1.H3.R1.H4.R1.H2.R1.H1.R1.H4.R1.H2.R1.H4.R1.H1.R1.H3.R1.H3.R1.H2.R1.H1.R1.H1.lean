import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-! Exclude the three-block distinguished color with zero quads. -/

section
/- Large-block shapes of the three free color classes in C00 H4. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9

open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Triples Pairs csz cblk remaining nb used pd td ac rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq SubA2Frame.hx_not
  suba2_used_x suba2_full_W012 suba2_full_Y suba2_color_used_card suba2_color_cover_card
  suba2_pair_deg_ge_14 suba2_sum_V_split suba2_sum_I_split suba2_f_pair_rdeg_ge5 suba2_swap_add_r5
  suba2_edge_cov uFOf SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.minimal Circumstances.coverage
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge Circumstances.nonemptyColors
  colorSize oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00NormalizeGeometry

private lemma proper_disjoint (D : Circumstances) {i : I}
    {P Q : ↑(Triples (Circumstances.M D))}
    (hp : P ∈ cblk (Circumstances.c D) i) (hq : Q ∈ cblk (Circumstances.c D) i)
    (hne : P ≠ Q) : Disjoint P.1 Q.1 := by
  rw [disjoint_iff_inter_eq_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact Circumstances.proper D P Q hne h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private lemma classUpper (D : Circumstances) {f : I} (hf : f ≠ SubA2Frame.i3 (Circumstances.labels D)) :
    csz (Circumstances.c D) f ≤ 3 := by
  let C := cblk (Circumstances.c D) f
  let U := (univ : Finset V).erase (Circumstances.x D)
  have hU : U.card = 11 := by simp [U]
  have hb := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) f C
    (fun T ht => (mem_filter.mp ht).2) ∅ (by simp) U
  simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hb
  have hle : (C.biUnion fun T => T.1 ∩ U).card ≤ 11 := by
    rw [← hU]
    apply card_le_card
    intro v hv
    obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hv).2
  rw [hb] at hle
  have hsum : 3 * csz (Circumstances.c D) f ≤ ∑ T ∈ C, (T.1 ∩ U).card := by
    calc
      _ = ∑ _T ∈ C, 3 := by simp [C, csz, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro T ht
        have hx := SubA2Frame.hx_not (Circumstances.labels D) f hf T ht
        have hsub : T.1 ⊆ U := fun v hv => mem_erase.mpr ⟨fun he => hx (he ▸ hv), mem_univ _⟩
        rw [inter_eq_left.mpr hsub]
        exact (mem_filter.mp T.2).2
  omega

end C00NormalizeGeometry
end

section
/- With eight large blocks, either two disjoint pairs of blocks or a
disjoint triple of blocks extends to a proper six-coloring. -/

open Finset
open scoped Classical
open private V B Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00EightColoring

private abbrev Large (D : Circumstances) := ↑(Triples (Circumstances.M D))

private theorem contradiction_of_partial (D : Circumstances)
    (P : Finset (Large D)) (n : Nat) (g : Large D → Fin n)
    (hcard : (Triples (Circumstances.M D)).card + n = P.card + 6)
    (hproper : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → g a = g b → Disjoint a.1 b.1) : False := by
  let R : Finset (Large D) := univ \ P
  have hP : P.card ≤ (Triples (Circumstances.M D)).card := by
    have h := card_le_card (subset_univ P)
    simpa using h
  have hR : R.card = (Triples (Circumstances.M D)).card - P.card := by
    rw [show R = univ \ P by rfl, card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_coe]
  have hsize : n + R.card = 6 := by omega
  let e : R ≃ Fin R.card := Finset.equivFinOfCardEq rfl
  let c : Paint (Circumstances.M D) 6 := fun block =>
    if hb : block ∈ P then ⟨(g block).val, by have := (g block).isLt; omega⟩
    else ⟨n + (e ⟨block, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val,
      by have := (e ⟨block, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).isLt; omega⟩
  apply Circumstances.noSix D
  refine ⟨c, ?_⟩
  intro a b hab hmeet hsame
  have hsame := congrArg Fin.val hsame
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · have he : (g a).val = (g b).val := by simpa [c, ha, hb] using hsame
    obtain ⟨v, hv⟩ := hmeet
    exact disjoint_left.mp (hproper a ha b hb hab (Fin.ext he)) (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · have he : (g a).val = n + (e ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val := by
      simpa [c, ha, hb] using hsame
    have := (g a).isLt
    omega
  · have he : n + (e ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩).val = (g b).val := by
      simpa [c, ha, hb] using hsame
    have := (g b).isLt
    omega
  · have he : (e ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩).val =
        (e ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val := by
      simpa [c, ha, hb] using hsame
    exact hab (congrArg Subtype.val (e.injective (Fin.ext he)))

end C00EightColoring
end

section
/- A seven-block intersection clique in the eight-block case omits Tx. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples td csz cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.c Circumstances.labels
  Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hx_not
  SubA2Frame.hTx_eq SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizeGeometry (proper_disjoint)

namespace C00EightCliques

private theorem linear (D : Circumstances) {a b : Large D} (hne : a ≠ b) :
    (a.1 ∩ b.1).card ≤ 1 :=
  QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp a.2).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp b.2).1)
    (fun he => hne (Subtype.ext he))

private theorem large_max (D : Circumstances) (T : Large D) : T.1.card ≤ 4 :=
  QuadFrame.maxSize (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)

private theorem same_point_capacity (D : Circumstances) {S : Finset (Large D)} {v : V}
    (hv : ∀ T ∈ S, v ∈ T.1) : 2 * S.card ≤ 11 := by
  let f (T : Large D) := T.1.erase v
  have hsep : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact (mem_erase.mp hwa).1 (card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩) _
      (mem_inter.mpr ⟨hv a ha, hv b hb⟩))
  have hsub : S.biUnion f ⊆ (univ : Finset V).erase v := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, mem_univ w⟩
  calc
    2 * S.card = ∑ _a ∈ S, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ S, (f a).card := sum_le_sum fun a ha => by
      have h3 := (mem_filter.mp a.2).2
      rw [show (f a).card = a.1.card - 1 by exact card_erase_of_mem (hv a ha)]
      omega
    _ = (S.biUnion f).card := (card_biUnion hsep).symm
    _ ≤ ((univ : Finset V).erase v).card := card_le_card hsub
    _ = 11 := by simp

private theorem opposite_capacity (D : Circumstances) {S : Finset (Large D)} (P : Large D)
    {u v : V} (huP : u ∈ P.1) (hvP : v ∉ P.1)
    (hsep : ∀ T ∈ S, u ∉ T.1 ∧ v ∈ T.1)
    (hmeet : ∀ T ∈ S, (P.1 ∩ T.1).Nonempty) : S.card ≤ P.1.card - 1 := by
  let f (T : Large D) := P.1 ∩ T.1
  have hdisj : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact hvP ((card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_inter.mp hwa).2, (mem_inter.mp hwb).2⟩) _
      (mem_inter.mpr ⟨(hsep a ha).2, (hsep b hb).2⟩)) ▸ (mem_inter.mp hwa).1)
  have hsub : S.biUnion f ⊆ P.1.erase u := by
    intro w hw
    obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨fun he => (hsep T hT).1 (he ▸ (mem_inter.mp hwT).2), (mem_inter.mp hwT).1⟩
  calc
    _ ≤ (S.biUnion f).card := card_le_card_biUnion hdisj hmeet
    _ ≤ (P.1.erase u).card := card_le_card hsub
    _ = _ := card_erase_of_mem huP

set_option maxHeartbeats 1100000 in
private theorem no_clique_through_Tx (D : Circumstances) (S : Finset (Large D))
    (hS : S.card = 6) (hTx : SubA2Frame.Tx (Circumstances.labels D) ∉ S)
    (havoidsX : ∀ T ∈ S, Circumstances.x D ∉ T.1)
    (hintersects : ∀ T ∈ S, ((SubA2Frame.Tx (Circumstances.labels D)).1 ∩ T.1).Nonempty)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 4) : False := by
  let L := Circumstances.labels D
  let u := SubA2Frame.w3 L
  let v := SubA2Frame.w4 L
  let A := S.filter fun T => u ∈ T.1
  let B' := S.filter fun T => v ∈ T.1
  have huTx : u ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; simp [u]
  have hvTx : v ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; simp [v]
  have hne : u ≠ v := SubA2Frame.hw34 L
  have hor (T : Large D) (ht : T ∈ S) : u ∈ T.1 ∨ v ∈ T.1 := by
    obtain ⟨p, hp⟩ := hintersects T ht
    have hmem := (mem_inter.mp hp).1
    rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with he | he | he
    · exact (havoidsX T ht (he ▸ (mem_inter.mp hp).2)).elim
    · change p = u at he
      exact Or.inl (he ▸ (mem_inter.mp hp).2)
    · change p = v at he
      exact Or.inr (he ▸ (mem_inter.mp hp).2)
  have hnotBoth (T : Large D) (ht : T ∈ S) (hu : u ∈ T.1) (hv : v ∈ T.1) : False := by
    have hd := linear D (show SubA2Frame.Tx L ≠ T from fun he => hTx (he.symm ▸ ht))
    exact hne (card_le_one.mp hd _ (mem_inter.mpr ⟨huTx, hu⟩) _ (mem_inter.mpr ⟨hvTx, hv⟩))
  have hA (T : Large D) (ht : T ∈ A) : u ∈ T.1 ∧ v ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, hnotBoth T (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩
  have hB (T : Large D) (ht : T ∈ B') : v ∈ T.1 ∧ u ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, fun hu => hnotBoth T (mem_filter.mp ht).1 hu (mem_filter.mp ht).2⟩
  have hcover : A ∪ B' = S := by
    ext T
    simp only [A, B', mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (hor T h).imp (And.intro h) (And.intro h)⟩
  have hDisj : Disjoint A B' := disjoint_left.mpr fun T ha hb => (hA T ha).2 (hB T hb).1
  have hsum : A.card + B'.card = 6 := by rw [← card_union_of_disjoint hDisj, hcover, hS]
  have hApos : A.Nonempty := by
    by_contra hn
    have hz : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have := same_point_capacity D (S := B') (fun T ht => (hB T ht).1)
    omega
  have hBpos : B'.Nonempty := by
    by_contra hn
    have hz : B'.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have := same_point_capacity D (S := A) (fun T ht => (hA T ht).1)
    omega
  have hA_cap (P : Large D) (hp : P ∈ B') : A.card ≤ P.1.card - 1 := by
    apply opposite_capacity D P (hB P hp).1 (hB P hp).2 (fun T ht => (hA T ht).symm)
    intro T ht
    exact hclique P (mem_filter.mp hp).1 T (mem_filter.mp ht).1
      (fun he => disjoint_left.mp hDisj ht (he ▸ hp))
  have hB_cap (P : Large D) (hp : P ∈ A) : B'.card ≤ P.1.card - 1 := by
    apply opposite_capacity D P (hA P hp).1 (hA P hp).2 (fun T ht => (hB T ht).symm)
    intro T ht
    exact hclique P (mem_filter.mp hp).1 T (mem_filter.mp ht).1
      (fun he => disjoint_left.mp hDisj hp (he.symm ▸ ht))
  obtain ⟨a, ha⟩ := hApos
  obtain ⟨b, hb⟩ := hBpos
  have hAC := hA_cap b hb
  have hBC := hB_cap a ha
  have hamax := large_max D a
  have hbmax := large_max D b
  have hAllQuad (T : Large D) (ht : T ∈ S) : T.1.card = 4 := by
    have hTmax := large_max D T
    have htu : T ∈ A ∪ B' := hcover.symm ▸ ht
    rcases mem_union.mp htu with h | h
    · have := hB_cap T h
      omega
    · have := hA_cap T h
      omega
  have hsub : S.image Subtype.val ⊆ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) := by
    intro T ht
    obtain ⟨U, hU, rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨U.2, hAllQuad U hU⟩
  have hle := (card_le_card hsub).trans hq
  rw [card_image_of_injective S Subtype.val_injective, hS] at hle
  omega

end C00EightCliques
end

section
/- A three-block color and six singleton colors force a clique through
Tx in the nine-block case. The clique requires six quads. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hx_not SubA2Frame.hTxc suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large contradiction_of_partial)
open C00EightCliques (no_clique_through_Tx)
open C00NormalizeGeometry (proper_disjoint)

namespace C00NineThreeClass

set_option maxHeartbeats 1100000 in
theorem no_nine_with_three_class (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 9)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 4) : False := by
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let C := cblk (Circumstances.c D) f
  let S := (univ : Finset (Large D)) \ C
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hS : S.card = 6 := by
    rw [show S = univ \ C by rfl, card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_coe, hm, hC]
  have hcard : ∑ i : I, csz (Circumstances.c D) i = 9 := by
    simpa only [csz, cblk, card_attach, hm] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hcolors : ∀ j : I, j ≠ f → csz (Circumstances.c D) j = 1 := by
    have hcf : csz (Circumstances.c D) f = 3 := hc
    rw [← add_sum_erase univ _ (mem_univ f), hcf] at hcard
    intro j hj
    let K := (univ : Finset I).erase f
    have hjK : j ∈ K := mem_erase.mpr ⟨hj, mem_univ _⟩
    have hK : (K.erase j).card = 5 := by
      rw [card_erase_of_mem hjK, show K = univ.erase f by rfl, card_erase_of_mem (mem_univ f)]
      simp
    have hmin : 5 ≤ ∑ k ∈ K.erase j, csz (Circumstances.c D) k := by
      calc
        5 = ∑ _k ∈ K.erase j, 1 := by rw [sum_const, smul_eq_mul, mul_one, hK]
        _ ≤ _ := sum_le_sum fun k _ => Circumstances.nonemptyColors D k
    change 3 + (∑ i ∈ K, csz (Circumstances.c D) i) = 9 at hcard
    rw [← add_sum_erase K _ hjK] at hcard
    have hp := Circumstances.nonemptyColors D j
    omega
  have hcol (T : Large D) (hT : T ∈ S) : Circumstances.c D T ≠ f := fun he =>
    (mem_sdiff.mp hT).2 (mem_filter.mpr ⟨mem_attach _ _, he⟩)
  have hCclique (a : Large D) (ha : a ∈ S) (b : Large D) (hb : b ∈ S) (hab : a ≠ b) :
      (a.1 ∩ b.1).Nonempty := by
    by_contra h
    have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    let R : Finset (Large D) := {a, b}
    let P := C ∪ R
    have hCR : Disjoint C R := by
      apply disjoint_left.mpr
      intro T ht hr
      simp only [R, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact (mem_sdiff.mp ha).2 ht
      · exact (mem_sdiff.mp hb).2 ht
    have hp : P.card = 5 := by rw [card_union_of_disjoint hCR, hC, show R.card = 2 by exact card_pair hab]
    let g : Large D → Fin 2 := fun T => if T ∈ C then 0 else 1
    apply contradiction_of_partial D P 2 g (by rw [hm, hp])
    intro U hU T hT hUT hcolor
    rcases mem_union.mp hU with hU | hU <;> rcases mem_union.mp hT with hT | hT
    · exact proper_disjoint D hU hT hUT
    · have hnot : T ∉ C := fun ht => disjoint_left.mp hCR ht hT
      simp [g, hU, hnot] at hcolor
    · have hnot : U ∉ C := fun hu => disjoint_left.mp hCR hu hU
      simp [g, hnot, hT] at hcolor
    · simp only [R, mem_insert, mem_singleton] at hU hT
      rcases hU with rfl | rfl <;> rcases hT with rfl | rfl <;>
        first | exact (hUT rfl).elim | exact hd | exact hd.symm
  apply no_clique_through_Tx D S hS (fun h => (mem_sdiff.mp h).2 hTx) ?_ ?_ hCclique hq
  · intro T hT
    exact SubA2Frame.hx_not L _ (hcol T hT) T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro T hT
    exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hcolors _ (hcol T hT)) hTx (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)

end C00NineThreeClass
end

section
/- Five singleton colors adjacent to the three blocks of one color
cannot form a clique when the entire family has at most three quads. -/

open Finset
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (same_point_capacity opposite_capacity linear large_max)

namespace C00FiveSingletons

set_option maxHeartbeats 1200000 in
private theorem no_two_by_three (D : Circumstances) (A B' : Finset (Large D))
    (hA : A.card = 2) (hB : B'.card = 3) {u v : V}
    (ha : ∀ P ∈ A, u ∈ P.1 ∧ v ∉ P.1) (hb : ∀ Q ∈ B', v ∈ Q.1 ∧ u ∉ Q.1)
    (hcross : ∀ P ∈ A, ∀ Q ∈ B', (P.1 ∩ Q.1).Nonempty)
    (U Z : Large D) (hUZ : Disjoint U.1 Z.1) (hvU : v ∉ U.1) (hvZ : v ∉ Z.1)
    (hmeet : ∀ T ∈ A ∪ B', T ≠ U ∧ T ≠ Z ∧ (T.1 ∩ U.1).Nonempty ∧ (T.1 ∩ Z.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 3) : False := by
  let W := U.1 ∪ Z.1
  have hvW : v ∉ W := fun h => (mem_union.mp h).elim hvU hvZ
  have hdisj : Disjoint A B' := disjoint_left.mpr fun T hTa hTb => (ha T hTa).2 (hb T hTb).1
  have hquads (T : Large D) (hT : T ∈ A) : T.1.card = 4 := by
    have cap := opposite_capacity D T (ha T hT).1 (ha T hT).2
      (fun S hS => (hb S hS).symm) (hcross T hT)
    have mx := large_max D T
    omega
  let Qs := B'.filter fun T => T.1.card = 4
  have hsub : (A ∪ Qs).image Subtype.val ⊆ (Triples (Circumstances.M D)).filter (fun T => T.card = 4) := by
    intro T hT
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hT
    rcases mem_union.mp hP with hp | hp
    · exact mem_filter.mpr ⟨P.2, hquads P hp⟩
    · exact mem_filter.mpr ⟨P.2, (mem_filter.mp hp).2⟩
  have hle := (card_le_card hsub).trans hq
  rw [card_image_of_injective _ Subtype.val_injective,
    card_union_of_disjoint (hdisj.mono_right (filter_subset _ _)), hA] at hle
  let Ts := B' \ Qs
  have hTs : 2 ≤ Ts.card := by
    rw [show Ts = B' \ Qs by rfl, card_sdiff_of_subset (filter_subset _ _), hB]
    omega
  have hTsize (T : Large D) (ht : T ∈ Ts) : T.1.card = 3 := by
    have h4 := large_max D T
    have h3 := (mem_filter.mp T.2).2
    have hn : T.1.card ≠ 4 := fun he => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, he⟩)
    omega
  obtain ⟨T₁, hT₁⟩ := card_pos.mp (by omega : 0 < Ts.card)
  have hT₂pos : 0 < (Ts.erase T₁).card := by rw [card_erase_of_mem hT₁]; omega
  obtain ⟨T₂, hT₂⟩ := card_pos.mp hT₂pos
  obtain ⟨hT₂₁, hT₂Ts⟩ := mem_erase.mp hT₂
  have h₁ : T₁ ∈ B' := (mem_sdiff.mp hT₁).1
  have h₂ : T₂ ∈ B' := (mem_sdiff.mp hT₂Ts).1
  have hpos : 0 < ((B'.erase T₁).erase T₂).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hT₂₁, h₂⟩), card_erase_of_mem h₁, hB] <;> decide
  obtain ⟨T₃, hT₃⟩ := card_pos.mp hpos
  have h₃ : T₃ ∈ B' := (mem_erase.mp (mem_erase.mp hT₃).2).2
  have h₃₁ : T₃ ≠ T₁ := (mem_erase.mp (mem_erase.mp hT₃).2).1
  have h₃₂ : T₃ ≠ T₂ := (mem_erase.mp hT₃).1
  have hWcap (T : Large D) (ht : T ∈ A ∪ B') : (T.1 ∩ W).card = 2 := by
    obtain ⟨hTU, hTZ, hUhit, hZhit⟩ := hmeet T ht
    have hUone := linear D hTU
    have hZone := linear D hTZ
    have hUp := card_pos.mpr hUhit
    have hZp := card_pos.mpr hZhit
    rw [show W = U.1 ∪ Z.1 by rfl, inter_union_distrib_left,
      card_union_of_disjoint (hUZ.mono inter_subset_right inter_subset_right)]
    omega
  have hTriple (T : Large D) (ht : T ∈ Ts) (p : V) (hp : p ∈ T.1) (hne : p ≠ v) : p ∈ W := by
    have hTB := (mem_sdiff.mp ht).1
    have hvT := (hb T hTB).1
    have hn : v ∉ T.1 ∩ W := fun he => hvW (mem_inter.mp he).2
    have heq : insert v (T.1 ∩ W) = T.1 := by
      apply eq_of_subset_of_card_le (insert_subset hvT inter_subset_left)
      rw [card_insert_of_notMem hn, hWcap T (mem_union_right _ hTB), hTsize T ht]
    rw [← heq, mem_insert] at hp
    exact (mem_inter.mp (hp.resolve_left hne)).2
  have houtside (P : Large D) (hp : P ∈ A) {w : V} (hwP : w ∈ P.1) (hwT : w ∈ T₃.1) : w ∉ W := by
    obtain ⟨s, hs⟩ := hcross P hp T₁ h₁
    obtain ⟨t, ht⟩ := hcross P hp T₂ h₂
    have hsv : s ≠ v := fun he => (ha P hp).2 (he ▸ (mem_inter.mp hs).1)
    have htv : t ≠ v := fun he => (ha P hp).2 (he ▸ (mem_inter.mp ht).1)
    have hsW := hTriple T₁ hT₁ s (mem_inter.mp hs).2 hsv
    have htW := hTriple T₂ hT₂Ts t (mem_inter.mp ht).2 htv
    have hst : s ≠ t := fun he => hsv (card_le_one.mp (linear D hT₂₁.symm) _
      (mem_inter.mpr ⟨(mem_inter.mp hs).2, he.symm ▸ (mem_inter.mp ht).2⟩) _
      (mem_inter.mpr ⟨(hb T₁ h₁).1, (hb T₂ h₂).1⟩))
    have htwo : ({s, t} : Finset V) = P.1 ∩ W := by
      apply eq_of_subset_of_card_le
        (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hs).1, hsW⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp ht).1, htW⟩)))
      rw [card_pair hst, hWcap P (mem_union_left _ hp)]
    intro hw
    have hwt : w ∈ ({s, t} : Finset V) := htwo.symm ▸ mem_inter.mpr ⟨hwP, hw⟩
    rw [mem_insert, mem_singleton] at hwt
    rcases hwt with rfl | rfl
    · exact hsv (card_le_one.mp (linear D h₃₁) _
        (mem_inter.mpr ⟨hwT, (mem_inter.mp hs).2⟩) _ (mem_inter.mpr ⟨(hb T₃ h₃).1, (hb T₁ h₁).1⟩))
    · exact htv (card_le_one.mp (linear D h₃₂) _
        (mem_inter.mpr ⟨hwT, (mem_inter.mp ht).2⟩) _ (mem_inter.mpr ⟨(hb T₃ h₃).1, (hb T₂ h₂).1⟩))
  obtain ⟨P, R, hPR, hAR⟩ := card_eq_two.mp hA
  have hp : P ∈ A := by rw [hAR]; simp
  have hr : R ∈ A := by rw [hAR]; simp
  obtain ⟨s, hs⟩ := hcross P hp T₃ h₃
  obtain ⟨t, ht⟩ := hcross R hr T₃ h₃
  have hsv : s ≠ v := fun he => (ha P hp).2 (he ▸ (mem_inter.mp hs).1)
  have htv : t ≠ v := fun he => (ha R hr).2 (he ▸ (mem_inter.mp ht).1)
  have hst : s ≠ t := by
    intro he
    have hsu := card_le_one.mp (linear D hPR) _
      (mem_inter.mpr ⟨(mem_inter.mp hs).1, he.symm ▸ (mem_inter.mp ht).1⟩) _
      (mem_inter.mpr ⟨(ha P hp).1, (ha R hr).1⟩)
    exact (hb T₃ h₃).2 (hsu ▸ (mem_inter.mp hs).2)
  have hsW := houtside P hp (mem_inter.mp hs).1 (mem_inter.mp hs).2
  have htW := houtside R hr (mem_inter.mp ht).1 (mem_inter.mp ht).2
  have hsub : insert s (insert t (insert v (T₃.1 ∩ W))) ⊆ T₃.1 :=
    insert_subset (mem_inter.mp hs).2 (insert_subset (mem_inter.mp ht).2
      (insert_subset (hb T₃ h₃).1 inter_subset_left))
  have hsz := card_le_card hsub
  have hmax := large_max D T₃
  have hvs : v ∉ T₃.1 ∩ W := fun he => hvW (mem_inter.mp he).2
  have hss : s ∉ T₃.1 ∩ W := fun he => hsW (mem_inter.mp he).2
  have hts : t ∉ T₃.1 ∩ W := fun he => htW (mem_inter.mp he).2
  rw [card_insert_of_notMem (by simp [hst, hsv, hss]),
    card_insert_of_notMem (by simp [htv, hts]),
    card_insert_of_notMem hvs, hWcap T₃ (mem_union_right _ h₃)] at hsz
  omega

set_option maxHeartbeats 1200000 in
theorem no_five_through_Tx (D : Circumstances) (S : Finset (Large D))
    (hS : S.card = 5) (hTx : SubA2Frame.Tx (Circumstances.labels D) ∉ S)
    (havoidsX : ∀ T ∈ S, Circumstances.x D ∉ T.1)
    (hintersects : ∀ T ∈ S, ((SubA2Frame.Tx (Circumstances.labels D)).1 ∩ T.1).Nonempty)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty)
    (U Z : Large D) (hUZ : Disjoint U.1 Z.1)
    (hUTx : Disjoint (SubA2Frame.Tx (Circumstances.labels D)).1 U.1)
    (hZTx : Disjoint (SubA2Frame.Tx (Circumstances.labels D)).1 Z.1)
    (hmeet : ∀ T ∈ S, T ≠ U ∧ T ≠ Z ∧ (T.1 ∩ U.1).Nonempty ∧ (T.1 ∩ Z.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 3) : False := by
  let L := Circumstances.labels D
  let Tx := SubA2Frame.Tx L
  let u := SubA2Frame.w3 L
  let v := SubA2Frame.w4 L
  let A := S.filter fun T => u ∈ T.1
  let B' := S.filter fun T => v ∈ T.1
  have huTx : u ∈ Tx.1 := by rw [SubA2Frame.hTx_eq L]; simp [u]
  have hvTx : v ∈ Tx.1 := by rw [SubA2Frame.hTx_eq L]; simp [v]
  have hne : u ≠ v := SubA2Frame.hw34 L
  have hor (T : Large D) (ht : T ∈ S) : u ∈ T.1 ∨ v ∈ T.1 := by
    obtain ⟨p, hp⟩ := hintersects T ht
    have hmem := (mem_inter.mp hp).1
    rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with he | he | he
    · exact (havoidsX T ht (he ▸ (mem_inter.mp hp).2)).elim
    · change p = u at he
      exact Or.inl (he ▸ (mem_inter.mp hp).2)
    · change p = v at he
      exact Or.inr (he ▸ (mem_inter.mp hp).2)
  have hnotBoth (T : Large D) (ht : T ∈ S) (hu : u ∈ T.1) (hv : v ∈ T.1) : False := by
    have hneTx : Tx ≠ T := by
      intro he
      apply hTx
      change Tx ∈ S
      rw [he]
      exact ht
    have hd := linear D hneTx
    exact hne (card_le_one.mp hd _ (mem_inter.mpr ⟨huTx, hu⟩) _ (mem_inter.mpr ⟨hvTx, hv⟩))
  have hA (T : Large D) (ht : T ∈ A) : u ∈ T.1 ∧ v ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, hnotBoth T (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩
  have hB (T : Large D) (ht : T ∈ B') : v ∈ T.1 ∧ u ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, fun hu => hnotBoth T (mem_filter.mp ht).1 hu (mem_filter.mp ht).2⟩
  have hcover : A ∪ B' = S := by
    ext T
    simp only [A, B', mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (hor T h).imp (And.intro h) (And.intro h)⟩
  have hDisj : Disjoint A B' := disjoint_left.mpr fun T ha hb => (hA T ha).2 (hB T hb).1
  have hsum : A.card + B'.card = 5 := by rw [← card_union_of_disjoint hDisj, hcover, hS]
  have hlimit (Z' : Finset (Large D)) (w : V) (hw : w ∈ Tx.1) (hZ' : Tx ∉ Z')
      (hZ'w : ∀ T ∈ Z', w ∈ T.1) : Z'.card ≤ 4 := by
    have hcap := same_point_capacity D (S := insert Tx Z') (v := w) (by
      intro T ht
      rcases mem_insert.mp ht with rfl | he
      · exact hw
      · exact hZ'w T he)
    rw [card_insert_of_notMem hZ'] at hcap
    omega
  have hlimA := hlimit A u huTx (fun he => hTx (mem_filter.mp he).1) (fun T ht => (hA T ht).1)
  have hlimB := hlimit B' v hvTx (fun he => hTx (mem_filter.mp he).1) (fun T ht => (hB T ht).1)
  have hApos : A.Nonempty := card_pos.mp (by omega)
  have hBpos : B'.Nonempty := card_pos.mp (by omega)
  have hcross (P : Large D) (hp : P ∈ A) (Q : Large D) (hq' : Q ∈ B') : (P.1 ∩ Q.1).Nonempty :=
    hclique P (mem_filter.mp hp).1 Q (mem_filter.mp hq').1
      (fun he => disjoint_left.mp hDisj hp (he.symm ▸ hq'))
  obtain ⟨a, ha⟩ := hApos
  obtain ⟨b, hb⟩ := hBpos
  have hA_cap := opposite_capacity D b (hB b hb).1 (hB b hb).2
    (fun T ht => (hA T ht).symm) (fun T ht => by simpa [inter_comm] using hcross T ht b hb)
  have hB_cap := opposite_capacity D a (hA a ha).1 (hA a ha).2
    (fun T ht => (hB T ht).symm) (hcross a ha)
  have ha4 := large_max D a
  have hb4 := large_max D b
  by_cases h2 : A.card = 2
  · exact no_two_by_three D A B' h2 (by omega) hA hB hcross U Z hUZ
      (disjoint_left.mp hUTx hvTx) (disjoint_left.mp hZTx hvTx) (by rw [hcover]; exact hmeet) hq
  · exact no_two_by_three D B' A (by omega) (by omega) hB hA
      (fun P hP Q hQ => by simpa [inter_comm] using hcross Q hQ P hP) U Z hUZ
      (disjoint_left.mp hUTx huTx) (disjoint_left.mp hZTx huTx)
      (by rw [union_comm, hcover]; exact hmeet) hq

end C00FiveSingletons
end

section
/- With ten large blocks a three-block color leaves one two-block
color and five singleton colors. Merging any disjoint singletons would
give six colors, so the singleton blocks meet pairwise. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hx_not SubA2Frame.hTxc suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large contradiction_of_partial)
open C00NormalizeGeometry (proper_disjoint)

namespace C00TenThreeClass

set_option maxHeartbeats 1000000 in
private theorem class_sizes (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 10) :
    let f := SubA2Frame.i3 (Circumstances.labels D)
    ∃ g : I, g ≠ f ∧ csz (Circumstances.c D) g = 2 ∧
      ∀ j : I, j ≠ f → j ≠ g → csz (Circumstances.c D) j = 1 := by
  intro f
  let R := (univ : Finset I).erase f
  have hR : R.card = 6 := by simp [R]
  have hcard : ∑ i : I, csz (Circumstances.c D) i = 10 := by
    simpa only [csz, cblk, card_attach, hm] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), show csz (Circumstances.c D) f = 3 from hc] at hcard
  change 3 + (∑ i ∈ R, csz (Circumstances.c D) i) = 10 at hcard
  have hsome : ∃ g ∈ R, 2 ≤ csz (Circumstances.c D) g := by
    by_contra hn
    have h1 (g) (hg : g ∈ R) : csz (Circumstances.c D) g = 1 := by
      have hl := Circumstances.nonemptyColors D g
      have hu : ¬ 2 ≤ csz (Circumstances.c D) g := fun he => hn ⟨g, hg, he⟩
      omega
    have he : ∑ i ∈ R, csz (Circumstances.c D) i = 6 := by
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, hR]
    omega
  obtain ⟨g, hg, hg2⟩ := hsome
  let K := R.erase g
  have hK : K.card = 5 := by rw [show K = R.erase g by rfl, card_erase_of_mem hg, hR]
  have hmin : 5 ≤ ∑ k ∈ K, csz (Circumstances.c D) k := by
    calc
      5 = ∑ _k ∈ K, 1 := by rw [sum_const, smul_eq_mul, mul_one, hK]
      _ ≤ _ := sum_le_sum fun k _ => Circumstances.nonemptyColors D k
  rw [← add_sum_erase R _ hg] at hcard
  change 3 + (csz (Circumstances.c D) g + ∑ k ∈ K, csz (Circumstances.c D) k) = 10 at hcard
  refine ⟨g, (mem_erase.mp hg).1, by omega, ?_⟩
  intro j hjf hjg
  have hj : j ∈ K := mem_erase.mpr ⟨hjg, mem_erase.mpr ⟨hjf, mem_univ _⟩⟩
  have hrest : 4 ≤ ∑ k ∈ K.erase j, csz (Circumstances.c D) k := by
    calc
      4 = ∑ _k ∈ K.erase j, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hj, hK]
      _ ≤ _ := sum_le_sum fun k _ => Circumstances.nonemptyColors D k
  rw [← add_sum_erase K _ hj] at hcard
  have := Circumstances.nonemptyColors D j
  omega

set_option maxHeartbeats 1600000 in
theorem no_ten_with_three_class (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 10)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 3) : False := by
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let C := cblk (Circumstances.c D) f
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  obtain ⟨g, hgf, hg, hsingle⟩ := class_sizes D hc hm
  let E := cblk (Circumstances.c D) g
  let S := (univ : Finset (Large D)) \ (C ∪ E)
  have hE : E.card = 2 := hg
  have hCE : Disjoint C E := disjoint_left.mpr fun T hTC hTE =>
    hgf ((mem_filter.mp hTE).2.symm.trans (mem_filter.mp hTC).2)
  have hS : S.card = 5 := by
    rw [show S = univ \ (C ∪ E) by rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_coe, hm, card_union_of_disjoint hCE, hC, hE]
  have hcol (T : Large D) (hT : T ∈ S) : Circumstances.c D T ≠ f ∧ Circumstances.c D T ≠ g := by
    constructor
    · exact fun he => (mem_sdiff.mp hT).2 (mem_union_left E (mem_filter.mpr ⟨mem_attach _ _, he⟩))
    · exact fun he => (mem_sdiff.mp hT).2 (mem_union_right C (mem_filter.mpr ⟨mem_attach _ _, he⟩))
  have hsize (T : Large D) (hT : T ∈ S) : csz (Circumstances.c D) (Circumstances.c D T) = 1 :=
    hsingle _ (hcol T hT).1 (hcol T hT).2
  have meet (A : Large D) (ha : A ∈ C) (T : Large D) (ht : T ∈ S) : (A.1 ∩ T.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hsize T ht) ha (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  have hclique (a : Large D) (ha : a ∈ S) (b : Large D) (hb : b ∈ S) (hab : a ≠ b) :
      (a.1 ∩ b.1).Nonempty := by
    by_contra h
    have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    let R : Finset (Large D) := {a, b}
    let P := (C ∪ E) ∪ R
    have hCR : Disjoint (C ∪ E) R := by
      apply disjoint_left.mpr
      intro T ht hr
      simp only [R, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact (mem_sdiff.mp ha).2 ht
      · exact (mem_sdiff.mp hb).2 ht
    have hp : P.card = 7 := by
      rw [card_union_of_disjoint hCR, card_union_of_disjoint hCE, hC, hE, show R.card = 2 by exact card_pair hab]
    let paint : Large D → Fin 3 := fun T => if T ∈ C then 0 else if T ∈ E then 1 else 2
    apply contradiction_of_partial D P 3 paint (by rw [hm, hp])
    have notC {T : Large D} (ht : T ∈ R) : T ∉ C := fun he => disjoint_left.mp hCR (mem_union_left E he) ht
    have notE {T : Large D} (ht : T ∈ R) : T ∉ E := fun he => disjoint_left.mp hCR (mem_union_right C he) ht
    have eNotC {T : Large D} (ht : T ∈ E) : T ∉ C :=
      fun he => disjoint_left.mp hCE he ht
    intro U hU T hT hUT hpaint
    have hU' : U ∈ C ∨ U ∈ E ∨ U ∈ R := by simpa only [P, mem_union, or_assoc] using hU
    have hT' : T ∈ C ∨ T ∈ E ∨ T ∈ R := by simpa only [P, mem_union, or_assoc] using hT
    rcases hU' with hU | hU | hU <;> rcases hT' with hT | hT | hT
    · exact proper_disjoint D hU hT hUT
    · simp [paint, hU, hT, eNotC hT] at hpaint
    · simp [paint, hU, notC hT, notE hT] at hpaint
    · simp [paint, hU, hT, eNotC hU] at hpaint
    · exact proper_disjoint D hU hT hUT
    · simp [paint, hU, eNotC hU, notC hT, notE hT] at hpaint
    · simp [paint, hT, notC hU, notE hU] at hpaint
    · simp [paint, hT, eNotC hT, notC hU, notE hU] at hpaint
    · simp only [R, mem_insert, mem_singleton] at hU hT
      rcases hU with rfl | rfl <;> rcases hT with rfl | rfl <;>
        first | exact (hUT rfl).elim | exact hd | exact hd.symm
  have htwo : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, hC]
  obtain ⟨U, Z, hUZ, he⟩ := card_eq_two.mp htwo
  have huE : U ∈ C.erase Tx := by rw [he]; simp
  have hzE : Z ∈ C.erase Tx := by rw [he]; simp
  obtain ⟨huTx, huC⟩ := mem_erase.mp huE
  obtain ⟨hzTx, hzC⟩ := mem_erase.mp hzE
  refine C00FiveSingletons.no_five_through_Tx D S hS
    (fun h => (mem_sdiff.mp h).2 (mem_union_left E hTx)) ?_ (meet Tx hTx) hclique U Z
    (proper_disjoint D huC hzC hUZ) (proper_disjoint D hTx huC huTx.symm)
    (proper_disjoint D hTx hzC hzTx.symm) ?_ hq
  · intro T hT
    exact SubA2Frame.hx_not L _ (hcol T hT).1 T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro T hT
    exact ⟨fun he => (mem_sdiff.mp hT).2 (mem_union_left E (he.symm ▸ huC)),
      fun he => (mem_sdiff.mp hT).2 (mem_union_left E (he.symm ▸ hzC)),
      by simpa only [inter_comm] using meet U huC T hT,
      by simpa only [inter_comm] using meet Z hzC T hT⟩

end C00TenThreeClass
end


section
/- Remove a two-block color by assigning its blocks to two distinct
singleton colors when each new pair is disjoint. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)

namespace C00DoubleIntoSingletons

private theorem singleton_unique (D : Circumstances) (s : Large D)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1) :
    ∀ t : Large D, Circumstances.c D t = Circumstances.c D s → t = s := by
  let C := cblk (Circumstances.c D) (Circumstances.c D s)
  have hsC : s ∈ C := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hC : C = {s} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hsC) (by rw [card_singleton]; exact hs.le)
  intro t ht
  have htC : t ∈ C := mem_filter.mpr ⟨mem_attach _ _, ht⟩
  rw [hC, mem_singleton] at htC
  exact htC

private theorem disjoint_contradiction {D : Circumstances} {u v : Large D}
    (h : Disjoint u.1 v.1) (hm : (u.1 ∩ v.1).Nonempty) : False := by
  obtain ⟨p, hp⟩ := hm
  exact disjoint_left.mp h (mem_inter.mp hp).1 (mem_inter.mp hp).2

set_option maxHeartbeats 650000 in
theorem merge_singletons (D : Circumstances) (a b : Large D) (hab : a ≠ b)
    (ha : csz (Circumstances.c D) (Circumstances.c D a) = 1)
    (hb : csz (Circumstances.c D) (Circumstances.c D b) = 1)
    (hd : Disjoint a.1 b.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c b else c u
  have hc : c b ≠ c a := fun h => hab (singleton_unique D a ha b h).symm
  have hp : Proper p := by
    intro u v huv hmeet he
    by_cases h : u = a
    · subst u
      have hcol : c v = c b := by simpa [p, huv.symm] using he.symm
      have hv := singleton_unique D b hb v hcol
      exact disjoint_contradiction hd (hv ▸ hmeet)
    by_cases hv : v = a
    · subst v
      have hcol : c u = c b := by simpa [p, h] using he
      have hu := singleton_unique D b hb u hcol
      exact disjoint_contradiction hd.symm (hu ▸ hmeet)
    exact Circumstances.proper D u v huv hmeet (by simpa [p, h, hv] using he)
  have havoid (u : Large D) : p u ≠ c a := by
    by_cases h : u = a
    · simpa [p, h] using hc
    · simpa [p, h] using (fun he => h (singleton_unique D a ha u he) : c u ≠ c a)
  have hpos := csz_pos_of_no6 hp (Circumstances.noSix D) (c a)
  have he : cblk p (c a) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun u hu => havoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p (c a)).card at hpos
  rw [he, card_empty] at hpos
  omega

set_option maxHeartbeats 850000 in
theorem contradiction (D : Circumstances) (g : I) (a b s t : Large D)
    (hab : a ≠ b) (hst : s ≠ t) (hg : cblk (Circumstances.c D) g = {a, b})
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (ht : csz (Circumstances.c D) (Circumstances.c D t) = 1)
    (has : Disjoint a.1 s.1) (hbt : Disjoint b.1 t.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c s else if u = b then c t else c u
  have hsize : csz c g = 2 := by change (cblk c g).card = 2; rw [hg, card_pair hab]
  have hsg : c s ≠ g := fun he => by
    have hn : csz c (c s) = 1 := hs
    rw [he] at hn
    omega
  have htg : c t ≠ g := fun he => by
    have hn : csz c (c t) = 1 := ht
    rw [he] at hn
    omega
  have hcols : c s ≠ c t := fun he => hst (singleton_unique D t ht s he)
  have hp_a : p a = c s := by simp [p]
  have hp_b : p b = c t := by simp [p, hab.symm]
  have hp_other {u : Large D} (hua : u ≠ a) (hub : u ≠ b) : p u = c u := by simp [p, hua, hub]
  have hproper : Proper p := by
    intro u v huv hmeet he
    by_cases hua : u = a
    · subst u
      have hva : v ≠ a := huv.symm
      by_cases hvb : v = b
      · exact hcols (by simpa [hvb, hp_a, hp_b] using he)
      · rw [hp_a, hp_other hva hvb] at he
        have eq := singleton_unique D s hs v he.symm
        exact disjoint_contradiction has (eq ▸ hmeet)
    by_cases hub : u = b
    · subst u
      have hvb : v ≠ b := huv.symm
      by_cases hva : v = a
      · exact hcols (by simpa [hva, hp_a, hp_b] using he.symm)
      · rw [hp_b, hp_other hva hvb] at he
        have eq := singleton_unique D t ht v he.symm
        exact disjoint_contradiction hbt (eq ▸ hmeet)
    by_cases hva : v = a
    · subst v
      rw [hp_other hua hub, hp_a] at he
      have eq := singleton_unique D s hs u he
      exact disjoint_contradiction has.symm (eq ▸ hmeet)
    by_cases hvb : v = b
    · subst v
      rw [hp_other hua hub, hp_b] at he
      have eq := singleton_unique D t ht u he
      exact disjoint_contradiction hbt.symm (eq ▸ hmeet)
    rw [hp_other hua hub, hp_other hva hvb] at he
    exact Circumstances.proper D u v huv hmeet he
  have havoid (u : Large D) : p u ≠ g := by
    by_cases hua : u = a
    · rwa [hua, hp_a]
    by_cases hub : u = b
    · rwa [hub, hp_b]
    rw [hp_other hua hub]
    intro he
    have hu : u ∈ cblk c g := mem_filter.mpr ⟨mem_attach _ _, he⟩
    rw [hg, mem_insert, mem_singleton] at hu
    exact hu.elim hua hub
  have hpos := csz_pos_of_no6 hproper (Circumstances.noSix D) g
  have he : cblk p g = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => havoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p g).card at hpos
  rw [he, card_empty] at hpos
  omega

end C00DoubleIntoSingletons
end

section
/- A four-singleton configuration admits a six-coloring if every
outside block meets its core in at most one point and at most one
singleton point lies outside the core. -/

open Finset
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)

namespace C00FourSingletonCore

private def hits {D : Circumstances} (S : Finset (Large D)) (P : Finset V) :
    Finset (Large D) :=
  S.filter fun T => (T.1 ∩ P).Nonempty

private theorem hits_mono {D : Circumstances} (S : Finset (Large D)) {P Q : Finset V}
    (h : P ⊆ Q) : hits S P ⊆ hits S Q :=
  fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,
    (mem_filter.mp ht).2.mono (inter_subset_inter_left h)⟩

private theorem hits_union {D : Circumstances} (S : Finset (Large D)) (P Q : Finset V) :
    hits S (P ∪ Q) = hits S P ∪ hits S Q := by
  ext T
  simp only [hits, mem_filter, mem_union, inter_union_distrib_left, union_nonempty]
  tauto

private theorem hits_at_most_one_point {D : Circumstances} (S : Finset (Large D))
    (P : Finset V) (hP : P.card ≤ 1) {k : Nat}
    (h : ∀ v ∈ P, (hits S {v}).card ≤ k) : (hits S P).card ≤ k := by
  by_cases hp : P.Nonempty
  · obtain ⟨v, hv⟩ := hp
    have he : {v} = P := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa)
    rw [← he]
    exact h v hv
  · simp [hits, not_nonempty_iff_eq_empty.mp hp]

private theorem half_core_hits {D : Circumstances} (S : Finset (Large D))
    (W P : Finset V) (hP : (P ∩ W).card ≤ 1)
    (hvertex : ∀ v ∈ W, (hits S {v}).card ≤ 2)
    (hextra : (hits S (P \ W)).card ≤ 1) :
    (hits S P).card ≤ 3 := by
  have hcore := hits_at_most_one_point S (P ∩ W) hP
    (fun v hv => hvertex v (mem_inter.mp hv).2)
  have he : (P ∩ W) ∪ (P \ W) = P := by
    ext v
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  have hb := card_union_le (hits S (P ∩ W)) (hits S (P \ W))
  rw [← hits_union, he] at hb
  omega

set_option maxHeartbeats 1000000 in
theorem contradiction (D : Circumstances) (S : Finset (Large D)) (W : Finset V)
    (g : I) (a b : Large D) (hab : a ≠ b)
    (hg : cblk (Circumstances.c D) g = {a, b})
    (hS : S.card = 4)
    (hsingle : ∀ s ∈ S, csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hvertex : ∀ v ∈ W, (hits S {v}).card ≤ 2)
    (hext : (hits S (univ \ W)).card ≤ 1)
    (hextPoints : (S.biUnion fun T => T.1 \ W).card ≤ 1)
    (ha : (a.1 ∩ W).card ≤ 1) (hb : (b.1 ∩ W).card ≤ 1)
    (hd : Disjoint a.1 b.1) : False := by
  let U := S \ hits S a.1
  let Z := S \ hits S b.1
  have heA : (hits S (a.1 \ W)).card ≤ 1 :=
    (card_le_card (hits_mono S (fun _ h =>
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩))).trans hext
  have heB : (hits S (b.1 \ W)).card ≤ 1 :=
    (card_le_card (hits_mono S (fun _ h =>
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩))).trans hext
  have hA := half_core_hits S W a.1 ha hvertex heA
  have hB := half_core_hits S W b.1 hb hvertex heB
  have hsubset (P : Finset V) : hits S P ⊆ S := filter_subset _ _
  have hU : U.card = 4 - (hits S a.1).card := by rw [show U = S \ hits S a.1 by rfl, card_sdiff_of_subset (hsubset _), hS]
  have hZ : Z.card = 4 - (hits S b.1).card := by rw [show Z = S \ hits S b.1 by rfl, card_sdiff_of_subset (hsubset _), hS]
  have hcovered (P : Finset V) {v : V} (h : ∃ T ∈ hits S (P \ W), v ∈ T.1 ∩ (P \ W)) :
      v ∈ S.biUnion (fun T => T.1 \ W) := by
    obtain ⟨T, hT, hv⟩ := h
    exact mem_biUnion.mpr ⟨T, (mem_filter.mp hT).1,
      mem_sdiff.mpr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp (mem_inter.mp hv).2).2⟩⟩
  have clean : hits S (a.1 \ W) = ∅ ∨ hits S (b.1 \ W) = ∅ := by
    by_contra! hn
    obtain ⟨T, hT⟩ := hn.1
    obtain ⟨R, hR⟩ := hn.2
    obtain ⟨u, hu⟩ := (mem_filter.mp hT).2
    obtain ⟨v, hv⟩ := (mem_filter.mp hR).2
    have he := card_le_one.mp hextPoints _ (hcovered a.1 ⟨T, hT, hu⟩)
      _ (hcovered b.1 ⟨R, hR, hv⟩)
    exact disjoint_left.mp hd (mem_sdiff.mp (mem_inter.mp hu).2).1
      (he.symm ▸ (mem_sdiff.mp (mem_inter.mp hv).2).1)
  have hclean (P : Finset V) (hP : (P ∩ W).card ≤ 1) (h : hits S (P \ W) = ∅) :
      (hits S P).card ≤ 2 := by
    have hsub : P = (P ∩ W) ∪ (P \ W) := by
      ext v
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
    have he : hits S P = hits S (P ∩ W) := by
      rw [← union_empty (hits S (P ∩ W)), ← h, ← hits_union, ← hsub]
    rw [he]
    exact hits_at_most_one_point S (P ∩ W) hP (fun v hv => hvertex v (mem_inter.mp hv).2)
  have hbetter : 2 ≤ U.card ∨ 2 ≤ Z.card := by
    rcases clean with h | h
    · have := hclean a.1 ha h
      exact Or.inl (by omega)
    · have := hclean b.1 hb h
      exact Or.inr (by omega)
  have pick (P Q : Finset (Large D)) (hP : P.Nonempty) (hQ : 2 ≤ Q.card) :
      ∃ p ∈ P, ∃ q ∈ Q, p ≠ q := by
    obtain ⟨p, hp⟩ := hP
    have he : (Q.erase p).Nonempty := card_pos.mp (by
      by_cases h : p ∈ Q
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega)
    obtain ⟨q, hq⟩ := he
    exact ⟨p, hp, q, (mem_erase.mp hq).2, (mem_erase.mp hq).1.symm⟩
  have hex : ∃ s ∈ U, ∃ t ∈ Z, s ≠ t := by
    rcases hbetter with h | h
    · obtain ⟨t, ht, s, hs, hts⟩ := pick Z U (card_pos.mp (by omega)) h
      exact ⟨s, hs, t, ht, hts.symm⟩
    · exact pick U Z (card_pos.mp (by omega)) h
  obtain ⟨s, hs, t, ht, hst⟩ := hex
  have hdisj (P : Finset V) (T : Large D) (h : T ∈ S \ hits S P) :
      Disjoint P T.1 := by
    apply disjoint_left.mpr
    intro v hvP hvT
    exact (mem_sdiff.mp h).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp h).1, ⟨v, mem_inter.mpr ⟨hvT, hvP⟩⟩⟩)
  exact C00DoubleIntoSingletons.contradiction D g a b s t hab hst hg
    (hsingle s (mem_sdiff.mp hs).1) (hsingle t (mem_sdiff.mp ht).1)
    (hdisj a.1 s hs) (hdisj b.1 t ht)

end C00FourSingletonCore
end

section
/- When four singleton blocks meet pairwise inside three disjoint
blocks, the intersection points are either all in one row or form a
pairing in each of the three rows. -/

namespace C00FourSingletonRows

open Finset
open scoped Classical
open private V I Triples csz cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00EightCliques (linear large_max)
open C00FourSingletonCore (hits)

private def Triangle (a b c : Fin 3) : Prop :=
  (a = b → a = c) ∧ (a = c → a = b) ∧ (b = c → a = b)

private instance (a b c : Fin 3) : Decidable (Triangle a b c) := by
  unfold Triangle
  infer_instance

private def Monochromatic (ab ac ad bc bd cd : Fin 3) : Prop :=
  ab = ac ∧ ab = ad ∧ ab = bc ∧ ab = bd ∧ ab = cd

private instance (ab ac ad bc bd cd : Fin 3) :
    Decidable (Monochromatic ab ac ad bc bd cd) := by
  unfold Monochromatic
  infer_instance

private def Pairing (ab ac ad bc bd cd : Fin 3) : Prop :=
  ab = cd ∧ ac = bd ∧ ad = bc ∧ ab ≠ ac ∧ ab ≠ ad ∧ ac ≠ ad

private instance (ab ac ad bc bd cd : Fin 3) :
    Decidable (Pairing ab ac ad bc bd cd) := by
  unfold Pairing
  infer_instance

set_option maxRecDepth 4096 in
private theorem classify :
    ∀ ab ac ad bc bd cd : Fin 3,
      Triangle ab ac bc → Triangle ab ad bd → Triangle ac ad cd →
      Triangle bc bd cd → Monochromatic ab ac ad bc bd cd ∨ Pairing ab ac ad bc bd cd := by
  decide +kernel

private theorem not_two_quads (D : Circumstances) {P Q : Large D} (hPQ : P ≠ Q)
    (hP : P.1.card = 4) (hQ : Q.1.card = 4)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1) : False := by
  have hs : ({P.1, Q.1} : Finset (Finset V)) ⊆
      (Triples (Circumstances.M D)).filter (fun T => T.card = 4) :=
    insert_subset (mem_filter.mpr ⟨P.2, hP⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨Q.2, hQ⟩))
  have hb := (card_le_card hs).trans hq
  rw [card_pair (fun h => hPQ (Subtype.ext h))] at hb
  omega

section

variable (D : Circumstances) (rows : Fin 3 → Large D) (single : Fin 4 → Large D)
variable (point : Fin 4 → Fin 3 → V)

private theorem row_point_unique
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    {i j : Fin 4} (hij : i ≠ j) {a b : Fin 3}
    (ha : point i a = point j a) (hb : point i b = point j b) : a = b := by
  by_contra hab
  have he := card_le_one.mp (linear D (fun h => hij (hsingle h))) _
    (mem_inter.mpr ⟨(hpoint i a).1, ha.symm ▸ (hpoint j a).1⟩) _
    (mem_inter.mpr ⟨(hpoint i b).1, hb.symm ▸ (hpoint j b).1⟩)
  exact disjoint_left.mp (hrow a b hab) (hpoint i a).2 (he.symm ▸ (hpoint i b).2)

private theorem point_row_injective
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    (i : Fin 4) : Function.Injective (point i) := by
  intro a b h
  by_contra hne
  exact disjoint_left.mp (hrow a b hne) (hpoint i a).2 (h.symm ▸ (hpoint i b).2)

private theorem point_cover_of_triple
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    {i : Fin 4} (hi : (single i).1.card = 3) :
    univ.image (point i) = (single i).1 := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (hpoint i j).1
  · rw [card_image_of_injective _ (point_row_injective D rows single point hrow hpoint i),
      card_univ, Fintype.card_fin, hi]

private theorem exists_collision
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single) (hdiff : ∀ i j, single i ≠ rows j)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    (hmeet : ∀ i j, i ≠ j → ((single i).1 ∩ (single j).1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    {i j : Fin 4} (hij : i ≠ j) :
    ∃ r : Fin 3, point i r = point j r := by
  obtain ⟨v, hv⟩ := hmeet i j hij
  have h3i := (mem_filter.mp (single i).2).2
  have h3j := (mem_filter.mp (single j).2).2
  have h4i := large_max D (single i)
  have h4j := large_max D (single j)
  by_cases hi : (single i).1.card = 3
  · have hv' := (mem_inter.mp hv).1
    rw [← point_cover_of_triple D rows single point hrow hpoint hi] at hv'
    obtain ⟨r, _, rfl⟩ := mem_image.mp hv'
    refine ⟨r, card_le_one.mp (linear D (hdiff j r)) _ ?_ _
      (mem_inter.mpr ⟨(hpoint j r).1, (hpoint j r).2⟩)⟩
    exact mem_inter.mpr ⟨(mem_inter.mp hv).2, (hpoint i r).2⟩
  · have hj : (single j).1.card = 3 := by
      by_contra hn
      exact not_two_quads D (fun h => hij (hsingle h)) (by omega) (by omega) hq
    have hv' := (mem_inter.mp hv).2
    rw [← point_cover_of_triple D rows single point hrow hpoint hj] at hv'
    obtain ⟨r, _, rfl⟩ := mem_image.mp hv'
    refine ⟨r, card_le_one.mp (linear D (hdiff i r)) _
      (mem_inter.mpr ⟨(hpoint i r).1, (hpoint i r).2⟩) _ ?_⟩
    exact mem_inter.mpr ⟨(mem_inter.mp hv).1, (hpoint j r).2⟩

private theorem row_max_of_monochromatic
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (k : Fin 3) (hk : ∀ i j : Fin 4, point i k = point j k) : False := by
  let R := (univ : Finset (Fin 3)).erase k
  have hR : R.card = 2 := by simp [R]
  have hquad (r : Fin 3) (hr : r ≠ k) : (rows r).1.card = 4 := by
    have hinj : Function.Injective (fun i : Fin 4 => point i r) := by
      intro i j he
      by_contra hij
      exact hr (row_point_unique D rows single point hrow hsingle hpoint hij he (hk i j))
    have hsub : (univ : Finset (Fin 4)).image (fun i => point i r) ⊆ (rows r).1 := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact (hpoint i r).2
    have hmin := card_le_card hsub
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hmin
    have hmax := large_max D (rows r)
    omega
  obtain ⟨r, t, hrt, he⟩ := card_eq_two.mp hR
  have hr : r ∈ R := by rw [he]; simp
  have ht : t ∈ R := by rw [he]; simp
  have hne : rows r ≠ rows t := by
    intro h
    exact disjoint_left.mp (hrow r t hrt) (hpoint 0 r).2 (h ▸ (hpoint 0 r).2)
  exact not_two_quads D hne (hquad r (mem_erase.mp hr).1) (hquad t (mem_erase.mp ht).1) hq

private theorem triangle_of_points
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : Fin 3} (ha : point i a = point j a) (hb : point i b = point k b)
    (hc : point j c = point k c) : Triangle a b c := by
  have unique {u v : Fin 4} (hne : u ≠ v) {s t : Fin 3}
      (hs : point u s = point v s) (ht : point u t = point v t) : s = t :=
    row_point_unique D rows single point hrow hsingle hpoint hne hs ht
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst b
    exact unique hjk (ha.symm.trans hb) hc
  · intro h
    subst c
    exact unique hik (ha.trans hc) hb
  · intro h
    subst c
    exact unique hij ha (hb.trans hc.symm)

structure GridRows where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  h01 : point 0 a = point 1 a
  h23 : point 2 a = point 3 a
  h02 : point 0 b = point 2 b
  h13 : point 1 b = point 3 b
  h03 : point 0 c = point 3 c
  h12 : point 1 c = point 2 c

set_option maxHeartbeats 1000000 in
theorem grid_rows
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single) (hdiff : ∀ i j, single i ≠ rows j)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    (hmeet : ∀ i j, i ≠ j → ((single i).1 ∩ (single j).1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1) :
    Nonempty (GridRows point) := by
  have step {i j : Fin 4} (h : i ≠ j) : ∃ r, point i r = point j r :=
    exists_collision D rows single point hrow hsingle hdiff hpoint hmeet hq h
  obtain ⟨ab, hab⟩ := step (show (0 : Fin 4) ≠ 1 by decide)
  obtain ⟨ac, hac⟩ := step (show (0 : Fin 4) ≠ 2 by decide)
  obtain ⟨ad, had⟩ := step (show (0 : Fin 4) ≠ 3 by decide)
  obtain ⟨bc, hbc⟩ := step (show (1 : Fin 4) ≠ 2 by decide)
  obtain ⟨bd, hbd⟩ := step (show (1 : Fin 4) ≠ 3 by decide)
  obtain ⟨cd, hcd⟩ := step (show (2 : Fin 4) ≠ 3 by decide)
  have tr {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      {r s t : Fin 3} (hr : point i r = point j r)
      (hs : point i s = point k s) (ht : point j t = point k t) : Triangle r s t :=
    triangle_of_points D rows single point hrow hsingle hpoint hij hik hjk hr hs ht
  rcases classify ab ac ad bc bd cd
    (tr (by decide) (by decide) (by decide) hab hac hbc)
    (tr (by decide) (by decide) (by decide) hab had hbd)
    (tr (by decide) (by decide) (by decide) hac had hcd)
    (tr (by decide) (by decide) (by decide) hbc hbd hcd) with hall | hpair
  · obtain ⟨h1, h2, _, _, _⟩ := hall
    have h0 (i : Fin 4) : point 0 ab = point i ab := by
      fin_cases i
      · rfl
      · exact hab
      · rwa [h1]
      · rwa [h2]
    exact (row_max_of_monochromatic D rows single point hrow hsingle hpoint hq ab
      (fun i j => (h0 i).symm.trans (h0 j))).elim
  · obtain ⟨he1, he2, he3, hne1, hne2, hne3⟩ := hpair
    exact ⟨⟨ab, ac, ad, hne1, hne2, hne3, hab, he1.symm ▸ hcd,
      hac, he2.symm ▸ hbd, had, he3.symm ▸ hbc⟩⟩

end

private def slotRow (k : Fin 6) : Fin 3 := ![0, 0, 1, 1, 2, 2] k

private def firstOwner (k : Fin 6) : Fin 4 := ![0, 2, 0, 1, 0, 1] k

private def owners (k : Fin 6) : Finset (Fin 4) :=
  ![{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}] k

private def slot (i : Fin 4) (r : Fin 3) : Fin 6 :=
  ![![0, 2, 4], ![0, 3, 5], ![1, 2, 5], ![1, 3, 4]] i r

private def edgeRow (i j : Fin 4) : Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]] i j

private theorem owners_count : ∀ k : Fin 6, (owners k).card = 2 := by decide +kernel

private theorem slots_locate : ∀ (i : Fin 4) (k : Fin 6),
    i ∈ owners k ↔ slot i (slotRow k) = k := by decide +kernel

private theorem slots_row : ∀ i r, slotRow (slot i r) = r := by decide +kernel

private theorem same_row_firsts : ∀ (k l : Fin 6), k ≠ l → slotRow k = slotRow l →
    firstOwner k ≠ firstOwner l ∧ edgeRow (firstOwner k) (firstOwner l) ≠ slotRow k := by
  decide +kernel

private theorem shared_owner : ∀ (k l : Fin 6), slotRow k ≠ slotRow l →
    ∃ i : Fin 4, i ∈ owners k ∧ i ∈ owners l := by decide +kernel

private def rowIndex {point : Fin 4 → Fin 3 → V} (G : GridRows point) (r : Fin 3) : Fin 3 :=
  ![G.a, G.b, G.c] r

private theorem rowIndex_injective {point : Fin 4 → Fin 3 → V} (G : GridRows point) :
    Function.Injective (rowIndex G) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (G.hab h).elim | exact (G.hab h.symm).elim |
      exact (G.hac h).elim | exact (G.hac h.symm).elim |
      exact (G.hbc h).elim | exact (G.hbc h.symm).elim

private theorem edgeRow_eq {point : Fin 4 → Fin 3 → V} (G : GridRows point) {i j : Fin 4}
    (h : i ≠ j) :
    point i (rowIndex G (edgeRow i j)) = point j (rowIndex G (edgeRow i j)) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact G.h01 | exact G.h01.symm | exact G.h23 |
      exact G.h23.symm | exact G.h02 | exact G.h02.symm | exact G.h13 |
      exact G.h13.symm | exact G.h03 | exact G.h03.symm | exact G.h12 | exact G.h12.symm

private def corePoint {point : Fin 4 → Fin 3 → V} (G : GridRows point) (k : Fin 6) : V :=
  point (firstOwner k) (rowIndex G (slotRow k))

private theorem corePoint_at {point : Fin 4 → Fin 3 → V} (G : GridRows point)
    (i : Fin 4) (r : Fin 3) : corePoint G (slot i r) = point i (rowIndex G r) := by
  fin_cases i <;> fin_cases r <;>
    first | rfl | exact G.h01 | exact G.h23 | exact G.h02 | exact G.h13 |
      exact G.h03 | exact G.h12

section

variable (D : Circumstances) (rows : Fin 3 → Large D) (single : Fin 4 → Large D)
variable {point : Fin 4 → Fin 3 → V} (G : GridRows point)

private theorem corePoint_injective
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1) :
    Function.Injective (corePoint G) := by
  intro k l he
  by_contra hkl
  have hPointEq : point (firstOwner k) (rowIndex G (slotRow k)) =
      point (firstOwner l) (rowIndex G (slotRow l)) := he
  have hr : slotRow k = slotRow l := by
    by_contra hn
    exact disjoint_left.mp (hrow _ _ (fun h => hn (rowIndex_injective G h)))
      (hpoint (firstOwner k) (rowIndex G (slotRow k))).2
      (hPointEq.symm ▸ (hpoint (firstOwner l) (rowIndex G (slotRow l))).2)
  obtain ⟨hfirst, hedge⟩ := same_row_firsts k l hkl hr
  have hsame : point (firstOwner k) (rowIndex G (slotRow k)) =
      point (firstOwner l) (rowIndex G (slotRow k)) := by
    simpa only [corePoint, hr] using he
  exact hedge (rowIndex_injective G (row_point_unique D rows single point hrow hsingle hpoint
    hfirst (edgeRow_eq G hfirst) hsame))

private theorem core_mem_iff_owner
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hsingle : Function.Injective single) (hdiff : ∀ i j, single i ≠ rows j)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    (i : Fin 4) (k : Fin 6) : corePoint G k ∈ (single i).1 ↔ i ∈ owners k := by
  have hk : corePoint G k ∈ (rows (rowIndex G (slotRow k))).1 :=
    (hpoint (firstOwner k) (rowIndex G (slotRow k))).2
  rw [slots_locate]
  constructor
  · intro h
    apply corePoint_injective D rows single G hrow hsingle hpoint
    rw [corePoint_at]
    exact card_le_one.mp (linear D (hdiff i (rowIndex G (slotRow k)))) _
      (mem_inter.mpr (hpoint i (rowIndex G (slotRow k)))) _ (mem_inter.mpr ⟨h, hk⟩)
  · intro h
    rw [← h, corePoint_at]
    exact (hpoint i (rowIndex G (slotRow k))).1

private theorem external_core_card (hmem : ∀ i k, corePoint G k ∈ (single i).1 ↔ i ∈ owners k)
    (hpoint : ∀ i j, point i j ∈ (single i).1 ∧ point i j ∈ (rows j).1)
    (P : Large D) (hP : ∀ i, P ≠ single i) (hR : ∀ r, P ≠ rows r) :
    (P.1 ∩ univ.image (corePoint G)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_inter.mp hu).2
  obtain ⟨l, _, rfl⟩ := mem_image.mp (mem_inter.mp hv).2
  by_cases he : slotRow k = slotRow l
  · have hm (z : Fin 6) : corePoint G z ∈ (rows (rowIndex G (slotRow z))).1 :=
      (hpoint (firstOwner z) (rowIndex G (slotRow z))).2
    exact card_le_one.mp (linear D (hR (rowIndex G (slotRow k)))) _
      (mem_inter.mpr ⟨(mem_inter.mp hu).1, hm k⟩) _
      (mem_inter.mpr ⟨(mem_inter.mp hv).1, he.symm ▸ hm l⟩)
  · obtain ⟨j, hk, hl⟩ := shared_owner k l he
    exact card_le_one.mp (linear D (hP j)) _
      (mem_inter.mpr ⟨(mem_inter.mp hu).1, (hmem j k).mpr hk⟩) _
      (mem_inter.mpr ⟨(mem_inter.mp hv).1, (hmem j l).mpr hl⟩)

private theorem image_points_subset_core (i : Fin 4) :
    univ.image (point i) ⊆ univ.image (corePoint G) := by
  intro v hv
  obtain ⟨r, _, rfl⟩ := mem_image.mp hv
  obtain ⟨r', rfl⟩ := Finite.surjective_of_injective (rowIndex_injective G) r
  exact mem_image.mpr ⟨slot i r', mem_univ _, corePoint_at G i r'⟩

structure Core (S : Finset (Large D)) where
  points : Finset V
  vertex : ∀ v ∈ points, (hits S {v}).card ≤ 2
  outsideRows : (hits S (univ \ points)).card ≤ 1
  outsidePoints : (S.biUnion fun T => T.1 \ points).card ≤ 1
  external : ∀ P : Large D, (∀ i, P ≠ single i) → (∀ r, P ≠ rows r) →
    (P.1 ∩ points).card ≤ 1

set_option maxHeartbeats 1300000 in
theorem extractCore (S : Finset (Large D))
    (hS : S = univ.image single) (hsingle : Function.Injective single)
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hdiff : ∀ i j, single i ≠ rows j)
    (hrowMeet : ∀ i r, ((single i).1 ∩ (rows r).1).Nonempty)
    (hmeet : ∀ i j, i ≠ j → ((single i).1 ∩ (single j).1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1) :
    Nonempty (Core D rows single S) := by
  choose pt hpt using hrowMeet
  have hpoint (i : Fin 4) (j : Fin 3) :
      pt i j ∈ (single i).1 ∧ pt i j ∈ (rows j).1 := mem_inter.mp (hpt i j)
  obtain ⟨K⟩ := grid_rows D rows single pt hrow hsingle hdiff hpoint hmeet hq
  let W := univ.image (corePoint K)
  have hmem := core_mem_iff_owner D rows single K hrow hsingle hdiff hpoint
  have hvertex (v : V) (hv : v ∈ W) : (hits S {v}).card ≤ 2 := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hv
    have hsub : hits S {corePoint K k} ⊆ (owners k).image single := by
      intro T ht
      obtain ⟨hTS, ⟨p, hp⟩⟩ := mem_filter.mp ht
      rw [hS] at hTS
      obtain ⟨i, _, rfl⟩ := mem_image.mp hTS
      have he := mem_singleton.mp (mem_inter.mp hp).2
      exact mem_image.mpr ⟨i, (hmem i k).mp (he ▸ (mem_inter.mp hp).1), rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans_eq (owners_count k))
  have hcover (i : Fin 4) : univ.image (pt i) ⊆ (single i).1 ∩ W := by
    intro v hv
    refine mem_inter.mpr ⟨?_, image_points_subset_core K i hv⟩
    obtain ⟨r, _, rfl⟩ := mem_image.mp hv
    exact (hpoint i r).1
  have hex : ∃ e : Fin 4, ∀ i, i ≠ e → (single i).1.card = 3 := by
    by_cases h : ∃ i : Fin 4, (single i).1.card = 4
    · obtain ⟨e, he⟩ := h
      refine ⟨e, fun i hi => ?_⟩
      have hmin := (mem_filter.mp (single i).2).2
      have hmax := large_max D (single i)
      by_contra hn
      exact not_two_quads D (fun hh => hi (hsingle hh)) (by omega) he hq
    · refine ⟨0, fun i _ => ?_⟩
      have hmin := (mem_filter.mp (single i).2).2
      have hmax := large_max D (single i)
      have hne : (single i).1.card ≠ 4 := fun he => h ⟨i, he⟩
      omega
  obtain ⟨e, he⟩ := hex
  have hW (i : Fin 4) (hi : i ≠ e) : (single i).1 ⊆ W := by
    rw [← point_cover_of_triple D rows single pt hrow hpoint (he i hi)]
    exact (hcover i).trans inter_subset_right
  have hE : ((single e).1 \ W).card ≤ 1 := by
    have hmin := card_le_card (hcover e)
    rw [card_image_of_injective _ (point_row_injective D rows single pt hrow hpoint e),
      card_univ, Fintype.card_fin] at hmin
    have hmax := large_max D (single e)
    have hsplit := card_sdiff_add_card_inter (single e).1 W
    omega
  have hext : hits S (univ \ W) ⊆ {single e} := by
    intro T hT
    obtain ⟨htS, ⟨p, hp⟩⟩ := mem_filter.mp hT
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hS ▸ htS)
    have hi : i = e := by
      by_contra hne
      exact (mem_sdiff.mp (mem_inter.mp hp).2).2 (hW i hne (mem_inter.mp hp).1)
    simp [hi]
  have hextPts : (S.biUnion fun T => T.1 \ W) ⊆ (single e).1 \ W := by
    intro v hv
    obtain ⟨T, ht, hv⟩ := mem_biUnion.mp hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hS ▸ ht)
    have hi : i = e := by
      by_contra hne
      exact (mem_sdiff.mp hv).2 (hW i hne (mem_sdiff.mp hv).1)
    simpa [hi] using hv
  exact ⟨⟨W, hvertex, (card_le_card hext).trans_eq (card_singleton _),
    (card_le_card hextPts).trans hE, fun P hPS hPR =>
      external_core_card D rows single K hmem hpoint P hPS hPR⟩⟩

set_option maxHeartbeats 1300000 in
theorem contradiction_of_four (S : Finset (Large D))
    (hS : S = univ.image single) (hsingle : Function.Injective single)
    (hsz : ∀ s ∈ S, csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hdiff : ∀ i j, single i ≠ rows j)
    (hrowMeet : ∀ i r, ((single i).1 ∩ (rows r).1).Nonempty)
    (hmeet : ∀ i j, i ≠ j → ((single i).1 ∩ (single j).1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (g : I) (a b : Large D) (hab : a ≠ b) (hg : cblk (Circumstances.c D) g = {a, b})
    (hd : Disjoint a.1 b.1) (haS : ∀ i, a ≠ single i) (hbS : ∀ i, b ≠ single i)
    (haR : ∀ r, a ≠ rows r) (hbR : ∀ r, b ≠ rows r) : False := by
  obtain ⟨K⟩ := extractCore D rows single S hS hsingle hrow hdiff hrowMeet hmeet hq
  have hSc : S.card = 4 := by rw [hS, card_image_of_injective _ hsingle, card_univ, Fintype.card_fin]
  exact C00FourSingletonCore.contradiction D S K.points g a b hab hg hSc hsz K.vertex
    K.outsideRows K.outsidePoints (K.external a haS haR) (K.external b hbS hbR) hd

end

end C00FourSingletonRows
end

section
/- Eleven large blocks with a three-block distinguished color and at
most one quad would have either five pairwise-intersecting singleton
blocks or the four-singleton core. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hx_not SubA2Frame.hTxc suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizeGeometry (proper_disjoint)
open C00DoubleIntoSingletons (singleton_unique)

namespace C00ElevenThreeClass

set_option maxHeartbeats 1200000 in
private theorem class_sizes (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 11) :
    let c := Circumstances.c D
    let f := SubA2Frame.i3 (Circumstances.labels D)
    let S := (univ : Finset (Large D)).filter fun T => csz c (c T) = 1
    S.card = 5 ∨ (S.card = 4 ∧ ∃ g : I, g ≠ f ∧ csz c g = 2) := by
  intro c f S
  let A := (univ : Finset I).erase f
  let G := A.filter fun i => 2 ≤ csz c i
  let H := A \ G
  have hA : A.card = 6 := by simp [A]
  have hf : csz c f = 3 := hc
  have hGsub : G ⊆ A := filter_subset _ _
  have hHG : H.card + G.card = 6 := by
    have h := card_sdiff_add_card_eq_card hGsub
    simpa [H, hA] using h
  have hsize (i : I) (hi : i ∈ H) : csz c i = 1 := by
    have hn : ¬ 2 ≤ csz c i := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h⟩)
    have hp : 1 ≤ csz c i := Circumstances.nonemptyColors D i
    omega
  have hsum : ∑ i : I, csz c i = 11 := by
    simpa only [csz, cblk, card_attach, hm, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), hf] at hsum
  have hsA : (∑ i ∈ A, csz c i) = 8 := by
    change 3 + (∑ i ∈ A, csz c i) = 11 at hsum
    omega
  have hsH : (∑ i ∈ H, csz c i) = H.card := by
    rw [sum_congr rfl hsize, sum_const, smul_eq_mul, mul_one]
  have hsG : (∑ i ∈ G, csz c i) + H.card = 8 := by
    have h := sum_sdiff hGsub (f := csz c)
    change (∑ i ∈ H, csz c i) + (∑ i ∈ G, csz c i) = ∑ i ∈ A, csz c i at h
    omega
  have hlo : 2 * G.card ≤ ∑ i ∈ G, csz c i := by
    calc
      2 * G.card = ∑ _i ∈ G, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hGpos : G.Nonempty := by
    by_contra hn
    have h := not_nonempty_iff_eq_empty.mp hn
    rw [h, card_empty] at hHG
    rw [h, sum_empty] at hsG
    omega
  have hGmax : G.card ≤ 2 := by omega
  have hImg : S.image c = H := by
    ext i
    constructor
    · intro hi
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hi
      have hs := (mem_filter.mp hT).2
      apply mem_sdiff.mpr
      refine ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · intro he
        rw [he] at hs
        omega
      · intro hi
        have := (mem_filter.mp hi).2
        omega
    · intro hi
      have hn : 0 < (cblk c i).card := Circumstances.nonemptyColors D i
      obtain ⟨T, hT⟩ := card_pos.mp hn
      have hcol := (mem_filter.mp hT).2
      exact mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, hcol.symm ▸ hsize i hi⟩, hcol⟩
  have hSc : S.card = H.card := by
    rw [← hImg, card_image_of_injOn]
    intro T hT R _ he
    have h1 : csz c (c R) = 1 := by
      rw [← he]
      exact (mem_filter.mp hT).2
    exact singleton_unique D R h1 T he
  by_cases h1 : G.card = 1
  · exact Or.inl (by omega)
  · have h2 : G.card = 2 := by have := card_pos.mpr hGpos; omega
    obtain ⟨g, h, hgh, he⟩ := card_eq_two.mp h2
    have hg : g ∈ G := by rw [he]; simp
    have hh : h ∈ G := by rw [he]; simp
    have hgl := (mem_filter.mp hg).2
    have hhl := (mem_filter.mp hh).2
    rw [he, sum_pair hgh] at hsG
    exact Or.inr ⟨by omega, g, (mem_erase.mp (mem_filter.mp hg).1).1, by omega⟩

set_option maxHeartbeats 1600000 in
theorem no_eleven_with_three_class (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 11)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1) : False := by
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let c := Circumstances.c D
  let C := cblk c f
  let S := (univ : Finset (Large D)).filter fun T => csz c (c T) = 1
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hsz (T : Large D) (hT : T ∈ S) : csz c (c T) = 1 := (mem_filter.mp hT).2
  have hnot (T : Large D) (hT : T ∈ S) : c T ≠ f := by
    intro he
    have hh := hsz T hT
    rw [he, show csz c f = 3 from hc] at hh
    contradiction
  have hclique (T : Large D) (hT : T ∈ S) (U : Large D) (hU : U ∈ S)
      (hu : T ≠ U) : (T.1 ∩ U.1).Nonempty := by
    by_contra hn
    exact C00DoubleIntoSingletons.merge_singletons D T U hu (hsz T hT) (hsz U hU)
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
  have meet (A : Large D) (ha : A ∈ C) (T : Large D) (ht : T ∈ S) : (A.1 ∩ T.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hsz T ht) ha (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  rcases class_sizes D hc hm with hS | ⟨hS, g, hgf, hg⟩
  · have htwo : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, hC]
    obtain ⟨U, Z, hUZ, he⟩ := card_eq_two.mp htwo
    have huE : U ∈ C.erase Tx := by rw [he]; simp
    have hzE : Z ∈ C.erase Tx := by rw [he]; simp
    obtain ⟨huTx, huC⟩ := mem_erase.mp huE
    obtain ⟨hzTx, hzC⟩ := mem_erase.mp hzE
    refine C00FiveSingletons.no_five_through_Tx D S hS
      (fun h => hnot Tx h (SubA2Frame.hTxc L)) ?_ (meet Tx hTx) hclique U Z
      (proper_disjoint D huC hzC hUZ) (proper_disjoint D hTx huC huTx.symm)
      (proper_disjoint D hTx hzC hzTx.symm) ?_ (by omega)
    · intro T hT
      exact SubA2Frame.hx_not L _ (hnot T hT) T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
    · intro T hT
      exact ⟨fun e => hnot T hT (e.symm ▸ (mem_filter.mp huC).2),
        fun e => hnot T hT (e.symm ▸ (mem_filter.mp hzC).2),
        by simpa only [inter_comm] using meet U huC T hT,
        by simpa only [inter_comm] using meet Z hzC T hT⟩
  · let rows (i : Fin 3) : Large D := (C.equivFinOfCardEq hC).symm i
    let single (i : Fin 4) : Large D := (S.equivFinOfCardEq hS).symm i
    have hCmem (i : Fin 3) : rows i ∈ C := ((C.equivFinOfCardEq hC).symm i).2
    have hSmem (i : Fin 4) : single i ∈ S := ((S.equivFinOfCardEq hS).symm i).2
    have hri : Function.Injective rows := fun i j h =>
      (C.equivFinOfCardEq hC).symm.injective (Subtype.ext h)
    have hsi : Function.Injective single := fun i j h =>
      (S.equivFinOfCardEq hS).symm.injective (Subtype.ext h)
    have himage : S = univ.image single := by
      ext T
      constructor
      · intro ht
        exact mem_image.mpr ⟨S.equivFinOfCardEq hS ⟨T, ht⟩, mem_univ _,
          by simp [single]⟩
      · intro ht
        obtain ⟨i, _, rfl⟩ := mem_image.mp ht
        exact hSmem i
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hg
    have ha : a ∈ cblk c g := by rw [hpair]; simp
    have hb : b ∈ cblk c g := by rw [hpair]; simp
    have harget (T : Large D) (ht : T ∈ cblk c g) (i : Fin 3) : T ≠ rows i := by
      intro he
      exact hgf ((mem_filter.mp ht).2.symm.trans (he.symm ▸ (mem_filter.mp (hCmem i)).2))
    have hsget (T : Large D) (ht : T ∈ cblk c g) (i : Fin 4) : T ≠ single i := by
      intro he
      have hh := hsz (single i) (hSmem i)
      rw [← he, (mem_filter.mp ht).2, hg] at hh
      contradiction
    exact C00FourSingletonRows.contradiction_of_four D rows single S himage hsi hsz
      (fun i j h => proper_disjoint D (hCmem i) (hCmem j) (fun he => h (hri he)))
      (fun i j he => hnot (single i) (hSmem i) (he.symm ▸ (mem_filter.mp (hCmem j)).2))
      (fun i r => by simpa only [inter_comm] using meet (rows r) (hCmem r) (single i) (hSmem i))
      (fun i j h => hclique _ (hSmem i) _ (hSmem j) (fun he => h (hsi he))) hq
      g a b hab hpair (proper_disjoint D ha hb hab) (hsget a ha) (hsget b hb) (harget a ha) (harget b hb)

end C00ElevenThreeClass
end

section
/- Remove a color when each of its blocks can move to a singleton
color whose block is disjoint from it. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)

namespace C00IntoSingletons

set_option maxHeartbeats 800000 in
theorem contradiction (D : Circumstances) (g : I)
    (pick : {a : Large D // Circumstances.c D a = g} → Large D)
    (hs : ∀ a, csz (Circumstances.c D) (Circumstances.c D (pick a)) = 1)
    (hgo : ∀ a, Circumstances.c D (pick a) ≠ g)
    (hd : ∀ a, Disjoint a.val.val (pick a).val) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u =>
    if h : c u = g then c (pick ⟨u, h⟩) else c u
  have hmove {u : Large D} (hu : c u = g) : p u = c (pick ⟨u, hu⟩) :=
    dif_pos hu
  have hstay {u : Large D} (hu : c u ≠ g) : p u = c u := dif_neg hu
  have hproper : Proper p := by
    intro u v huv hmeet he
    by_cases hu : c u = g
    · rw [hmove hu] at he
      by_cases hv : c v = g
      · exact Circumstances.proper D u v huv hmeet (hu.trans hv.symm)
      · rw [hstay hv] at he
        have hp := singleton_unique D (pick ⟨u, hu⟩) (hs ⟨u, hu⟩) v he.symm
        obtain ⟨z, hz⟩ := hmeet
        exact disjoint_left.mp (hd ⟨u, hu⟩) (mem_inter.mp hz).1 (hp ▸ (mem_inter.mp hz).2)
    · rw [hstay hu] at he
      by_cases hv : c v = g
      · rw [hmove hv] at he
        have hp := singleton_unique D (pick ⟨v, hv⟩) (hs ⟨v, hv⟩) u he
        obtain ⟨z, hz⟩ := hmeet
        exact disjoint_left.mp (hd ⟨v, hv⟩) (mem_inter.mp hz).2 (hp ▸ (mem_inter.mp hz).1)
      · rw [hstay hv] at he
        exact Circumstances.proper D u v huv hmeet he
  have havoid (a : Large D) : p a ≠ g := by
    by_cases h : c a = g
    · exact (hmove h).symm ▸ hgo ⟨a, h⟩
    · rw [hstay h]
      exact h
  have hpos := csz_pos_of_no6 hproper (Circumstances.noSix D) g
  have hempty : cblk p g = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun a ha => havoid a (mem_filter.mp ha).2
  change 1 ≤ (cblk p g).card at hpos
  rw [hempty, card_empty] at hpos
  omega

end C00IntoSingletons
end

section
/- Four singleton colors can receive a different three-block color
when the singleton intersections form the six-point core. -/

open Finset
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.M
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00FourSingletonCore (hits hits_mono half_core_hits)

namespace C00ThreeIntoFour

set_option maxHeartbeats 1000000 in
theorem contradiction (D : Circumstances) (S : Finset (Large D)) (W : Finset V)
    (g : I) (hg : csz (Circumstances.c D) g = 3) (hS : S.card = 4)
    (hs : ∀ s ∈ S, csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hvertex : ∀ v ∈ W, (hits S {v}).card ≤ 2)
    (hextra : (hits S (univ \ W)).card ≤ 1)
    (hcore : ∀ a ∈ cblk (Circumstances.c D) g, (a.1 ∩ W).card ≤ 1) : False := by
  let A := {a : Large D // Circumstances.c D a = g}
  let cand (a : A) := S \ hits S a.1.1
  have ha (a : A) : a.1 ∈ cblk (Circumstances.c D) g :=
    mem_filter.mpr ⟨mem_attach _ _, a.2⟩
  have hpos (a : A) : (cand a).Nonempty := by
    have hsmall : (hits S (a.1.1 \ W)).card ≤ 1 := (card_le_card (hits_mono S
      (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩))).trans hextra
    have h := half_core_hits S W a.1.1 (hcore a.1 (ha a)) hvertex hsmall
    apply card_pos.mp
    have hsub : hits S a.1.1 ⊆ S := filter_subset _ _
    rw [show cand a = S \ hits S a.1.1 by rfl, card_sdiff_of_subset hsub, hS]
    omega
  choose pick hpick using hpos
  refine C00IntoSingletons.contradiction D g pick ?_ ?_ ?_
  · intro a
    exact hs _ (mem_sdiff.mp (hpick a)).1
  · intro a he
    have hb := hs _ (mem_sdiff.mp (hpick a)).1
    rw [he] at hb
    omega
  · intro a
    apply disjoint_left.mpr
    intro v hvA hvT
    obtain ⟨hmem, hnot⟩ := mem_sdiff.mp (hpick a)
    exact hnot (mem_filter.mpr ⟨hmem, ⟨v, mem_inter.mpr ⟨hvT, hvA⟩⟩⟩)

theorem of_clique (D : Circumstances) (rows : Fin 3 → Large D) (single : Fin 4 → Large D)
    (S : Finset (Large D)) (hS : S = univ.image single) (hsingle : Function.Injective single)
    (hrow : ∀ i j, i ≠ j → Disjoint (rows i).1 (rows j).1)
    (hdiff : ∀ i j, single i ≠ rows j)
    (hrowMeet : ∀ i r, ((single i).1 ∩ (rows r).1).Nonempty)
    (hmeet : ∀ i j, i ≠ j → ((single i).1 ∩ (single j).1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (g : I) (hg : csz (Circumstances.c D) g = 3)
    (hs : ∀ s ∈ S, csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hrows : ∀ a ∈ cblk (Circumstances.c D) g, ∀ i, a ≠ rows i) : False := by
  obtain ⟨K⟩ := C00FourSingletonRows.extractCore D rows single S hS hsingle hrow hdiff hrowMeet hmeet hq
  have hSc : S.card = 4 := by
    rw [hS, card_image_of_injective _ hsingle, card_univ, Fintype.card_fin]
  refine contradiction D S K.points g hg hSc hs K.vertex K.outsideRows ?_
  intro a ha
  apply K.external a ?_ (hrows a ha)
  intro i he
  have hi : single i ∈ S := by rw [hS]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hh := hs (single i) hi
  rw [← he, (mem_filter.mp ha).2, hg] at hh
  omega

end C00ThreeIntoFour
end

section
/- At twelve large blocks or more, four singleton colors leave a second
three-block color. The four-singleton core can receive that color. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)
open C00NormalizeGeometry (proper_disjoint classUpper)

namespace C00TwelveFourSingletons

set_option maxHeartbeats 1000000 in
private theorem another_color (D : Circumstances) (hc : colorSize D = 3)
    (hm : 12 ≤ (Triples (Circumstances.M D)).card)
    (S : Finset (Large D)) (hS : S.card = 4)
    (hs : ∀ s ∈ S, csz (Circumstances.c D) (Circumstances.c D s) = 1) :
    ∃ g : I, g ≠ SubA2Frame.i3 (Circumstances.labels D) ∧ csz (Circumstances.c D) g = 3 := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let U := S.image c
  let V' := (univ : Finset I) \ insert f U
  have hf : csz c f = 3 := hc
  have hn : f ∉ U := by
    intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    have hp := hs a ha
    change csz c (c a) = 1 at hp
    rw [he] at hp
    omega
  have hU : U.card = 4 := by
    rw [show U = S.image c by rfl, card_image_of_injOn, hS]
    intro a ha b _ he
    exact (singleton_unique D a (hs a ha) b he.symm).symm
  have hV : V'.card = 2 := by
    rw [show V' = univ \ insert f U by rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_insert_of_notMem hn, hU]
  have hu1 (i : I) (hi : i ∈ U) : csz c i = 1 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact hs a ha
  have hsumU : (∑ i ∈ U, csz c i) = 4 := by
    rw [sum_congr rfl hu1, sum_const, smul_eq_mul, mul_one, hU]
  have hsum : ∑ i : I, csz c i = (Triples (Circumstances.M D)).card := by
    simpa only [csz, cblk, card_attach, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hsplit := sum_sdiff (subset_univ (insert f U)) (f := csz c)
  change (∑ i ∈ V', csz c i) + ∑ i ∈ insert f U, csz c i = ∑ i : I, csz c i at hsplit
  rw [sum_insert hn, hf, hsumU, hsum] at hsplit
  have hgt : 5 ≤ ∑ i ∈ V', csz c i := by omega
  have hex : ∃ i ∈ V', 3 ≤ csz c i := by
    by_contra! h
    have hle : (∑ i ∈ V', csz c i) ≤ ∑ _i ∈ V', 2 := sum_le_sum fun i hi => by
      have := h i hi
      omega
    rw [sum_const, smul_eq_mul, hV] at hle
    omega
  obtain ⟨i, hi, hi3⟩ := hex
  have hif : i ≠ f := fun he => (mem_sdiff.mp hi).2 (by simp [he])
  have hle : csz c i ≤ 3 := classUpper D hif
  exact ⟨i, hif, Nat.le_antisymm hle hi3⟩

set_option maxHeartbeats 1400000 in
theorem impossible (D : Circumstances) (hc : colorSize D = 3)
    (hm : 12 ≤ (Triples (Circumstances.M D)).card)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (S : Finset (Large D)) (hS : S.card = 4)
    (hs : ∀ s ∈ S, csz (Circumstances.c D) (Circumstances.c D s) = 1) : False := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let C := cblk c f
  have hC : C.card = 3 := hc
  let rows (i : Fin 3) : Large D := (C.equivFinOfCardEq hC).symm i
  let single (i : Fin 4) : Large D := (S.equivFinOfCardEq hS).symm i
  have hRow (i : Fin 3) : rows i ∈ C := ((C.equivFinOfCardEq hC).symm i).2
  have hSng (i : Fin 4) : single i ∈ S := ((S.equivFinOfCardEq hS).symm i).2
  have hri : Function.Injective rows := fun i j he =>
    (C.equivFinOfCardEq hC).symm.injective (Subtype.ext he)
  have hsi : Function.Injective single := fun i j he =>
    (S.equivFinOfCardEq hS).symm.injective (Subtype.ext he)
  have hImgs : S = univ.image single := by
    ext T
    constructor
    · intro ht
      exact mem_image.mpr ⟨S.equivFinOfCardEq hS ⟨T, ht⟩, mem_univ _, by simp [single]⟩
    · intro ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact hSng i
  obtain ⟨g, hgf, hg⟩ := another_color D hc hm S hS hs
  refine C00ThreeIntoFour.of_clique D rows single S hImgs hsi ?_ ?_ ?_ ?_ hq g hg hs ?_
  · intro i j hij
    exact proper_disjoint D (hRow i) (hRow j) (fun h => hij (hri h))
  · intro i j he
    have hh := hs (single i) (hSng i)
    change csz c (c (single i)) = 1 at hh
    rw [he, (mem_filter.mp (hRow j)).2, show csz c f = 3 from hc] at hh
    omega
  · intro i j
    rw [inter_comm]
    exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hs (single i) (hSng i)) (hRow j) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro i j hij
    by_contra hn
    exact C00DoubleIntoSingletons.merge_singletons D (single i) (single j) (fun h => hij (hsi h))
      (hs _ (hSng i)) (hs _ (hSng j)) (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
  · intro a ha i he
    exact hgf ((mem_filter.mp ha).2.symm.trans (he.symm ▸ (mem_filter.mp (hRow i)).2))

end C00TwelveFourSingletons
end

section
/- Three pairwise-intersecting singleton triples that meet three
disjoint large blocks have at most one outside large block meeting all three. -/

open Finset
open private V from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00EightCliques (linear same_point_capacity)

namespace C00ThreeSingletonGeometry

private def Compatible (r a b : Fin 3) : Prop :=
  (a = b → a = r) ∧ (a = r → b = r) ∧ (b = r → a = r)

private theorem compatible_assignments (ab ac bc a b c : Fin 3)
    (hab : Compatible ab a b) (hac : Compatible ac a c) (hbc : Compatible bc b c) :
    (ab = ac → ab = bc → a = ab ∧ b = ab ∧ c = ab) ∧
    (ab ≠ ac → ab ≠ bc → ac ≠ bc → a = bc ∧ b = ac ∧ c = ab) := by
  rcases hab with ⟨hab, hba, hab'⟩
  rcases hac with ⟨hac, hca, hac'⟩
  rcases hbc with ⟨hbc, hcb, hbc'⟩
  constructor
  · intro h1 h2
    subst ac
    subst bc
    have ha : a = ab := by
      by_contra hn
      have hb : b ≠ ab := fun h => hn (hab' h)
      have hc : c ≠ ab := fun h => hn (hac' h)
      have habn : a ≠ b := fun h => hn (hab h)
      have hacn : a ≠ c := fun h => hn (hac h)
      have hbcn : b ≠ c := fun h => hb (hbc h)
      omega
    exact ⟨ha, hba ha, hca ha⟩
  · intro h1 h2 h3
    have colors (v : Fin 3) : v = ab ∨ v = ac ∨ v = bc := by omega
    have haab : a ≠ ab := by
      intro he
      have hb := hba he
      rcases colors c with h | h | h
      · exact h2 (hb.symm.trans (hbc (hb.trans h.symm)))
      · exact h1 (he.symm.trans (hac' h))
      · exact h2 (hb.symm.trans (hbc' h))
    have haac : a ≠ ac := by
      intro he
      have hc := hca he
      rcases colors b with h | h | h
      · exact h1 ((hab' h).symm.trans he)
      · exact h3 (h.symm.trans (hbc (h.trans hc.symm)))
      · exact h3 (hc.symm.trans (hcb h))
    have ha := (colors a).resolve_left haab |>.resolve_left haac
    have hb1 : b ≠ ab := fun h => haab (hab' h)
    have hb2 : b ≠ bc := fun h => haab (hab (ha.trans h.symm))
    have hb := (colors b).resolve_left hb1 |>.resolve_right hb2
    have hc1 : c ≠ ac := fun h => haac (hac' h)
    have hc2 : c ≠ bc := fun h => h3 (hb.symm.trans (hbc' h))
    have hc := (colors c).resolve_right (not_or.mpr ⟨hc1, hc2⟩)
    exact ⟨ha, hb, hc⟩

open scoped Classical

def HitsAll {D : Circumstances} (single : Fin 3 → Large D) (P : Large D) : Prop :=
  ∀ i, (P.1 ∩ (single i).1).Nonempty

set_option maxHeartbeats 1200000 in
theorem unique_hitter (D : Circumstances) (rows single : Fin 3 → Large D)
    (hrows : ∀ r s, r ≠ s → Disjoint (rows r).1 (rows s).1)
    (hsi : Function.Injective single) (hds : ∀ i r, single i ≠ rows r)
    (htriple : ∀ i, (single i).1.card = 3)
    (hrHit : ∀ i r, ((single i).1 ∩ (rows r).1).Nonempty)
    (hsHit : ∀ i j, i ≠ j → ((single i).1 ∩ (single j).1).Nonempty)
    (P Q : Large D) (hPRow : ∀ i, P ≠ rows i) (hQRow : ∀ i, Q ≠ rows i)
    (hPSng : ∀ i, P ≠ single i) (hQSng : ∀ i, Q ≠ single i)
    (hP : HitsAll single P) (hQ : HitsAll single Q) : P = Q := by
  choose point hpoint using hrHit
  have hr (i r : Fin 3) : point i r ∈ (rows r).1 := (mem_inter.mp (hpoint i r)).2
  have hs (i r : Fin 3) : point i r ∈ (single i).1 := (mem_inter.mp (hpoint i r)).1
  have hinj (i : Fin 3) : Function.Injective (point i) := by
    intro r s he
    by_contra hne
    exact disjoint_left.mp (hrows r s hne) (hr i r) (he.symm ▸ hr i s)
  have hall (i : Fin 3) : univ.image (point i) = (single i).1 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨r, _, rfl⟩ := mem_image.mp hv
      exact hs i r
    · rw [card_image_of_injective _ (hinj i), card_univ, Fintype.card_fin, htriple i]
  have share {i j : Fin 3} (hij : i ≠ j) : ∃ r, point i r = point j r := by
    obtain ⟨v, hv⟩ := hsHit i j hij
    have hv' := (mem_inter.mp hv).1
    rw [← hall i] at hv'
    obtain ⟨r, _, rfl⟩ := mem_image.mp hv'
    exact ⟨r, card_le_one.mp (linear D (hds j r)) _
      (mem_inter.mpr ⟨(mem_inter.mp hv).2, hr i r⟩) _ (hpoint j r)⟩
  have shareUnique {i j r s : Fin 3} (hij : i ≠ j)
      (h1 : point i r = point j r) (h2 : point i s = point j s) : r = s := by
    apply hinj i
    exact card_le_one.mp (linear D (fun he => hij (hsi he))) _
      (mem_inter.mpr ⟨hs i r, h1.symm ▸ hs j r⟩) _
      (mem_inter.mpr ⟨hs i s, h2.symm ▸ hs j s⟩)
  obtain ⟨ab, hab⟩ := share (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨ac, hac⟩ := share (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨bc, hbc⟩ := share (show (1 : Fin 3) ≠ 2 by decide)
  have chosen (U : Large D) (hUR : ∀ i, U ≠ rows i) (hUS : ∀ i, U ≠ single i)
      (hU : HitsAll single U) : ∃ pick : Fin 3 → Fin 3, (∀ i, point i (pick i) ∈ U.1) ∧
      Compatible ab (pick 0) (pick 1) ∧ Compatible ac (pick 0) (pick 2) ∧
        Compatible bc (pick 1) (pick 2) := by
    have exists_pick (i : Fin 3) : ∃ r, point i r ∈ U.1 := by
      obtain ⟨v, hv⟩ := hU i
      have hm := (mem_inter.mp hv).2
      rw [← hall i] at hm
      obtain ⟨r, _, rfl⟩ := mem_image.mp hm
      exact ⟨r, (mem_inter.mp hv).1⟩
    choose pick hp using exists_pick
    have hc {i j r : Fin 3} (hij : i ≠ j) (he : point i r = point j r) :
        Compatible r (pick i) (pick j) := by
      constructor
      · intro h
        apply shareUnique hij _ he
        exact card_le_one.mp (linear D (hUR (pick i))) _
          (mem_inter.mpr ⟨hp i, hr i (pick i)⟩) _
          (mem_inter.mpr ⟨h.symm ▸ hp j, hr j (pick i)⟩)
      constructor
      · intro h
        apply hinj j
        have hm : point j r ∈ U.1 := he ▸ (h ▸ hp i)
        exact card_le_one.mp (linear D (hUS j)) _
          (mem_inter.mpr ⟨hp j, hs j (pick j)⟩) _ (mem_inter.mpr ⟨hm, hs j r⟩)
      · intro h
        apply hinj i
        have hm : point i r ∈ U.1 := he.symm ▸ (h ▸ hp j)
        exact card_le_one.mp (linear D (hUS i)) _
          (mem_inter.mpr ⟨hp i, hs i (pick i)⟩) _ (mem_inter.mpr ⟨hm, hs i r⟩)
    exact ⟨pick, hp, hc (by decide) hab, hc (by decide) hac, hc (by decide) hbc⟩
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := chosen P hPRow hPSng hP
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := chosen Q hQRow hQSng hQ
  have uFit := compatible_assignments ab ac bc (u 0) (u 1) (u 2) hu1 hu2 hu3
  have vFit := compatible_assignments ab ac bc (v 0) (v 1) (v 2) hv1 hv2 hv3
  by_contra hPQ
  by_cases hComm : ab = ac
  · have hbcEq : ab = bc := shareUnique (by decide) (hab.symm.trans (hComm.symm ▸ hac)) hbc
    let S : Finset (Large D) := {P, Q, rows ab, single 0, single 1, single 2}
    have h01 : single 0 ≠ single 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hsi h)
    have h02 : single 0 ≠ single 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hsi h)
    have h12 : single 1 ≠ single 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hsi h)
    have hcard : S.card = 6 := by
      simp [S, hPQ, hPRow, hQRow, hPSng, hQSng, Ne.symm (hds 0 ab), Ne.symm (hds 1 ab),
        Ne.symm (hds 2 ab), h01, h02, h12]
    have hits (T : Large D) (hT : T ∈ S) : point 0 ab ∈ T.1 := by
      simp only [S, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (uFit.1 hComm hbcEq).1 ▸ hu 0
      · exact (vFit.1 hComm hbcEq).1 ▸ hv 0
      · exact hr 0 ab
      · exact hs 0 ab
      · exact hab.symm ▸ hs 1 ab
      · exact hComm.symm ▸ (hac.symm ▸ hs 2 ac)
    have h := same_point_capacity D hits
    rw [hcard] at h
    omega
  have hAbBc : ab ≠ bc := by
    intro he
    exact hComm (shareUnique (by decide) (hab.trans (he.symm ▸ hbc)) hac)
  have hAcBc : ac ≠ bc := by
    intro he
    exact hComm (shareUnique (by decide) hab (hac.trans (he.symm ▸ hbc.symm)))
  have pu := uFit.2 hComm hAbBc hAcBc
  have pv := vFit.2 hComm hAbBc hAcBc
  have he := card_le_one.mp (linear D hPQ) _
    (mem_inter.mpr ⟨pu.1 ▸ hu 0, pv.1 ▸ hv 0⟩)
    _ (mem_inter.mpr ⟨pu.2.1 ▸ hu 1, pv.2.1 ▸ hv 1⟩)
  exact disjoint_left.mp (hrows bc ac hAcBc.symm) (hr 0 bc) (he.symm ▸ hr 1 ac)

end C00ThreeSingletonGeometry
end

section
/- A three-block distinguished color and three singleton triples
force one of two other double colors to be removable. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors
  Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)
open C00NormalizeGeometry (proper_disjoint)
open C00ThreeSingletonGeometry (HitsAll)

namespace C00ThreeSingletonColors

private def singles (D : Circumstances) : Finset (Large D) :=
  univ.filter fun s => csz (Circumstances.c D) (Circumstances.c D s) = 1

set_option maxHeartbeats 1000000 in
private theorem two_double_colors (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card ≤ 13) (hS : (singles D).card = 3) :
    ∃ g j : I, g ≠ j ∧ g ≠ SubA2Frame.i3 (Circumstances.labels D) ∧
      j ≠ SubA2Frame.i3 (Circumstances.labels D) ∧
      csz (Circumstances.c D) g = 2 ∧ csz (Circumstances.c D) j = 2 := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let U := (singles D).image c
  let R := (univ : Finset I) \ insert f U
  let T := R.filter fun i => csz c i = 2
  have hf : csz c f = 3 := hc
  have h1 (i : I) : i ∈ U ↔ csz c i = 1 := by
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    · intro hi
      have hcard : (cblk c i).card = 1 := hi
      have hpos : 0 < (cblk c i).card := by omega
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      have he := (mem_filter.mp ha).2
      have ha1 : csz c (c a) = 1 := by rw [he]; exact hi
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ha1⟩, he⟩
  have hfU : f ∉ U := fun h => by have := (h1 f).mp h; omega
  have hU : U.card = 3 := by
    rw [show U = (singles D).image c by rfl, card_image_of_injOn, hS]
    intro a ha b _ he
    exact (singleton_unique D a (mem_filter.mp ha).2 b he.symm).symm
  have hR : R.card = 3 := by
    rw [show R = univ \ insert f U by rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_insert_of_notMem hfU, hU]
  have hsumU : (∑ i ∈ U, csz c i) = 3 := by
    rw [sum_congr rfl (fun i hi => (h1 i).mp hi), sum_const, smul_eq_mul, mul_one, hU]
  have hsum : ∑ i : I, csz c i = (Triples (Circumstances.M D)).card := by
    simpa only [csz, cblk, card_attach, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hsplit := sum_sdiff (subset_univ (insert f U)) (f := csz c)
  change (∑ i ∈ R, csz c i) + ∑ i ∈ insert f U, csz c i = ∑ i : I, csz c i at hsplit
  rw [sum_insert hfU, hf, hsumU, hsum] at hsplit
  have hTsub : T ⊆ R := filter_subset _ _
  have hcard : (R \ T).card + T.card = 3 := (card_sdiff_add_card_eq_card hTsub).trans hR
  have hsumT : (∑ i ∈ T, csz c i) = 2 * T.card := by
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2), sum_const, smul_eq_mul, Nat.mul_comm]
  have hsumH : 3 * (R \ T).card ≤ ∑ i ∈ R \ T, csz c i := by
    calc
      _ = ∑ _i ∈ R \ T, 3 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiR, hiT⟩ := mem_sdiff.mp hi
        have hi1 : csz c i ≠ 1 := fun h => (mem_sdiff.mp hiR).2
          (mem_insert_of_mem ((h1 i).mpr h))
        have hi2 : csz c i ≠ 2 := fun h => hiT (mem_filter.mpr ⟨hiR, h⟩)
        have hp : 1 ≤ csz c i := Circumstances.nonemptyColors D i
        omega
  have hparts := sum_sdiff hTsub (f := csz c)
  rw [hsumT] at hparts
  have h2 : 2 ≤ T.card := by omega
  obtain ⟨P, hPT, hP⟩ := exists_subset_card_eq h2
  obtain ⟨g, j, hgj, hgjP⟩ := card_eq_two.mp hP
  have hg : g ∈ T := hPT (hgjP.symm ▸ mem_insert_self g {j})
  have hj : j ∈ T := hPT (hgjP.symm ▸ mem_insert_of_mem (mem_singleton_self j))
  have ne_f (i : I) (hi : i ∈ T) : i ≠ f := fun he =>
    (mem_sdiff.mp (hTsub hi)).2 (he.symm ▸ mem_insert_self f U)
  exact ⟨g, j, hgj, ne_f g hg, ne_f j hj, (mem_filter.mp hg).2, (mem_filter.mp hj).2⟩

set_option maxHeartbeats 1400000 in
theorem impossible (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card ≤ 13) (hS : (singles D).card = 3)
    (htriple : ∀ s ∈ singles D, s.1.card = 3) : False := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let C := cblk c f
  have hC : C.card = 3 := hc
  let rows (i : Fin 3) : Large D := (C.equivFinOfCardEq hC).symm i
  let single (i : Fin 3) : Large D := ((singles D).equivFinOfCardEq hS).symm i
  have hr (i : Fin 3) : rows i ∈ C := ((C.equivFinOfCardEq hC).symm i).2
  have hs (i : Fin 3) : single i ∈ singles D := (((singles D).equivFinOfCardEq hS).symm i).2
  have hsz (i : Fin 3) : csz c (c (single i)) = 1 := (mem_filter.mp (hs i)).2
  have hri : Function.Injective rows := fun i j he =>
    (C.equivFinOfCardEq hC).symm.injective (Subtype.ext he)
  have hsi : Function.Injective single := fun i j he =>
    ((singles D).equivFinOfCardEq hS).symm.injective (Subtype.ext he)
  have hrd (i j : Fin 3) (h : i ≠ j) : Disjoint (rows i).1 (rows j).1 :=
    proper_disjoint D (hr i) (hr j) (fun he => h (hri he))
  have hsr (i j : Fin 3) : single i ≠ rows j := by
    intro he
    have hh := hsz i
    rw [he, (mem_filter.mp (hr j)).2, show csz c f = 3 from hc] at hh
    omega
  have hrel (i j : Fin 3) : ((single i).1 ∩ (rows j).1).Nonempty := by
    rw [inter_comm]
    exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hsz i) (hr j) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  have hss (i j : Fin 3) (h : i ≠ j) : ((single i).1 ∩ (single j).1).Nonempty := by
    by_contra hn
    exact C00DoubleIntoSingletons.merge_singletons D (single i) (single j) (fun he => h (hsi he))
      (hsz i) (hsz j) (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨g, j, hgj, hgf, hjf, hg2, hj2⟩ := two_double_colors D hc hm hS
  have avoids_rows (k : I) (hk : k ≠ f) {a : Large D} (ha : c a = k)
      (i : Fin 3) : a ≠ rows i := fun he =>
    hk (ha.symm.trans (he.symm ▸ (mem_filter.mp (hr i)).2))
  have avoids_singles (k : I) (hk2 : csz c k = 2) {a : Large D} (ha : c a = k)
      (i : Fin 3) : a ≠ single i := by
    intro he
    have hh := hsz i
    rw [← he, ha, hk2] at hh
    omega
  have removable (k : I) (hk2 : csz c k = 2)
      (hn : ∀ a : Large D, c a = k → ¬ HitsAll single a) : False := by
    have hd (a : {a : Large D // c a = k}) : ∃ i, Disjoint a.val.val (single i).1 := by
      by_contra! no
      apply hn a.1 a.2
      intro i
      exact not_disjoint_iff_nonempty_inter.mp (no i)
    choose i hi using hd
    refine C00IntoSingletons.contradiction D k (fun a => single (i a))
      (fun a => hsz (i a)) ?_ hi
    intro a he
    have hb := hsz (i a)
    change c (single (i a)) = k at he
    rw [he, hk2] at hb
    omega
  by_cases hG : ∃ a : Large D, c a = g ∧ HitsAll single a
  · obtain ⟨a, ha, hHit⟩ := hG
    apply removable j hj2
    intro b hb hB
    have eq := C00ThreeSingletonGeometry.unique_hitter D rows single hrd hsi hsr
      (fun i => htriple _ (hs i)) hrel hss a b
      (avoids_rows g hgf ha) (avoids_rows j hjf hb) (avoids_singles g hg2 ha)
      (avoids_singles j hj2 hb) hHit hB
    exact hgj (ha.symm.trans (eq.symm ▸ hb))
  · exact removable g hg2 (fun a ha h => hG ⟨a, ha, h⟩)

end C00ThreeSingletonColors
end

section
/- The zero-quad C00 case with a three-block distinguished color. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors
  Circumstances.proper Circumstances.balanced Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hx_not
  suba2_bal_31_hit suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)
open C00NormalizeGeometry (proper_disjoint)
open C00EightCliques (large_max)
open C00ThreeSingletonColors (singles)

namespace C00NoQuadThreeClass

set_option maxHeartbeats 1000000 in
private theorem singleton_lower (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card ≤ 12) : 3 ≤ (singles D).card := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let A := (univ : Finset I).erase f
  let U := (singles D).image c
  let R := A \ U
  have hf : csz c f = 3 := hc
  have h1 (i : I) : i ∈ U ↔ csz c i = 1 := by
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    · intro hi
      have hcard : (cblk c i).card = 1 := hi
      have hpos : 0 < (cblk c i).card := by omega
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      have he := (mem_filter.mp ha).2
      have hca : csz c (c a) = 1 := he.symm ▸ hi
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, hca⟩, he⟩
  have hUA : U ⊆ A := by
    intro i hi
    have hh := (h1 i).mp hi
    apply mem_erase.mpr
    refine ⟨?_, mem_univ i⟩
    intro he
    rw [he, hf] at hh
    omega
  have hA : A.card = 6 := by simp [A]
  have hcard : R.card + U.card = 6 := (card_sdiff_add_card_eq_card hUA).trans hA
  have hsumU : (∑ i ∈ U, csz c i) = U.card := by
    rw [sum_congr rfl (fun i hi => (h1 i).mp hi), sum_const, smul_eq_mul, mul_one]
  have hlow : 2 * R.card ≤ ∑ i ∈ R, csz c i := by
    calc
      _ = ∑ _i ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hp : 1 ≤ csz c i := Circumstances.nonemptyColors D i
        have hn : csz c i ≠ 1 := fun h => (mem_sdiff.mp hi).2 ((h1 i).mpr h)
        omega
  have hsum : ∑ i : I, csz c i = (Triples (Circumstances.M D)).card := by
    simpa only [csz, cblk, card_attach, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), hf] at hsum
  change 3 + (∑ i ∈ A, csz c i) = (Triples (Circumstances.M D)).card at hsum
  have hsplit := sum_sdiff hUA (f := csz c)
  change (∑ i ∈ R, csz c i) + ∑ i ∈ U, csz c i = ∑ i ∈ A, csz c i at hsplit
  rw [hsumU] at hsplit
  have hUS : U.card = (singles D).card := by
    rw [show U = (singles D).image c by rfl, card_image_of_injOn]
    intro a ha b _ he
    exact (singleton_unique D a (mem_filter.mp ha).2 b he.symm).symm
  omega

set_option maxHeartbeats 1400000 in
private theorem five_impossible (D : Circumstances) (hc : colorSize D = 3)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (hs : 5 ≤ (singles D).card) : False := by
  obtain ⟨S, hsub, hS⟩ := exists_subset_card_eq hs
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let c := Circumstances.c D
  let C := cblk c f
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hsz (T : Large D) (hT : T ∈ S) : csz c (c T) = 1 := (mem_filter.mp (hsub hT)).2
  have hnot (T : Large D) (hT : T ∈ S) : c T ≠ f := by
    intro he
    have h := hsz T hT
    rw [he, show csz c f = 3 from hc] at h
    omega
  have hclique (T : Large D) (hT : T ∈ S) (U : Large D) (hU : U ∈ S)
      (hu : T ≠ U) : (T.1 ∩ U.1).Nonempty := by
    by_contra hn
    exact C00DoubleIntoSingletons.merge_singletons D T U hu (hsz T hT) (hsz U hU)
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
  have meet (A : Large D) (ha : A ∈ C) (T : Large D) (ht : T ∈ S) : (A.1 ∩ T.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hc (hsz T ht) ha
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  have htwo : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, hC]
  obtain ⟨U, Z, hUZ, he⟩ := card_eq_two.mp htwo
  have huE : U ∈ C.erase Tx := by rw [he]; simp
  have hzE : Z ∈ C.erase Tx := by rw [he]; simp
  obtain ⟨huTx, huC⟩ := mem_erase.mp huE
  obtain ⟨hzTx, hzC⟩ := mem_erase.mp hzE
  refine C00FiveSingletons.no_five_through_Tx D S hS
    (fun h => hnot Tx h (SubA2Frame.hTxc L)) ?_ (meet Tx hTx) hclique U Z
    (proper_disjoint D huC hzC hUZ) (proper_disjoint D hTx huC huTx.symm)
    (proper_disjoint D hTx hzC hzTx.symm) ?_ (by omega)
  · intro T hT
    exact SubA2Frame.hx_not L _ (hnot T hT) T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro T hT
    exact ⟨fun e => hnot T hT (e.symm ▸ (mem_filter.mp huC).2),
      fun e => hnot T hT (e.symm ▸ (mem_filter.mp hzC).2),
      by simpa only [inter_comm] using meet U huC T hT,
      by simpa only [inter_comm] using meet Z hzC T hT⟩

theorem impossible (D : Circumstances) (hc : colorSize D = 3)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card = 0) : False := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let n := (Triples (Circumstances.M D)).card
  have hU : n ≤ 12 := (suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)).2.2 hq
  have hn : ∑ i : I, csz c i = n := by
    simpa only [csz, cblk, card_attach, c, n] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hlarge : 6 ≤ ∑ i ∈ (univ : Finset I).erase f, csz c i := by
    calc
      6 = ∑ _i ∈ (univ : Finset I).erase f, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  rw [← add_sum_erase univ _ (mem_univ f), show csz c f = 3 from hc] at hn
  have hn9 : 9 ≤ n := by omega
  by_cases h9 : n = 9
  · exact C00NineThreeClass.no_nine_with_three_class D hc h9 (by omega)
  by_cases h10 : n = 10
  · exact C00TenThreeClass.no_ten_with_three_class D hc h10 (by omega)
  by_cases h11 : n = 11
  · exact C00ElevenThreeClass.no_eleven_with_three_class D hc h11 (by omega)
  have h12 : n = 12 := by omega
  have hS := singleton_lower D hc hU
  by_cases h5 : 5 ≤ (singles D).card
  · exact five_impossible D hc (by omega) h5
  by_cases h4 : (singles D).card = 4
  · exact C00TwelveFourSingletons.impossible D hc (by change 12 ≤ n; omega)
      (by omega) (singles D) h4 (fun s hs => (mem_filter.mp hs).2)
  have h3 : (singles D).card = 3 := by omega
  apply C00ThreeSingletonColors.impossible D hc (by change n ≤ 13; omega) h3
  intro s _
  have hmin := (mem_filter.mp s.2).2
  have hmax := large_max D s
  have h4 : s.1.card ≠ 4 := by
    intro he
    have hp : 0 < ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card :=
      card_pos.mpr ⟨s.1, mem_filter.mpr ⟨s.2, he⟩⟩
    omega
  omega

end C00NoQuadThreeClass
end
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro D hc hq
  exact C00NoQuadThreeClass.impossible D hc hq

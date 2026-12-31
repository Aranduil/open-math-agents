import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Clique exclusions for the small C00 cases. -/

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

theorem no_disjoint_triple (D : Circumstances) (hm : (Triples (Circumstances.M D)).card = 8)
    {a b c : Large D} (hab : Disjoint a.1 b.1) (hac : Disjoint a.1 c.1)
    (hbc : Disjoint b.1 c.1) : False := by
  have hne {p q : Large D} (h : Disjoint p.1 q.1) : p ≠ q := by
    intro he
    subst q
    rw [disjoint_self] at h
    have hp := (mem_filter.mp p.2).2
    simpa [h] using hp
  let P : Finset (Large D) := {a, b, c}
  have hP : P.card = 3 := by simp [P, hne hab, hne hac, hne hbc]
  apply contradiction_of_partial D P 1 (fun _ => 0) (by rw [hP, hm])
  intro p hp q hq hpq _
  simp only [P, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact (hpq rfl).elim | exact hab | exact hac | exact hbc |
      exact hab.symm | exact hac.symm | exact hbc.symm

theorem no_disjoint_matching (D : Circumstances) (hm : (Triples (Circumstances.M D)).card = 8)
    {a b c d : Large D} (hab : Disjoint a.1 b.1) (hcd : Disjoint c.1 d.1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  have hne {p q : Large D} (h : Disjoint p.1 q.1) : p ≠ q := by
    intro he
    subst q
    rw [disjoint_self] at h
    have hp := (mem_filter.mp p.2).2
    simpa [h] using hp
  let P : Finset (Large D) := {a, b, c, d}
  have hP : P.card = 4 := by simp [P, hne hab, hne hcd, hac, had, hbc, hbd]
  let g : Large D → Fin 2 := fun p => if p = a ∨ p = b then 0 else 1
  apply contradiction_of_partial D P 2 g (by rw [hP, hm])
  intro p hp q hq hpq he
  simp only [P, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact (hpq rfl).elim | exact hab | exact hab.symm | exact hcd | exact hcd.symm |
      simp [g, hac.symm, had.symm, hbc.symm, hbd.symm] at he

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
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hx_not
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

set_option maxHeartbeats 1100000 in
theorem clique_away_from_Tx (D : Circumstances)
    (hm : (Triples (Circumstances.M D)).card = 8) (hc : colorSize D = 2)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 4) :
    ∀ a b : Large D, a ≠ SubA2Frame.Tx (Circumstances.labels D) →
      b ≠ SubA2Frame.Tx (Circumstances.labels D) → a ≠ b → (a.1 ∩ b.1).Nonempty := by
  let L := Circumstances.labels D
  let Tx := SubA2Frame.Tx L
  let f := SubA2Frame.i3 L
  have ht : Tx ∈ cblk (Circumstances.c D) f :=
    mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hcard : (cblk (Circumstances.c D) f).card = 2 := hc
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hcard
  have hb0 : ∃ T ≠ Tx, cblk (Circumstances.c D) f = {Tx, T} := by
    rw [hpair, mem_insert, mem_singleton] at ht
    rcases ht with he | he
    · exact ⟨b, fun hn => hab (he.symm.trans hn.symm), by rw [he]; exact hpair⟩
    · exact ⟨a, fun hn => hab (hn.trans he), by rw [he, Finset.pair_comm]; exact hpair⟩
  obtain ⟨B0, hB0, hC⟩ := hb0
  have hD : Disjoint Tx.1 B0.1 := proper_disjoint D
    (show Tx ∈ cblk (Circumstances.c D) f by rw [hC]; simp)
    (show B0 ∈ cblk (Circumstances.c D) f by rw [hC]; simp) hB0.symm
  have hDisj {A B : Large D} (h : ¬ (A.1 ∩ B.1).Nonempty) : Disjoint A.1 B.1 :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hstar (z : Large D) (hzT : z ≠ Tx) (hz0 : z ≠ B0) (hz : Disjoint B0.1 z.1) : False := by
    let S := ((univ : Finset (Large D)).erase B0).erase Tx
    have hB0mem : Tx ∈ (univ : Finset (Large D)).erase B0 := mem_erase.mpr ⟨hB0.symm, mem_univ _⟩
    have hS : S.card = 6 := by
      rw [show S = ((univ : Finset (Large D)).erase B0).erase Tx by rfl, card_erase_of_mem hB0mem,
        card_erase_of_mem (mem_univ B0), card_univ, Fintype.card_coe, hm]
    have hTxS : Tx ∉ S := notMem_erase _ _
    have hmem {T : Large D} (hT : T ∈ S) : T ≠ Tx ∧ T ≠ B0 :=
      ⟨(mem_erase.mp hT).1, (mem_erase.mp (mem_erase.mp hT).2).1⟩
    refine no_clique_through_Tx D S hS hTxS ?_ ?_ ?_ hq
    · intro T hT
      have hcol : Circumstances.c D T ≠ f := by
        intro he
        have hTC : T ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, he⟩
        rw [hC, mem_insert, mem_singleton] at hTC
        exact hTC.elim (hmem hT).1 (hmem hT).2
      exact SubA2Frame.hx_not L _ hcol T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
    · intro T hT
      by_contra h
      have hTD := hDisj h
      by_cases he : T = z
      · exact C00EightColoring.no_disjoint_triple D hm hD (he ▸ hTD) hz
      · exact C00EightColoring.no_disjoint_matching D hm hTD hz hB0.symm hzT.symm (hmem hT).2 he
    · intro T hT U hU _
      by_contra h
      exact C00EightColoring.no_disjoint_matching D hm hD (hDisj h)
        (hmem hT).1.symm (hmem hU).1.symm (hmem hT).2.symm (hmem hU).2.symm
  intro P Q hPT hQT hPQ
  by_contra h
  have hPQd := hDisj h
  by_cases hp : P = B0
  · exact hstar Q hQT (fun hq => hPQ (hp.trans hq.symm)) (hp ▸ hPQd)
  by_cases hq' : Q = B0
  · exact hstar P hPT hp (hq' ▸ hPQd.symm)
  exact C00EightColoring.no_disjoint_matching D hm hD hPQd hPT.symm hQT.symm (Ne.symm hp) (Ne.symm hq')

end C00EightCliques
end

open Finset
open private Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels colorSize from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private smallerCase largeCount quadCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
open C00EightColoring (Large)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D → largeCount D = 8 →
  (∀ a b : Large D, a ≠ SubA2Frame.Tx (Circumstances.labels D) →
    b ≠ SubA2Frame.Tx (Circumstances.labels D) → a ≠ b → (a.1 ∩ b.1).Nonempty) → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D → largeCount D = 9 → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 D hc hs hm
  by_cases h8 : largeCount D = 8
  · exact h1 D hc hs h8 (C00EightCliques.clique_away_from_Tx D h8 hc hs.2.2.2)
  · exact h2 D hc hs (by have := hs.1; omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

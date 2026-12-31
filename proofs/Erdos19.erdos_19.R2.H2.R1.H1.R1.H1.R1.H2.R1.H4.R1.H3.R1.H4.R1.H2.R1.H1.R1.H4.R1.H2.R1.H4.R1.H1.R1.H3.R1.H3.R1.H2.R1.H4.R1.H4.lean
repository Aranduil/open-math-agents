import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Kernel-checked six-colorings for the remaining C00 quad case. -/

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

open private F O Y W W34 w0 w1 w2 wCount yCount use0 wy_of_final noFPairY i0 i1 i2 i3 yLargeCover freeColorLower freeColorNotThree quadYBound quadYBound_of_final from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

namespace C00OProof_NormalizeGeometry

private lemma proper_disjoint (D : Circumstances) {i : I}
    {P Q : ↑(Triples (Circumstances.M D))}
    (hp : P ∈ cblk (Circumstances.c D) i) (hq : Q ∈ cblk (Circumstances.c D) i)
    (hne : P ≠ Q) : Disjoint P.1 Q.1 := by
  rw [disjoint_iff_inter_eq_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact Circumstances.proper D P Q hne h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private lemma sameClass_Y_split (D : Circumstances) (h : finalSubcases D) {f : I} (hf : f ∈ F D)
    {P Q : ↑(Triples (Circumstances.M D))} (hPQ : P ≠ Q)
    (hclass : cblk (Circumstances.c D) f = {P, Q}) :
    (P.1 ∩ Y D).card = 3 ∧ (Q.1 ∩ Y D).card = 3 ∧
      Y D = (P.1 ∩ Y D) ∪ (Q.1 ∩ Y D) ∧ Disjoint (P.1 ∩ Y D) (Q.1 ∩ Y D) := by
  have hdPQ := proper_disjoint D
    (show P ∈ cblk (Circumstances.c D) f by rw [hclass]; simp)
    (show Q ∈ cblk (Circumstances.c D) f by rw [hclass]; simp) hPQ
  have hd : Disjoint (P.1 ∩ Y D) (Q.1 ∩ Y D) :=
    hdPQ.mono inter_subset_left inter_subset_left
  have hY : Y D = (P.1 ∩ Y D) ∪ (Q.1 ∩ Y D) := by
    ext v
    constructor
    · intro hv
      obtain ⟨T, hT, hvT⟩ := yLargeCover D h hf hv
      rw [hclass, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact mem_union_left _ (mem_inter.mpr ⟨hvT, hv⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hvT, hv⟩)
    · intro hv
      exact (mem_union.mp hv).elim (fun hv => (mem_inter.mp hv).2)
        (fun hv => (mem_inter.mp hv).2)
  have hcard : (Y D).card = 6 :=
    (nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  rw [hY, card_union_of_disjoint hd] at hcard
  have hmax (T : ↑(Triples (Circumstances.M D))) : (T.1 ∩ Y D).card ≤ 3 := by
    by_cases hq : T.1.card = 4
    · exact (quadYBound_of_final D h T hq).1
    · have hle : T.1.card ≤ 4 :=
        QuadFrame.maxSize (Circumstances.frame D) T.1
          (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
      exact (card_le_card inter_subset_left).trans (by omega)
  exact ⟨by have := hmax P; have := hmax Q; omega,
    by have := hmax P; have := hmax Q; omega, hY, hd⟩

private lemma oneFromEachHalf (D : Circumstances) (h : finalSubcases D) {f g : I}
    (hf : f ∈ F D) (hg : g ∈ F D) (hfg : f ≠ g) (h3 : csz (Circumstances.c D) g = 3)
    {P Q : ↑(Triples (Circumstances.M D))} (hPQ : P ≠ Q)
    (hclass : cblk (Circumstances.c D) f = {P, Q}) :
    ∀ T ∈ cblk (Circumstances.c D) g,
      (T.1 ∩ (P.1 ∩ Y D)).card = 1 ∧ (T.1 ∩ (Q.1 ∩ Y D)).card = 1 := by
  have hs := sameClass_Y_split D h hf hPQ hclass
  have each (U : ↑(Triples (Circumstances.M D))) (hU : U ∈ cblk (Circumstances.c D) f)
      (hc : (U.1 ∩ Y D).card = 3) :
      ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ (U.1 ∩ Y D)).card = 1 := by
    let C := cblk (Circumstances.c D) g
    let Z := U.1 ∩ Y D
    have hle (T) (ht : T ∈ C) : (T.1 ∩ Z).card ≤ 1 := by
      have hTU : T.1 ≠ U.1 := by
        intro he
        apply hfg
        have ht' : T = U := Subtype.ext he
        exact (mem_filter.mp hU).2.symm.trans (ht' ▸ (mem_filter.mp ht).2)
      have hm (T : ↑(Triples (Circumstances.M D))) :=
        QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
      exact (card_le_card (inter_subset_inter_left inter_subset_left)).trans
        (QuadFrame.linear (Circumstances.frame D) _ (hm T) _ (hm U) hTU)
    have hC : C.card = 3 := h3
    have hsum := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) g C
      (fun T hT => (mem_filter.mp hT).2) ∅ (by simp) Z
    simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hsum
    have hcover : C.biUnion (fun T => T.1 ∩ Z) = Z := by
      ext v; constructor
      · intro hv
        obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hv).2
      · intro hv
        obtain ⟨T, hT, hvT⟩ := yLargeCover D h hg (mem_inter.mp hv).2
        exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hvT, hv⟩⟩
    rw [hcover, hc] at hsum
    intro T ht
    have hT := hle T ht
    have he : ∑ U ∈ C.erase T, (U.1 ∩ Z).card ≤ 2 := by
      calc
        _ ≤ ∑ _U ∈ C.erase T, 1 :=
          sum_le_sum fun U hU => hle U (mem_erase.mp hU).2
        _ = _ := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ht, hC]
    change 3 = ∑ U ∈ C, (U.1 ∩ Z).card at hsum
    rw [← add_sum_erase C _ ht] at hsum
    have hleThree : 3 ≤ (T.1 ∩ Z).card + 2 := by
      calc
        3 = (T.1 ∩ Z).card + ∑ U ∈ C.erase T, (U.1 ∩ Z).card := hsum
        _ ≤ _ := Nat.add_le_add_left he _
    exact le_antisymm hT (Nat.le_of_add_le_add_right (show 1 + 2 ≤ _ + 2 from hleThree))
  have hp : P ∈ cblk (Circumstances.c D) f := by rw [hclass]; simp
  have hq : Q ∈ cblk (Circumstances.c D) f := by rw [hclass]; simp
  exact fun T ht => ⟨each P hp hs.1 T ht, each Q hq hs.2.1 T ht⟩


private lemma classUpper (D : Circumstances) {f : I} (hf : f ≠ i3 D) :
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

set_option maxHeartbeats 800000 in
private lemma paletteSizes (D : Circumstances) (h : finalSubcases D)
    (h2 : colorSize D = 2) (h13 : oneQuadThirteen D) :
    (∀ o ∈ O D, csz (Circumstances.c D) o = 1) ∧
      ∃ f ∈ F D, csz (Circumstances.c D) f = 2 ∧
        (∀ g ∈ F D, g ≠ f → csz (Circumstances.c D) g = 3) := by
  let A := (F D).filter fun j => csz (Circumstances.c D) j = 3
  have hA : A.card = 2 := h.2.2.2.2.1
  obtain ⟨f, hf, hf3⟩ := freeColorNotThree D h
  have hfA : f ∉ A := fun h => hf3 (mem_filter.mp h).2
  have hfU : f ≠ i3 D := fun he => (mem_sdiff.mp hf).2 (by simp [he])
  have hf2 := le_antisymm (by have := classUpper D hfU; omega : csz (Circumstances.c D) f ≤ 2)
    (freeColorLower D h f hf)
  have h01 : i0 D ≠ i1 D := SubA2Frame.hi01 (Circumstances.labels D)
  have h02 : i0 D ≠ i2 D := SubA2Frame.hi02 (Circumstances.labels D)
  have h12 : i1 D ≠ i2 D := SubA2Frame.hi12 (Circumstances.labels D)
  have h30 : i3 D ≠ i0 D := (SubA2Frame.hi03 (Circumstances.labels D)).symm
  have h31 : i3 D ≠ i1 D := (SubA2Frame.hi13 (Circumstances.labels D)).symm
  have h32 : i3 D ≠ i2 D := (SubA2Frame.hi23 (Circumstances.labels D)).symm
  have hF : (F D).card = 3 := by
    have h4 : ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4 := by
      simp [h01, h02, h12, h30, h31, h32]
    change (univ \ {i3 D, i0 D, i1 D, i2 D} : Finset I).card = 3
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hins : insert f A = F D := by
    apply eq_of_subset_of_card_le (insert_subset hf (filter_subset _ _))
    rw [card_insert_of_notMem hfA, hA, hF]
  have hsumA : ∑ i ∈ A, csz (Circumstances.c D) i = 6 := by
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2)]
    rw [sum_const, smul_eq_mul, hA]
  have hsumF : ∑ i ∈ F D, csz (Circumstances.c D) i = 8 := by
    rw [← hins, sum_insert hfA, hf2, hsumA]
  have hsum : ∑ i : I, csz (Circumstances.c D) i = 13 := by
    have hcard : (Triples (Circumstances.M D)).card = 13 := h13.2
    simpa only [csz, cblk, card_attach, hcard] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hsp := suba2_sum_I_split (Circumstances.labels D) (csz (Circumstances.c D))
  have h2' : csz (Circumstances.c D) (i3 D) = 2 := h2
  have hsp' : (∑ i : I, csz (Circumstances.c D) i) =
      (∑ i ∈ F D, csz (Circumstances.c D) i) +
        (∑ i ∈ O D, csz (Circumstances.c D) i) + csz (Circumstances.c D) (i3 D) := by
    have hswap : ({i0 D, i1 D, i2 D, i3 D} : Finset I) =
        {i3 D, i0 D, i1 D, i2 D} := by
      rw [Finset.pair_comm (i2 D) (i3 D), Finset.insert_comm (i1 D) (i3 D),
        Finset.insert_comm (i0 D) (i3 D)]
    change (∑ i : I, csz (Circumstances.c D) i) =
      (∑ i ∈ univ \ {i0 D, i1 D, i2 D, i3 D}, csz (Circumstances.c D) i) +
        (∑ i ∈ O D, csz (Circumstances.c D) i) + csz (Circumstances.c D) (i3 D) at hsp
    rw [hswap] at hsp
    exact hsp
  rw [hsum, hsumF, h2'] at hsp'
  refine ⟨?_, f, hf, hf2, ?_⟩
  · intro o ho
    have hO : (O D).card = 3 := by
      change ({i0 D, i1 D, i2 D} : Finset I).card = 3
      simp [h01, h02, h12]
    have hrest : 2 ≤ ∑ i ∈ (O D).erase o, csz (Circumstances.c D) i := by
      calc
        2 = ∑ _i ∈ (O D).erase o, 1 := by
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ho, hO]
        _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
    rw [← add_sum_erase _ _ ho] at hsp'
    have hpos := Circumstances.nonemptyColors D o
    omega
  · intro g hg hgf
    rw [← hins] at hg
    exact (mem_filter.mp ((mem_insert.mp hg).resolve_left hgf)).2


private noncomputable def halfMap {M : S} (C : Finset ↑(Triples M)) (Z : B)
    (h : ∀ T ∈ C, (T.1 ∩ Z).card = 1) (T : C) : Z :=
  let v := Classical.choose (card_pos.mp (by rw [h T.1 T.2]; decide))
  ⟨v, (mem_inter.mp (Classical.choose_spec (card_pos.mp (by rw [h T.1 T.2]; decide)))).2⟩

private lemma halfMap_mem {M : S} (C : Finset ↑(Triples M)) (Z : B)
    (h : ∀ T ∈ C, (T.1 ∩ Z).card = 1) (T : C) : (halfMap C Z h T).1 ∈ T.1.1 :=
  (mem_inter.mp (Classical.choose_spec (card_pos.mp (by rw [h T.1 T.2]; decide)))).1

private lemma halfMap_injective (D : Circumstances) (g : I) (Z : B)
    (h : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ Z).card = 1) :
    Function.Injective (halfMap (cblk (Circumstances.c D) g) Z h) := by
  intro T U he
  by_contra hne
  have hne' : T.1 ≠ U.1 := fun eq => hne (Subtype.ext eq)
  have hd := proper_disjoint D T.2 U.2 hne'
  have hT := halfMap_mem _ _ h T
  have hU := halfMap_mem _ _ h U
  rw [he] at hT
  exact disjoint_left.mp hd hT hU

private noncomputable def halfEquiv (D : Circumstances) (g : I) (Z : B)
    (h : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ Z).card = 1)
    (hcard : csz (Circumstances.c D) g = Z.card) :
    ↥(cblk (Circumstances.c D) g) ≃ ↥Z := by
  have hF : Fintype.card ↥(cblk (Circumstances.c D) g) = Fintype.card ↥Z := by
    simpa only [Fintype.card_coe, csz] using hcard
  have hinj := halfMap_injective D g Z h
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hF⟩)

private def pairsInColor (D : Circumstances) (f : I) :=
  (Circumstances.A D).filter fun p => p.2 = f

private def quadsInColor (D : Circumstances) (f : I) :=
  (cblk (Circumstances.c D) f).filter fun T => T.1.card = 4

private theorem freeColorUsage (D : Circumstances) {f : I} (hf : f ∈ F D) :
    3 * csz (Circumstances.c D) f + (quadsInColor D f).card +
      2 * (pairsInColor D f).card ≤ 11 := by
  let C := cblk (Circumstances.c D) f
  let P := pairsInColor D f
  let q := quadsInColor D f
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    exact hf'
  have hc := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f
    (univ : Finset V)
  simp only [inter_univ] at hc
  change ((univ : Finset V).filter fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v).card =
    (∑ T ∈ C, T.1.card) + ∑ p ∈ P, p.1.card at hc
  have hsub : ((univ : Finset V).filter fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v) ⊆
      univ.erase (Circumstances.x D) := by
    intro v hv
    exact mem_erase.mpr ⟨fun he => hx (he ▸ (mem_filter.mp hv).2), mem_univ _⟩
  have hcard : ((univ : Finset V).erase (Circumstances.x D)).card = 11 := by simp
  have hle := card_le_card hsub
  rw [hcard, hc] at hle
  have hT (T : ↑(Triples (Circumstances.M D))) :
      T.1.card = 3 + (if T.1.card = 4 then 1 else 0) := by
    have h3 := (mem_filter.mp T.2).2
    have h4 := QuadFrame.maxSize (Circumstances.frame D) T.1
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
    by_cases he : T.1.card = 4
    · simp [he]
    · simp [he]; omega
  have hmass : (∑ T ∈ C, T.1.card) = 3 * C.card + q.card := by
    rw [sum_congr rfl (fun T _ => hT T), sum_add_distrib]
    rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [Nat.mul_comm C.card 3]
    rfl
  have hpair : (∑ p ∈ P, p.1.card) = 2 * P.card := by
    calc
      _ = ∑ _p ∈ P, 2 := sum_congr rfl fun p hp =>
        pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hmass, hpair] at hle
  exact hle


private noncomputable def matching (D : Circumstances) (g : I) (L R : B)
    (hL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hcL : csz (Circumstances.c D) g = L.card)
    (hcR : csz (Circumstances.c D) g = R.card) : ↥L ≃ ↥R :=
  (halfEquiv D g L hL hcL).symm.trans (halfEquiv D g R hR hcR)

private lemma matching_points (D : Circumstances) (g : I) (L R : B)
    (hL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hcL : csz (Circumstances.c D) g = L.card)
    (hcR : csz (Circumstances.c D) g = R.card) (y : L) :
    ∃ T ∈ cblk (Circumstances.c D) g,
      y.1 ∈ T.1 ∧ (matching D g L R hL hR hcL hcR y).1 ∈ T.1 := by
  let e := halfEquiv D g L hL hcL
  let T := e.symm y
  refine ⟨T.1, T.2, ?_, ?_⟩
  · have hh := halfMap_mem _ _ hL T
    change (e T).1 ∈ T.1.1 at hh
    rw [show e T = y from e.apply_symm_apply y] at hh
    exact hh
  · exact halfMap_mem _ _ hR T

private lemma matching_distinct (D : Circumstances) {g h : I} (hgh : g ≠ h) (L R : B)
    (hdisj : Disjoint L R)
    (gL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (gR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hL : ∀ T ∈ cblk (Circumstances.c D) h, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) h, (T.1 ∩ R).card = 1)
    (gcl : csz (Circumstances.c D) g = L.card) (gcr : csz (Circumstances.c D) g = R.card)
    (hcl : csz (Circumstances.c D) h = L.card) (hcr : csz (Circumstances.c D) h = R.card)
    (y : L) :
    matching D g L R gL gR gcl gcr y ≠ matching D h L R hL hR hcl hcr y := by
  intro he
  obtain ⟨T, hT, hyT, hzT⟩ := matching_points D g L R gL gR gcl gcr y
  obtain ⟨U, hU, hyU, hzU⟩ := matching_points D h L R hL hR hcl hcr y
  let z := matching D g L R gL gR gcl gcr y
  have hne : y.1 ≠ z.1 := fun heq => disjoint_left.mp hdisj y.2 (heq.symm ▸ z.2)
  have hTU : T.1 ≠ U.1 := by
    intro heq
    have heq' : T = U := Subtype.ext heq
    exact hgh ((mem_filter.mp hT).2.symm.trans (heq' ▸ (mem_filter.mp hU).2))
  have hL' (T : ↑(Triples (Circumstances.M D))) :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
  have hcard := QuadFrame.linear (Circumstances.frame D) _ (hL' T) _ (hL' U) hTU
  have hy : y.1 ∈ T.1 ∩ U.1 := mem_inter.mpr ⟨hyT, hyU⟩
  have hzU' : z.1 ∈ U.1 := by
    change (matching D g L R gL gR gcl gcr y).1 ∈ U.1
    rw [he]
    exact hzU
  have hz : z.1 ∈ T.1 ∩ U.1 := mem_inter.mpr ⟨hzT, hzU'⟩
  exact hne (card_le_one.mp hcard _ hy _ hz)


private theorem freeClassFull (D : Circumstances) {f : I} (hf : f ∈ F D) :
    W D ∪ Y D ⊆ (univ : Finset V).filter (fun v =>
      f ∈ used (Circumstances.c D) (Circumstances.A D) v) := by
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  intro v hv
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hv with hw | hy
  · exact suba2_full_W012 (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.minimal D) (Circumstances.coverage D) (Circumstances.residualSix D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D)
      (Circumstances.labels D) hw hf'
  · exact suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
      (Circumstances.labels D) hy hf'

private theorem freeClassOnlyWAssigned (D : Circumstances) (h : finalSubcases D)
    {f : I} (hf : f ∈ F D) {p : B × I} (hp : p ∈ pairsInColor D f) :
    p.1 ⊆ W D ∪ W34 D := by
  obtain ⟨hpA, hpf⟩ := mem_filter.mp hp
  have hfx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  intro v hv
  have hvx : v ≠ Circumstances.x D := fun he =>
    hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, he ▸ hv, hpf⟩))
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (pair2 ((Circumstances.valid D).1 _ hpA).1)
  have hpair : (({a, b} : B), f) ∈ Circumstances.A D :=
    (show p = (({a, b} : B), f) from Prod.ext he hpf) ▸ hpA
  have hpair' : (({b, a} : B), f) ∈ Circumstances.A D := by
    rw [Finset.pair_comm b a]
    exact hpair
  have hvY : v ∉ Y D := by
    intro hy
    have hv' : v = a ∨ v = b := by simpa [he] using hv
    rcases hv' with rfl | rfl
    · exact noFPairY D h hf hy hpair
    · exact noFPairY D h hf hy hpair'
  have hxW : v ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) :=
    mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
  rw [SubA2Frame.hWeq (Circumstances.labels D)] at hxW
  simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at hxW ⊢
  tauto


private theorem freeColorFootprint (D : Circumstances) {f : I} (hf : f ∈ F D) :
    let uses := fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v
    6 + ((W D).filter uses).card + ((W34 D).filter uses).card =
      3 * csz (Circumstances.c D) f + (quadsInColor D f).card +
        2 * (pairsInColor D f).card := by
  let uses := fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v
  let score := fun v => if uses v then (1 : Nat) else 0
  have hcard (U : B) : ∑ v ∈ U, score v = (U.filter uses).card := by
    unfold score
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hxNo : ¬ uses (Circumstances.x D) := by
    change f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D)
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hx : score (Circumstances.x D) = 0 := by simp [score, hxNo]
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hyUse :  ∀ y ∈ Y D, uses y := fun y hy => (mem_filter.mp
    (freeClassFull D hf (mem_union_right _ hy))).2
  have hyscore : ∑ v ∈ Y D, score v = 6 := by
    rw [hcard, filter_eq_self.mpr hyUse, hy]
  have hs : ∑ v : V, score v = score (Circumstances.x D) +
      (∑ v ∈ W D, score v) + (∑ v ∈ W34 D, score v) + ∑ v ∈ Y D, score v :=
    suba2_sum_V_split (Circumstances.labels D) score
  rw [hcard univ, hcard (W D), hcard (W34 D), hx, hyscore, zero_add] at hs
  have hcount := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D)
    f (univ : Finset V)
  simp only [inter_univ] at hcount
  change ((univ : Finset V).filter uses).card =
    (∑ T ∈ cblk (Circumstances.c D) f, T.1.card) + ∑ p ∈ pairsInColor D f, p.1.card at hcount
  have hT (T : ↑(Triples (Circumstances.M D))) :
      T.1.card = 3 + (if T.1.card = 4 then 1 else 0) := by
    have h3 := (mem_filter.mp T.2).2
    have h4 := QuadFrame.maxSize (Circumstances.frame D) T.1
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
    by_cases he : T.1.card = 4
    · simp [he]
    · simp [he]; omega
  have hsum : (∑ T ∈ cblk (Circumstances.c D) f, T.1.card) =
      3 * csz (Circumstances.c D) f + (quadsInColor D f).card := by
    rw [sum_congr rfl (fun T _ => hT T), sum_add_distrib]
    rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    unfold csz quadsInColor
    rw [Nat.mul_comm _ 3]
  have hp : (∑ p ∈ pairsInColor D f, p.1.card) = 2 * (pairsInColor D f).card := by
    calc
      _ = ∑ _p ∈ pairsInColor D f, 2 := sum_congr rfl fun p hp =>
        pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hsum, hp] at hcount
  change 6 + ((W D).filter uses).card + ((W34 D).filter uses).card = _
  rw [← hcount, hs]
  ac_rfl

private def assigned0 (D : Circumstances) :=
  ((Circumstances.A D).filter fun p => p.2 = i3 D).card

private lemma countUse0 (D : Circumstances) :
    ((univ : Finset V).filter (use0 D)).card = 3 + wCount D + yCount D := by
  let weight := fun v : V => if use0 D v then (1 : Nat) else 0
  have hcount (S : Finset V) : ∑ v ∈ S, weight v = (S.filter (use0 D)).card := by
    dsimp only [weight]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have huse (v : V) (hv : v ∈ (SubA2Frame.Tx (Circumstances.labels D)).1) : use0 D v :=
    mem_union_left _ (mem_tc.mpr ⟨_, hv, SubA2Frame.hTxc (Circumstances.labels D)⟩)
  have hx : weight (Circumstances.x D) = 1 := by
    have h := huse (Circumstances.x D) (by rw [SubA2Frame.hTx_eq (Circumstances.labels D)]; simp)
    simp [weight, h]
  have hw34 : ∑ v ∈ W34 D, weight v = 2 := by
    have hall : ∀ v ∈ W34 D, use0 D v := by
      intro v hv
      apply huse
      rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
      exact mem_insert_of_mem hv
    rw [hcount, filter_eq_self.mpr hall, card_pair (SubA2Frame.hw34 (Circumstances.labels D))]
  have hs : ∑ v : V, weight v = weight (Circumstances.x D) + (∑ v ∈ W D, weight v) +
      (∑ v ∈ W34 D, weight v) + ∑ v ∈ Y D, weight v :=
    suba2_sum_V_split (Circumstances.labels D) weight
  rw [hcount univ, hx, hw34, hcount (W D), hcount (Y D)] at hs
  change ((univ : Finset V).filter (use0 D)).card = 1 + wCount D + 2 + yCount D at hs
  omega

private def coverageSize (D : Circumstances) : Prop :=
  ∃ b : ↑(Triples (Circumstances.M D)),
    b ≠ SubA2Frame.Tx (Circumstances.labels D) ∧ Circumstances.c D b = i3 D ∧
    3 ≤ b.1.card ∧ b.1.card ≤ 4 ∧ wCount D + yCount D = b.1.card + 2 * assigned0 D

private lemma coverageSize_of_two (D : Circumstances) (h : colorSize D = 2) :
    coverageSize D := by
  let C := cblk (Circumstances.c D) (i3 D)
  let T := SubA2Frame.Tx (Circumstances.labels D)
  have ht : T ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc (Circumstances.labels D)⟩
  obtain ⟨a, b, hab, hc⟩ := card_eq_two.mp (show C.card = 2 from h)
  have hex : ∃ b ≠ T, C = {T, b} := by
    rw [hc, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨b, hab.symm, hc⟩
    · exact ⟨a, hab, hc.trans (Finset.pair_comm _ _)⟩
  obtain ⟨b, hbt, hC⟩ := hex
  have hbc : Circumstances.c D b = i3 D := by
    have hm : b ∈ C := by rw [hC]; simp
    exact (mem_filter.mp hm).2
  have hb3 := (mem_filter.mp b.2).2
  have hb4 := QuadFrame.maxSize (Circumstances.frame D) b.1
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp b.2).1)
  have hT3 : T.1.card = 3 := by
    unfold T
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    have hx3 := (SubA2Frame.hw3x (Circumstances.labels D)).symm
    have hx4 := (SubA2Frame.hw4x (Circumstances.labels D)).symm
    simp [hx3, hx4, SubA2Frame.hw34 (Circumstances.labels D)]
  have hs := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D)
    (i3 D) (univ : Finset V)
  simp only [inter_univ] at hs
  change ((univ : Finset V).filter (use0 D)).card =
    (∑ b ∈ C, b.1.card) +
      (∑ p ∈ (Circumstances.A D).filter (fun p => p.2 = i3 D), p.1.card) at hs
  have hp : (∑ p ∈ (Circumstances.A D).filter (fun p => p.2 = i3 D), p.1.card) =
      2 * assigned0 D := by
    calc
      _ = ∑ _p ∈ (Circumstances.A D).filter (fun p => p.2 = i3 D), 2 := by
        apply sum_congr rfl
        exact fun p hp => pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1
      _ = _ := by simp [assigned0, Nat.mul_comm]
  rw [countUse0 D, hC, sum_pair hbt.symm, hT3, hp] at hs
  exact ⟨b, hbt, hbc, hb3, hb4, by omega⟩


private theorem distinguishedClassShape (D : Circumstances) (hc : colorSize D = 2)
    (h : finalSubcases D) :
    ∃ B0 : ↑(Triples (Circumstances.M D)),
      B0 ≠ SubA2Frame.Tx (Circumstances.labels D) ∧
      Circumstances.c D B0 = i3 D ∧ B0.1.card = 3 ∧
      ((univ : Finset V).filter (use0 D)) =
        (SubA2Frame.Tx (Circumstances.labels D)).1 ∪ B0.1 := by
  obtain ⟨B0, hne, hc0, h3, h4, hcoverage⟩ := coverageSize_of_two D hc
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  have hwy := wy_of_final D h
  have hb : B0.1.card = 3 := by omega
  have hTx : Tx.1.card = 3 := by
    unfold Tx
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    have hx3 := (SubA2Frame.hw3x (Circumstances.labels D)).symm
    have hx4 := (SubA2Frame.hw4x (Circumstances.labels D)).symm
    simp [hx3, hx4, SubA2Frame.hw34 (Circumstances.labels D)]
  have hdisj : Disjoint Tx.1 B0.1 :=
    proper_disjoint D (mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc (Circumstances.labels D)⟩)
      (mem_filter.mpr ⟨mem_attach _ _, hc0⟩) hne.symm
  have hsub : Tx.1 ∪ B0.1 ⊆ ((univ : Finset V).filter (use0 D)) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_tc.mpr ?_)⟩
    rcases mem_union.mp hv with ht | hb
    · exact ⟨Tx, ht, SubA2Frame.hTxc (Circumstances.labels D)⟩
    · exact ⟨B0, hb, hc0⟩
  have hcard : ((univ : Finset V).filter (use0 D)).card ≤ (Tx.1 ∪ B0.1).card := by
    rw [countUse0, card_union_of_disjoint hdisj, hTx, hb]
    omega
  exact ⟨B0, hne, hc0, hb, (eq_of_subset_of_card_le hsub hcard).symm⟩


private theorem quad_two_block_YSplit (D : Circumstances) (h : finalSubcases D)
    {f : I} (hf : f ∈ F D) (h2 : csz (Circumstances.c D) f = 2)
    (Q : ↑(Triples (Circumstances.M D))) (hQ : Q.1.card = 4)
    (hcounts : oneQuadThirteen D) (hc : Circumstances.c D Q = f) :
    (Q.1 ∩ Y D).card = 3 ∧ ∃ T ∈ cblk (Circumstances.c D) f,
      T ≠ Q ∧ T.1 ∩ Y D = Y D \ (Q.1 ∩ Y D) ∧ T.1.card = 3 := by
  have hCQ : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, hc⟩
  obtain ⟨P, T, hPT, hC⟩ := card_eq_two.mp h2
  rw [hC, mem_insert, mem_singleton] at hCQ
  have hCT : ∃ T ≠ Q, cblk (Circumstances.c D) f = {Q, T} := by
    rcases hCQ with rfl | rfl
    · exact ⟨T, hPT.symm, hC⟩
    · exact ⟨P, hPT, hC.trans (Finset.pair_comm _ _)⟩
  obtain ⟨U, hU, hset⟩ := hCT
  have hs := sameClass_Y_split D h hf hU.symm hset
  have hdiff : U.1 ∩ Y D = Y D \ (Q.1 ∩ Y D) := by
    ext v
    constructor
    · intro hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hvQ => disjoint_left.mp hs.2.2.2 hvQ hv⟩
    · intro hv
      have hm := (mem_sdiff.mp hv).1
      rw [hs.2.2.1] at hm
      exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hv).2
  have hUb : U ∈ cblk (Circumstances.c D) f := by rw [hset]; simp
  have hU_card : 3 ≤ U.1.card := (mem_filter.mp U.2).2
  have hU_ub : U.1.card ≤ 4 := QuadFrame.maxSize (Circumstances.frame D) U.1
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp U.2).1)
  refine ⟨hs.1, U, hUb, hU, hdiff, ?_⟩
  by_contra hu
  have hu4 : U.1.card = 4 := by omega
  have hQ4 : Q.1 ∈ (Triples (Circumstances.M D)).filter (fun T => T.card = 4) :=
    mem_filter.mpr ⟨Q.2, hQ⟩
  have hU4 : U.1 ∈ (Triples (Circumstances.M D)).filter (fun T => T.card = 4) :=
    mem_filter.mpr ⟨U.2, hu4⟩
  have hne : Q.1 ≠ U.1 := fun he => hU (Subtype.ext he).symm
  have htwo := card_le_card (insert_subset hQ4 (singleton_subset_iff.mpr hU4))
  rw [card_pair hne] at htwo
  have hone : ((Triples (Circumstances.M D)).filter (fun T => T.card = 4)).card = 1 := hcounts.1
  omega


private theorem oneW_of_free_triple (D : Circumstances) {f : I} (hf : f ∈ F D)
    (L R : B) (hYR : Y D = L ∪ R) (hdisjoint : Disjoint L R)
    {T : ↑(Triples (Circumstances.M D))} (ht : T ∈ cblk (Circumstances.c D) f)
    (hc : T.1.card = 3) (hL : (T.1 ∩ L).card = 1) (hR : (T.1 ∩ R).card = 1) :
    ∃ a ∈ L, ∃ b ∈ R, ∃ w ∈ W D ∪ W34 D, T.1 = {w, a, b} := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hL
  obtain ⟨b, hb⟩ := card_eq_one.mp hR
  have hma : a ∈ T.1 ∩ L := by rw [ha]; simp
  have hmb : b ∈ T.1 ∩ R := by rw [hb]; simp
  have hab : a ≠ b := fun he => disjoint_left.mp hdisjoint
    (mem_inter.mp hma).2 (he.symm ▸ (mem_inter.mp hmb).2)
  have hp : ({a,b} : B) ⊆ T.1 := insert_subset (mem_inter.mp hma).1
    (singleton_subset_iff.mpr (mem_inter.mp hmb).1)
  have hd : (T.1 \ {a,b}).card = 1 := by
    rw [card_sdiff_of_subset hp, hc, card_pair hab]
  obtain ⟨w, hw⟩ := card_eq_one.mp hd
  have hwm : w ∈ T.1 \ {a,b} := by rw [hw]; simp
  have hwT := (mem_sdiff.mp hwm).1
  have hwab := (mem_sdiff.mp hwm).2
  have hTw : T.1 = {w,a,b} := by
    ext v
    constructor
    · intro hv
      by_cases hvab : v ∈ ({a,b} : B)
      · exact mem_insert_of_mem hvab
      · have hh : v ∈ T.1 \ ({a,b} : B) := mem_sdiff.mpr ⟨hv, hvab⟩
        rw [hw, mem_singleton] at hh
        exact mem_insert.mpr (Or.inl hh)
    · intro hv
      exact (mem_insert.mp hv).elim (fun he => he.symm ▸ hwT) (fun h => hp h)
  have hwY : w ∉ Y D := by
    intro hwY
    rw [hYR, mem_union] at hwY
    rcases hwY with hwL | hwR
    · have hm : w ∈ T.1 ∩ L := mem_inter.mpr ⟨hwT, hwL⟩
      rw [ha, mem_singleton] at hm
      exact hwab (mem_insert.mpr (Or.inl hm))
    · have hm : w ∈ T.1 ∩ R := mem_inter.mpr ⟨hwT, hwR⟩
      rw [hb, mem_singleton] at hm
      exact hwab (mem_insert.mpr (Or.inr (mem_singleton.mpr hm)))
  have hfx : f ≠ i3 D := fun he => (mem_sdiff.mp hf).2 (by simp [he])
  have hwx : w ≠ Circumstances.x D := fun he =>
    SubA2Frame.hx_not (Circumstances.labels D) f hfx T ht (he ▸ hwT)
  have hW : w ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) :=
    mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
  rw [SubA2Frame.hWeq (Circumstances.labels D)] at hW
  simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at hW ⊢
  exact ⟨a, (mem_inter.mp hma).2, b, (mem_inter.mp hmb).2, w, by tauto, hTw⟩

private theorem forced_pair_at_quad_W012 (D : Circumstances) (h : finalSubcases D)
    {f g : I} (hf : f ∈ F D) (hg : g ∈ F D) (hfg : f ≠ g)
    (h2 : csz (Circumstances.c D) f = 2) (h3 : csz (Circumstances.c D) g = 3)
    (Q : ↑(Triples (Circumstances.M D))) (_hQ : Q.1.card = 4)
    (hqf : Circumstances.c D Q = f) {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) :
    ∃ z : V, z ∈ W D ∪ W34 D ∧ (({w, z} : B), g) ∈ Circumstances.A D := by
  have hCQ : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, hqf⟩
  obtain ⟨P, U, hPU, hC⟩ := card_eq_two.mp h2
  have hpair : ∃ U ≠ Q, cblk (Circumstances.c D) f = {Q, U} := by
    rw [hC, mem_insert, mem_singleton] at hCQ
    rcases hCQ with rfl | rfl
    · exact ⟨U, hPU.symm, hC⟩
    · exact ⟨P, hPU, hC.trans (Finset.pair_comm _ _)⟩
  obtain ⟨U, hU, hset⟩ := hpair
  have hNoLarge (T : ↑(Triples (Circumstances.M D))) (ht : T ∈ cblk (Circumstances.c D) g) :
      w ∉ T.1 := by
    intro hwT
    have hTc : Circumstances.c D T = g := (mem_filter.mp ht).2
    have he : T.1 ≠ Q.1 := fun he =>
      hfg (hqf.symm.trans ((show T = Q from Subtype.ext he) ▸ hTc))
    have hI := (oneFromEachHalf D h hf hg hfg h3 hU.symm hset T ht).1
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hI]; decide)
    have hvT : v ∈ T.1 := (mem_inter.mp hv).1
    have hvQ : v ∈ Q.1 := (mem_inter.mp (mem_inter.mp hv).2).1
    have hvY : v ∈ Y D := (mem_inter.mp (mem_inter.mp hv).2).2
    have hnv : w ≠ v := by
      intro he
      have hW : w ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) := by
        rw [SubA2Frame.hWeq (Circumstances.labels D)]
        simp only [W, w0, w1, w2, mem_insert, mem_singleton] at hw ⊢
        tauto
      exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (he.symm ▸ hvY))
    have hL := QuadFrame.linear (Circumstances.frame D) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp Q.2).1) he
    exact hnv (card_le_one.mp hL _ (mem_inter.mpr ⟨hwT, hwQ⟩) _ (mem_inter.mpr ⟨hvT, hvQ⟩))
  have hu := (mem_filter.mp (freeClassFull D hg (mem_union_left _ hw))).2
  rcases mem_union.mp hu with ht | hp
  · obtain ⟨T, hwT, hTg⟩ := mem_tc.mp ht
    exact (hNoLarge T (mem_filter.mpr ⟨mem_attach _ _, hTg⟩) hwT).elim
  · obtain ⟨p, hpA, hwp, hpg⟩ := mem_pc.mp hp
    have hpF : p ∈ pairsInColor D g := mem_filter.mpr ⟨hpA, hpg⟩
    have hsub := freeClassOnlyWAssigned D h hg hpF
    obtain ⟨a,b,_, he⟩ := card_eq_two.mp (pair2 ((Circumstances.valid D).1 _ hpA).1)
    have hpa : p = (({a,b} : B), g) := Prod.ext he hpg
    have h' : (({a,b} : B), g) ∈ Circumstances.A D := hpa ▸ hpA
    have he' : w = a ∨ w = b := by simpa [he] using hwp
    rcases he' with rfl | rfl
    · exact ⟨b, hsub (by simp [he]), h'⟩
    · exact ⟨a, hsub (by simp [he]), by simpa only [Finset.pair_comm a w] using h'⟩


/- A three-block free color with an assigned pair uses every point but x.
The assigned pair is unique and its two points are precisely the points
outside its large blocks other than x. -/
private theorem threeClassWithPair (D : Circumstances) {f : I} (hf : f ∈ F D)
    (hc : csz (Circumstances.c D) f = 3) {p : B × I}
    (hp : p ∈ pairsInColor D f) :
    pairsInColor D f = {p} ∧ (quadsInColor D f).card = 0 ∧
      ∀ v : V, v ≠ Circumstances.x D → v ∉ p.1 →
        ∃ T ∈ cblk (Circumstances.c D) f, v ∈ T.1 := by
  have hmass := freeColorUsage D hf
  rw [hc] at hmass
  have hpos := card_pos.mpr ⟨p, hp⟩
  have hP : pairsInColor D f = {p} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    rw [card_singleton]
    omega
  have hq : (quadsInColor D f).card = 0 := by omega
  refine ⟨hP, hq, ?_⟩
  let U := (univ : Finset V).filter fun v =>
    f ∈ used (Circumstances.c D) (Circumstances.A D) v
  have hx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hsub : U ⊆ univ.erase (Circumstances.x D) := by
    intro v hv
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro he
    exact hx (he ▸ (mem_filter.mp hv).2)
  have hsum := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f
    (univ : Finset V)
  simp only [inter_univ] at hsum
  change U.card = (∑ T ∈ cblk (Circumstances.c D) f, T.1.card) +
      ∑ e ∈ pairsInColor D f, e.1.card at hsum
  rw [hP, sum_singleton, pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1] at hsum
  have hlarge : 9 ≤ ∑ T ∈ cblk (Circumstances.c D) f, T.1.card := by
    calc
      9 = ∑ _T ∈ cblk (Circumstances.c D) f, 3 := by
        rw [sum_const, smul_eq_mul, show (cblk (Circumstances.c D) f).card = 3 from hc]
      _ ≤ _ := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hsize : (univ.erase (Circumstances.x D) : Finset V).card = 11 := by simp
  have hU : U = univ.erase (Circumstances.x D) :=
    eq_of_subset_of_card_le hsub (by omega)
  intro v hvx hnv
  have hv : v ∈ U := hU.symm ▸ mem_erase.mpr ⟨hvx, mem_univ v⟩
  rcases mem_union.mp (mem_filter.mp hv).2 with ht | hpair
  · obtain ⟨T, hvT, hTc⟩ := mem_tc.mp ht
    exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hvT⟩
  · obtain ⟨e, he, hve, hef⟩ := mem_pc.mp hpair
    have hm : e ∈ pairsInColor D f := mem_filter.mpr ⟨he, hef⟩
    rw [hP, mem_singleton] at hm
    exact (hnv (hm ▸ hve)).elim


private theorem otherBlock_is_triple (D : Circumstances) (hcounts : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    {T : ↑(Triples (Circumstances.M D))} (hne : T ≠ Q) :
    T.1.card = 3 := by
  have h3 := (mem_filter.mp T.2).2
  have h4 := QuadFrame.maxSize (Circumstances.frame D) T.1
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
  have hQmem : Q.1 ∈ (Triples (Circumstances.M D)).filter (fun s => s.card = 4) :=
    mem_filter.mpr ⟨Q.2, hq⟩
  have hcount : ((Triples (Circumstances.M D)).filter (fun s => s.card = 4)).card = 1 :=
    hcounts.1
  by_contra hne3
  have hTmem : T.1 ∈ (Triples (Circumstances.M D)).filter (fun s => s.card = 4) :=
    mem_filter.mpr ⟨T.2, by omega⟩
  have hle := card_le_card (insert_subset hTmem (singleton_subset_iff.mpr hQmem))
  rw [card_pair (fun he => hne (Subtype.ext he)), hcount] at hle
  omega

private lemma ordinary_block_avoids_pair (D : Circumstances)
    {o : I} {w : V} (hp : (({Circumstances.x D, w} : B), o) ∈ Circumstances.A D)
    {T : ↑(Triples (Circumstances.M D))} (hTc : Circumstances.c D T = o) :
    Circumstances.x D ∉ T.1 ∧ w ∉ T.1 := by
  have hd := (Circumstances.valid D).1 _ hp |>.2 T hTc
  exact ⟨fun hx => disjoint_left.mp hd hx (by simp),
    fun hw => disjoint_left.mp hd hw (by simp)⟩

private lemma distinguished_avoids_W_and_Y (D : Circumstances) :
    Disjoint (SubA2Frame.Tx (Circumstances.labels D)).1 (W D ∪ Y D) := by
  let L := Circumstances.labels D
  have hlo : ({w0 D, w1 D, w2 D, SubA2Frame.w3 L, SubA2Frame.w4 L} : B) =
      univ \ insert (Circumstances.x D) (Y D) := (SubA2Frame.hWeq L).symm
  have hY (v : V) (hv : v ∈ Y D) : v ≠ Circumstances.x D := by
    intro he
    have hx : Circumstances.x D ∈ Y D := he ▸ hv
    exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hYw (v : V) (hv : v ∈ Y D) :
      v ≠ SubA2Frame.w3 L ∧ v ≠ SubA2Frame.w4 L := by
    constructor
    · intro he
      have hw : SubA2Frame.w3 L ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) := by
        rw [← hlo]
        simp
      exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (he ▸ hv))
    · intro he
      have hw : SubA2Frame.w4 L ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) := by
        rw [← hlo]
        simp
      exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (he ▸ hv))
  apply disjoint_left.mpr
  intro v hv hv'
  rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hv
  rcases mem_union.mp hv' with hw | hy
  · have h0 := SubA2Frame.hw0x L
    have h1 := SubA2Frame.hw1x L
    have h2 := SubA2Frame.hw2x L
    have h03 := SubA2Frame.hw03 L
    have h04 := SubA2Frame.hw04 L
    have h13 := SubA2Frame.hw13 L
    have h14 := SubA2Frame.hw14 L
    have h23 := SubA2Frame.hw23 L
    have h24 := SubA2Frame.hw24 L
    simp only [W, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hv.elim h0 (fun h => h.elim h03 h04)
    · exact hv.elim h1 (fun h => h.elim h13 h14)
    · exact hv.elim h2 (fun h => h.elim h23 h24)
  · exact hv.elim (hY v hy) (fun h => h.elim (hYw v hy).1 (hYw v hy).2)

private theorem distinguishedExtra_shape (D : Circumstances) (hc : colorSize D = 2)
    (h : finalSubcases D) :
    ∃ B0 : ↑(Triples (Circumstances.M D)),
      B0 ≠ SubA2Frame.Tx (Circumstances.labels D) ∧
      Circumstances.c D B0 = i3 D ∧ B0.1.card = 3 ∧ B0.1 ⊆ W D ∪ Y D ∧
      (B0.1 ∩ W D).card = wCount D ∧ (B0.1 ∩ Y D).card = yCount D := by
  obtain ⟨B0, hne, hBc, hsize, hcover⟩ := distinguishedClassShape D hc h
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  have hTxX : Circumstances.x D ∈ Tx.1 := by
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    simp
  have hdisj := proper_disjoint D
    (show Tx ∈ cblk (Circumstances.c D) (i3 D) from
      mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc (Circumstances.labels D)⟩)
    (show B0 ∈ cblk (Circumstances.c D) (i3 D) from mem_filter.mpr ⟨mem_attach _ _, hBc⟩)
    hne.symm
  have hsub : B0.1 ⊆ W D ∪ Y D := by
    intro v hv
    by_cases hy : v ∈ Y D
    · exact mem_union_right _ hy
    have hx : v ≠ Circumstances.x D := fun he =>
      disjoint_left.mp hdisj (he.symm ▸ hTxX) hv
    have hw : v ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) :=
      mem_sdiff.mpr ⟨mem_univ _, by simp [hx, hy]⟩
    rw [SubA2Frame.hWeq (Circumstances.labels D)] at hw
    have hTx' : v ∉ Tx.1 := fun ht => disjoint_left.mp hdisj ht hv
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)] at hTx'
    simp only [W, mem_union, mem_insert, mem_singleton] at hw hTx' ⊢
    tauto
  have hcount (U : B) (hU : U ⊆ W D ∪ Y D) :
      B0.1 ∩ U = U.filter (use0 D) := by
    ext v
    have he : use0 D v ↔ v ∈ Tx.1 ∪ B0.1 := by
      have he := Finset.ext_iff.mp hcover v
      simpa only [mem_filter, mem_univ, true_and] using he
    simp only [mem_inter, mem_filter, he, mem_union]
    have hnot : v ∈ U → v ∉ Tx.1 := fun hv ht =>
      disjoint_left.mp (distinguished_avoids_W_and_Y D) ht (hU hv)
    tauto
  exact ⟨B0, hne, hBc, hsize, hsub, congrArg Finset.card (hcount _ subset_union_left),
    congrArg Finset.card (hcount _ subset_union_right)⟩


private lemma Wset_eq (D : Circumstances) :
    W D ∪ W34 D = (univ : B) \ insert (Circumstances.x D) (Y D) := by
  rw [SubA2Frame.hWeq (Circumstances.labels D)]
  ext v
  simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton]
  tauto

private lemma Wset_card (D : Circumstances) : (W D ∪ W34 D).card = 5 := by
  have hX : (insert (Circumstances.x D) (Y D)).card = 7 := by
    have hnot : Circumstances.x D ∉ Y D := fun hx =>
      mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
    have hY : (Y D).card = 6 :=
      (nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
        (Circumstances.residualSix D)
    rw [card_insert_of_notMem hnot, hY]
  rw [Wset_eq D, card_sdiff_of_subset (subset_univ _), hX]
  rfl

/- Each of the three triples has one point outside Y. If the color has an
assigned pair, these three points are the complement of that pair in W. -/
private theorem threeClassWSlots (D : Circumstances) (h : finalSubcases D)
    (hcounts : oneQuadThirteen D) {g : I} (hg : g ∈ F D)
    (h3 : csz (Circumstances.c D) g = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4) (hQg : Circumstances.c D Q ≠ g)
    (L R : B) (hYR : Y D = L ∪ R) (hd : Disjoint L R)
    (hL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    {p : B × I} (hp : p ∈ pairsInColor D g) :
    let Z := (W D ∪ W34 D) \ p.1
    ∃ e : ↥(cblk (Circumstances.c D) g) ≃ ↥Z, ∀ T, (e T).1 ∈ T.1.1 := by
  let Z := (W D ∪ W34 D) \ p.1
  have hpA := (mem_filter.mp hp).1
  have hpg := (mem_filter.mp hp).2
  have hpW := freeClassOnlyWAssigned D h hg hp
  have hZ : Z.card = 3 := by
    dsimp only [Z]
    rw [card_sdiff_of_subset hpW, Wset_card D, pair2 ((Circumstances.valid D).1 _ hpA).1]
  have hWNoY {v : V} (hw : v ∈ W D ∪ W34 D) : v ∉ Y D := by
    rw [Wset_eq D] at hw
    exact fun hy => (mem_sdiff.mp hw).2 (mem_insert_of_mem hy)
  have each (T : ↑(Triples (Circumstances.M D))) (hT : T ∈ cblk (Circumstances.c D) g) :
      (T.1 ∩ Z).card = 1 := by
    have hTg := (mem_filter.mp hT).2
    have hTQ : T ≠ Q := fun he => hQg (he ▸ hTg)
    have hTc := otherBlock_is_triple D hcounts Q hq hTQ
    obtain ⟨a, ha, b, hb, w, hw, hTw⟩ :=
      oneW_of_free_triple D hg L R hYR hd hT hTc (hL T hT) (hR T hT)
    have hdisj := (Circumstances.valid D).1 _ hpA |>.2 T (hTg.trans hpg.symm)
    have hwT : w ∈ T.1 := by rw [hTw]; simp
    have hwZ : w ∈ Z := mem_sdiff.mpr ⟨hw, fun hv => disjoint_left.mp hdisj hwT hv⟩
    have hE : T.1 ∩ Z = {w} := by
      ext v
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hv, hvZ⟩
        have hnY := hWNoY (mem_sdiff.mp hvZ).1
        rw [hTw, mem_insert, mem_insert, mem_singleton] at hv
        rcases hv with he | he | he
        · exact he
        · exact (hnY (hYR.symm ▸ mem_union_left R (he.symm ▸ ha))).elim
        · exact (hnY (hYR.symm ▸ mem_union_right L (he.symm ▸ hb))).elim
      · rintro rfl
        exact ⟨hwT, hwZ⟩
    rw [hE, card_singleton]
  let e := halfEquiv D g Z each (h3.trans hZ.symm)
  exact ⟨e, fun T => halfMap_mem _ _ each T⟩


private def ordinaryW (D : Circumstances) : Fin 3 → V :=
  ![w0 D, w1 D, w2 D]

private def ordinaryColor (D : Circumstances) : Fin 3 → I :=
  ![i0 D, i1 D, i2 D]

private def outerW (D : Circumstances) : Fin 2 → V :=
  ![SubA2Frame.w3 (Circumstances.labels D), SubA2Frame.w4 (Circumstances.labels D)]

private theorem chosen_ordinary_pair (D : Circumstances) (i : Fin 3) :
    (({Circumstances.x D, ordinaryW D i} : B), ordinaryColor D i) ∈ Circumstances.A D := by
  fin_cases i
  · exact SubA2Frame.hp0 (Circumstances.labels D)
  · exact SubA2Frame.hp1 (Circumstances.labels D)
  · exact SubA2Frame.hp2 (Circumstances.labels D)

private theorem ordinaryW_mem (D : Circumstances) (i : Fin 3) : ordinaryW D i ∈ W D := by
  fin_cases i <;> simp [ordinaryW, W]

private theorem outerW_mem (D : Circumstances) (i : Fin 2) : outerW D i ∈ W34 D := by
  fin_cases i <;> simp [outerW, W34]

private theorem ordinaryColor_mem (D : Circumstances) (i : Fin 3) :
    ordinaryColor D i ∈ O D := by
  fin_cases i <;> simp [ordinaryColor, O]

private def WbyGroup (D : Circumstances) : Fin 3 ⊕ Fin 2 → V :=
  Sum.elim (ordinaryW D) (outerW D)

set_option maxHeartbeats 800000 in
private theorem WbyGroup_injective (D : Circumstances) : Function.Injective (WbyGroup D) := by
  let L := Circumstances.labels D
  have h01 := SubA2Frame.hw01 L
  have h02 := SubA2Frame.hw02 L
  have h03 := SubA2Frame.hw03 L
  have h04 := SubA2Frame.hw04 L
  have h12 := SubA2Frame.hw12 L
  have h13 := SubA2Frame.hw13 L
  have h14 := SubA2Frame.hw14 L
  have h23 := SubA2Frame.hw23 L
  have h24 := SubA2Frame.hw24 L
  have h34 := SubA2Frame.hw34 L
  rintro (a | a) (b | b) h <;> fin_cases a <;> fin_cases b <;>
    simp [WbyGroup, ordinaryW, outerW, w0, w1, w2, L, h01, h02, h03, h04, h12, h13, h14,
      h23, h24, h34, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm,
      h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at h ⊢

/- Numbering the quad's ordinary point by zero also permutes the
corresponding ordinary pair colors. The two outer labels stay fixed. -/
private def rootedW (D : Circumstances) (root : Fin 3) : Fin 5 ↪ V :=
  ((finSumFinEquiv (m := 3) (n := 2)).symm.trans
    (Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _))).toEmbedding.trans
      ⟨WbyGroup D, WbyGroup_injective D⟩

private theorem rootedW_mem (D : Circumstances) (root : Fin 3) (j : Fin 5) :
    rootedW D root j ∈ W D ∪ W34 D := by
  let e := ((finSumFinEquiv (m := 3) (n := 2)).symm.trans
    (Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _)))
  change WbyGroup D (e j) ∈ W D ∪ W34 D
  cases e j with
  | inl i => exact mem_union_left _ (ordinaryW_mem D i)
  | inr i => exact mem_union_right _ (outerW_mem D i)


private theorem free_three_classes (D : Circumstances) (h : finalSubcases D) :
    ∃ g ∈ F D, ∃ j ∈ F D, g ≠ j ∧
      csz (Circumstances.c D) g = 3 ∧ csz (Circumstances.c D) j = 3 := by
  let S := (F D).filter fun t => csz (Circumstances.c D) t = 3
  have hS : S.card = 2 := h.2.2.2.2.1
  obtain ⟨g, j, hgj, hset⟩ := card_eq_two.mp hS
  have hg : g ∈ S := by rw [hset]; simp
  have hj : j ∈ S := by rw [hset]; simp
  exact ⟨g, (mem_filter.mp hg).1, j, (mem_filter.mp hj).1, hgj,
    (mem_filter.mp hg).2, (mem_filter.mp hj).2⟩

private theorem assignedPartners_at_W012_quad (D : Circumstances) (h : finalSubcases D)
    {f g j : I} (hf : f ∈ F D) (hg : g ∈ F D) (hj : j ∈ F D) (hgj : g ≠ j)
    (hf2 : csz (Circumstances.c D) f = 2)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q = f) {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) :
    ∃ u ∈ W D ∪ W34 D, ∃ v ∈ W D ∪ W34 D,
      w ≠ u ∧ w ≠ v ∧ u ≠ v ∧
      (({w, u} : B), g) ∈ Circumstances.A D ∧ (({w, v} : B), j) ∈ Circumstances.A D := by
  have hfg : f ≠ g := fun he => by rw [he, hg3] at hf2; omega
  have hfj : f ≠ j := fun he => by rw [he, hj3] at hf2; omega
  obtain ⟨u, hu, hgu⟩ := forced_pair_at_quad_W012 D h hf hg hfg hf2 hg3 Q hq hQf hw hwQ
  obtain ⟨v, hv, hjv⟩ := forced_pair_at_quad_W012 D h hf hj hfj hf2 hj3 Q hq hQf hw hwQ
  have hgu2 := pair2 ((Circumstances.valid D).1 _ hgu).1
  have hjv2 := pair2 ((Circumstances.valid D).1 _ hjv).1
  have hwu : w ≠ u := fun he => by rw [← he] at hgu2; simp at hgu2
  have hwv : w ≠ v := fun he => by rw [← he] at hjv2; simp at hjv2
  have huv : u ≠ v := by
    intro he
    have hne : (({w, u} : B), g) ≠ (({w, v} : B), j) :=
      fun hp => hgj (congrArg Prod.snd hp)
    have hp := ((Circumstances.valid D).2 _ hgu _ hjv hne).1
    exact hp (by rw [he])
  exact ⟨u, hu, v, hv, hwu, hwv, huv, hgu, hjv⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk0 :
    (    ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      b = 1 + a ∧ c = 2 + a) := by
  have cycle_values :     ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      b = 1 + a ∧ c = 2 + a := by
      decide +kernel
  exact cycle_values

private theorem cycle_values :     ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      b = 1 + a ∧ c = 2 + a := seqChk0

/- Two distinct matchings between the three-element halves differ by one
of the two three-cycles. -/
private theorem derangedThree :
    ∀ e : Fin 3 ≃ Fin 3, (∀ i, e i ≠ i) →
      ∃ k : Fin 3, k ≠ 0 ∧ ∀ i, e i = i + k := by
  intro e hn
  have h := cycle_values (e 0) (e 1) (e 2) (hn 0) (hn 1) (hn 2)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (e.injective h))
  refine ⟨e 0, hn 0, ?_⟩
  intro i
  fin_cases i
  · exact (zero_add (e 0)).symm
  · exact h.1
  · exact h.2

private lemma relative_three_cycle {L R : Type} (a b : L ≃ R)
    (hne : ∀ y : L, a y ≠ b y) (label : Fin 3 ≃ L) :
    ∃ k : Fin 3, k ≠ 0 ∧ ∀ i : Fin 3, b (label i) = a (label (i + k)) := by
  let right := label.trans a
  let e := (label.trans b).trans right.symm
  have he (i : Fin 3) : e i ≠ i := by
    intro he
    have h := congrArg right he
    change right (right.symm (b (label i))) = a (label i) at h
    rw [right.apply_symm_apply] at h
    exact hne (label i) h.symm
  obtain ⟨k, hk, hcycle⟩ := derangedThree e he
  refine ⟨k, hk, ?_⟩
  intro i
  have hi := congrArg right (hcycle i)
  change right (right.symm (b (label i))) = a (label (i + k)) at hi
  simpa only [right.apply_symm_apply] using hi


end C00OProof_NormalizeGeometry
end


section
/- Footprints of the free classes when the quad is at an outer vertex
or in a different color class. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private V B I Triples Pairs used csz cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hw34 suba2_color_used_card
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.labels
  Circumstances.proper Circumstances.valid finalSubcases oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F W W34 Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (Wset_eq Wset_card pairsInColor quadsInColor freeClassFull freeColorUsage freeColorFootprint freeClassOnlyWAssigned halfEquiv halfMap_mem oneW_of_free_triple threeClassWSlots threeClassWithPair otherBlock_is_triple)

namespace C00OProof_SlotFootprints

private lemma card_ordinary_W (D : Circumstances) : (W D).card = 3 := by
  let L := Circumstances.labels D
  simp [W, w0, w1, w2, L, SubA2Frame.hw01 L, SubA2Frame.hw02 L, SubA2Frame.hw12 L]

private lemma every_ordinary_uses_free (D : Circumstances) (f : I) (hf : f ∈ F D) :
    ∀ v ∈ W D, f ∈ used (Circumstances.c D) (Circumstances.A D) v :=
  fun v hv => (mem_filter.mp (freeClassFull D hf (mem_union_left _ hv))).2

set_option maxHeartbeats 800000 in
theorem three_triples_no_pair_slots (D : Circumstances)
    {f : I} (hf : f ∈ F D) (h3 : csz (Circumstances.c D) f = 3)
    (hP : pairsInColor D f = ∅)
    (hT : ∀ T ∈ cblk (Circumstances.c D) f, T.1.card = 3)
    (L R : B) (hYR : Y D = L ∪ R) (hd : Disjoint L R)
    (hL : ∀ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ R).card = 1) :
    ∃ e : ↥(cblk (Circumstances.c D) f) ≃ ↥(W D), ∀ T, (e T).1 ∈ T.1.1 := by
  let use := fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v
  have hWu : ∀ v ∈ W D, use v := every_ordinary_uses_free D f hf
  have hq : (quadsInColor D f).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro T hq
    have h3' := hT T (mem_filter.mp hq).1
    have h4 := (mem_filter.mp hq).2
    omega
  have hmass := freeColorFootprint D hf
  change 6 + ((W D).filter use).card + ((W34 D).filter use).card =
    3 * csz (Circumstances.c D) f + (quadsInColor D f).card + 2 * (pairsInColor D f).card at hmass
  rw [filter_eq_self.mpr hWu, card_ordinary_W D, h3, hq, hP, card_empty] at hmass
  have hOut : ((W34 D).filter use).card = 0 := by omega
  have hNoOut (v : V) (hv : v ∈ W34 D) : ¬ use v := by
    intro hu
    have hh : v ∈ (W34 D).filter use := mem_filter.mpr ⟨hv, hu⟩
    rw [card_eq_zero.mp hOut] at hh
    exact notMem_empty _ hh
  have hOnly (T : ↑(Triples (Circumstances.M D))) (ht : T ∈ cblk (Circumstances.c D) f) :
      (T.1 ∩ W D).card = 1 := by
    obtain ⟨a, ha, b, hb, w, hw, hEq⟩ :=
      oneW_of_free_triple D hf L R hYR hd ht (hT T ht) (hL T ht) (hR T ht)
    have hWt : w ∈ T.1 := by rw [hEq]; simp
    have hwu : use w := mem_union_left _ (mem_tc.mpr ⟨T, hWt, (mem_filter.mp ht).2⟩)
    have hwW : w ∈ W D := (mem_union.mp hw).resolve_right (fun h => hNoOut w h hwu)
    have hnY (v : V) (hv : v ∈ W D) : v ∉ Y D := by
      have hvAll : v ∈ W D ∪ W34 D := mem_union_left _ hv
      rw [Wset_eq D] at hvAll
      exact fun he => (mem_sdiff.mp hvAll).2 (mem_insert_of_mem he)
    have hset : T.1 ∩ W D = {w} := by
      ext v
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hv, hvW⟩
        rw [hEq, mem_insert, mem_insert, mem_singleton] at hv
        rcases hv with he | he | he
        · exact he
        · exact (hnY v hvW (hYR.symm ▸ mem_union_left R (he.symm ▸ ha))).elim
        · exact (hnY v hvW (hYR.symm ▸ mem_union_right L (he.symm ▸ hb))).elim
      · rintro rfl
        exact ⟨hWt, hwW⟩
    rw [hset, card_singleton]
  let e := halfEquiv D f (W D) hOnly (h3.trans (card_ordinary_W D).symm)
  exact ⟨e, fun T => halfMap_mem _ _ hOnly T⟩

set_option maxHeartbeats 800000 in
theorem two_class_cover_from_pairs (D : Circumstances) (h : finalSubcases D)
    {f : I} (hf : f ∈ F D) (hf2 : csz (Circumstances.c D) f = 2)
    (hw : ∀ T ∈ cblk (Circumstances.c D) f, Disjoint T.1 (W D)) :
    ∃ u ∈ W34 D, (pairsInColor D f).card = 2 ∧
      (pairsInColor D f).biUnion Prod.fst = (W D ∪ W34 D).erase u := by
  let C := cblk (Circumstances.c D) f
  let P := pairsInColor D f
  have hsum := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f (W D)
  rw [filter_eq_self.mpr (every_ordinary_uses_free D f hf), card_ordinary_W D] at hsum
  change 3 = (∑ T ∈ C, (T.1 ∩ W D).card) + ∑ p ∈ P, (p.1 ∩ W D).card at hsum
  have hzero : ∑ T ∈ C, (T.1 ∩ W D).card = 0 := sum_eq_zero fun T ht => by
    rw [disjoint_iff_inter_eq_empty.mp (hw T ht), card_empty]
  rw [hzero, zero_add] at hsum
  have hpmax : ∑ p ∈ P, (p.1 ∩ W D).card ≤ 2 * P.card := by
    calc
      _ ≤ ∑ _p ∈ P, 2 := sum_le_sum fun p hp =>
        (card_le_card inter_subset_left).trans (pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1).le
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hmass := freeColorUsage D hf
  rw [hf2] at hmass
  change _ + _ + 2 * P.card ≤ 11 at hmass
  have hP : P.card = 2 := by omega
  let Z := P.biUnion Prod.fst
  have hZSub : Z ⊆ W D ∪ W34 D := by
    intro v hv
    obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
    exact freeClassOnlyWAssigned D h hf he hv
  have hZcard : Z.card = 4 := by
    obtain ⟨a, b, hne, hset⟩ := card_eq_two.mp hP
    have ha : a ∈ P := by rw [hset]; simp
    have hb : b ∈ P := by rw [hset]; simp
    have haA := (mem_filter.mp ha).1
    have hbA := (mem_filter.mp hb).1
    have hdisj := ((Circumstances.valid D).2 _ haA _ hbA hne).2
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    change (P.biUnion Prod.fst).card = 4
    rw [hset, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj,
      pair2 ((Circumstances.valid D).1 _ haA).1, pair2 ((Circumstances.valid D).1 _ hbA).1]
  have hWZ : W D ⊆ Z := by
    intro v hv
    rcases mem_union.mp (every_ordinary_uses_free D f hf v hv) with hT | hP
    · obtain ⟨T, hvT, hTc⟩ := mem_tc.mp hT
      exact (disjoint_left.mp (hw T (mem_filter.mpr ⟨mem_attach _ _, hTc⟩)) hvT hv).elim
    · obtain ⟨e, he, hvE, hec⟩ := mem_pc.mp hP
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hec⟩, hvE⟩
  have hOne : ((W D ∪ W34 D) \ Z).card = 1 := by
    rw [card_sdiff_of_subset hZSub, Wset_card D, hZcard]
  obtain ⟨u, hU⟩ := card_eq_one.mp hOne
  have hu : u ∈ (W D ∪ W34 D) \ Z := by rw [hU]; simp
  have hu34 : u ∈ W34 D := (mem_union.mp (mem_sdiff.mp hu).1).resolve_left
    (fun huW => (mem_sdiff.mp hu).2 (hWZ huW))
  refine ⟨u, hu34, hP, eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hu).2 (he ▸ hv), hZSub hv⟩
  · rw [card_erase_of_mem (mem_sdiff.mp hu).1, Wset_card D]
    exact hZcard.ge

set_option maxHeartbeats 800000 in
/- Two disjoint pairs cover W012 and one point of W34. One pair joins
that point to W012, and the other consists of the remaining two W012 points. -/
theorem pair_partition (D : Circumstances) (f : I)
    (hp : (pairsInColor D f).card = 2)
    {omitted outer : V} (hmo : omitted ∈ W34 D) (hou : outer ∈ W34 D) (hne : omitted ≠ outer)
    (hcover : (pairsInColor D f).biUnion Prod.fst = (W D ∪ W34 D).erase omitted) :
    ∃ u ∈ W D, pairsInColor D f = {(({u, outer} : B), f), ((W D).erase u, f)} := by
  let P := pairsInColor D f
  have hW34 : (W34 D).card = 2 := card_pair (SubA2Frame.hw34 (Circumstances.labels D))
  have hW34set : W34 D = {omitted, outer} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hmo (singleton_subset_iff.mpr hou))
      (by rw [card_pair hne, hW34])
  have hout : outer ∈ P.biUnion Prod.fst := by
    change outer ∈ (pairsInColor D f).biUnion Prod.fst
    rw [hcover]
    exact mem_erase.mpr ⟨hne.symm, mem_union_right _ hou⟩
  obtain ⟨a, ha, hoa⟩ := mem_biUnion.mp hout
  have hal := mem_filter.mp ha
  have haP := (Circumstances.valid D).1 _ hal.1 |>.1
  obtain ⟨j, k, hjk, he⟩ := card_eq_two.mp (pair2 haP)
  have hout' : outer = j ∨ outer = k := by simpa [he] using hoa
  have hac : ∃ u, u ≠ outer ∧ a.1 = {u, outer} := by
    rcases hout' with rfl | rfl
    · exact ⟨k, hjk.symm, he.trans (Finset.pair_comm _ _)⟩
    · exact ⟨j, hjk, he⟩
  obtain ⟨u, huO, hau⟩ := hac
  have hu := mem_biUnion.mpr ⟨a, ha, (by rw [hau]; simp : u ∈ a.1)⟩
  change u ∈ (pairsInColor D f).biUnion Prod.fst at hu
  rw [hcover, mem_erase, mem_union, hW34set] at hu
  have huW := hu.2.resolve_right (fun he => by
    simp only [mem_insert, mem_singleton] at he
    exact he.elim hu.1 huO)
  obtain ⟨b, c, hbne, habc⟩ := card_eq_two.mp hp
  have hP : ∃ q ≠ a, P = {a, q} := by
    change P = {b, c} at habc
    rw [habc, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨c, hbne.symm, habc⟩
    · exact ⟨b, hbne, habc.trans (Finset.pair_comm _ _)⟩
  obtain ⟨b, hba, hset⟩ := hP
  have hb : b ∈ P := by rw [hset]; simp
  have hbl := mem_filter.mp hb
  have hbP := (Circumstances.valid D).1 _ hbl.1 |>.1
  have hd := ((Circumstances.valid D).2 _ hal.1 _ hbl.1 hba.symm).2 (hal.2.trans hbl.2.symm)
  have hbw : b.1 ⊆ (W D).erase u := by
    intro v hv
    have hnot : v ∉ a.1 := fun hva => disjoint_left.mp hd hva hv
    have huc : v ∈ P.biUnion Prod.fst := mem_biUnion.mpr ⟨b, hb, hv⟩
    change v ∈ (pairsInColor D f).biUnion Prod.fst at huc
    rw [hcover, mem_erase, mem_union, hW34set] at huc
    have hvO : v ≠ outer := fun he => hnot (he.symm ▸ hoa)
    have hvu : v ≠ u := fun he => hnot (he.symm ▸ (by rw [hau]; simp : u ∈ a.1))
    exact mem_erase.mpr ⟨hvu, huc.2.resolve_right (fun he => by
      simp only [mem_insert, mem_singleton] at he
      exact he.elim huc.1 hvO)⟩
  have hbEq := eq_of_subset_of_card_le hbw (by
    rw [card_erase_of_mem huW, card_ordinary_W D, pair2 hbP])
  refine ⟨u, huW, ?_⟩
  change P = _
  rw [hset, show a = (({u, outer} : B), f) from Prod.ext hau hal.2,
    show b = ((W D).erase u, f) from Prod.ext hbEq hbl.2]

theorem triple_free_classes (D : Circumstances) (h : finalSubcases D) (hn : oneQuadThirteen D)
    {f : I} (hf : f ∈ F D) (hf3 : csz (Circumstances.c D) f = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q ≠ f)
    (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R)
    (hL : ∀ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ R).card = 1) :
    (pairsInColor D f = ∅ ∧
      ∃ e : ↥(cblk (Circumstances.c D) f) ≃ ↥(W D), ∀ T, (e T).1 ∈ T.1.1) ∨
    (∃ p : B × I, pairsInColor D f = {p} ∧
      ∃ e : ↥(cblk (Circumstances.c D) f) ≃ ↥((W D ∪ W34 D) \ p.1),
        ∀ T, (e T).1 ∈ T.1.1) := by
  by_cases hempty : pairsInColor D f = ∅
  · refine Or.inl ⟨hempty, three_triples_no_pair_slots D hf hf3 hempty ?_ L R hYR hLR hL hR⟩
    intro T ht
    exact otherBlock_is_triple D hn Q hq (fun he => hQf (he ▸ (mem_filter.mp ht).2))
  · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hempty
    exact Or.inr ⟨p, (threeClassWithPair D hf hf3 hp).1,
      threeClassWSlots D h hn hf hf3 Q hq hQf L R hYR hLR hL hR hp⟩

end C00OProof_SlotFootprints
end


section
/- When the two-block free color has no quad, its two triples are the
two halves of Y. Its assigned pairs cover W012 and one outer point. -/

open Finset C00OProof_SlotFootprints
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c finalSubcases colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (Wset_eq sameClass_Y_split otherBlock_is_triple pairsInColor)

namespace C00OProof_PlainTwoClass

private structure Shape (D : Circumstances) (f : I) where
  T : ↑(Triples (Circumstances.M D))
  U : ↑(Triples (Circumstances.M D))
  distinct : T ≠ U
  first_color : Circumstances.c D T = f
  second_color : Circumstances.c D U = f
  class_eq : cblk (Circumstances.c D) f = {T, U}
  first_size : T.1.card = 3
  second_size : U.1.card = 3
  split_Y : Y D = T.1 ∪ U.1
  disjoint : Disjoint T.1 U.1
  missingOuter : V
  missing_mem : missingOuter ∈ W34 D
  pair_card : (pairsInColor D f).card = 2
  pair_union : (pairsInColor D f).biUnion Prod.fst = (W D ∪ W34 D).erase missingOuter

theorem extract (D : Circumstances) (h : finalSubcases D) (hn : oneQuadThirteen D)
    {f : I} (hf : f ∈ F D) (hf2 : csz (Circumstances.c D) f = 2)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4) (hQf : Circumstances.c D Q ≠ f) :
    Nonempty (Shape D f) := by
  obtain ⟨T, U, hTU, hclass⟩ := card_eq_two.mp hf2
  have hT : T ∈ cblk (Circumstances.c D) f := by rw [hclass]; simp
  have hU : U ∈ cblk (Circumstances.c D) f := by rw [hclass]; simp
  have hTc := (mem_filter.mp hT).2
  have hUc := (mem_filter.mp hU).2
  have hT3 := otherBlock_is_triple D hn Q hq (fun he => hQf (he ▸ hTc))
  have hU3 := otherBlock_is_triple D hn Q hq (fun he => hQf (he ▸ hUc))
  obtain ⟨hL, hR, hY, hd⟩ := sameClass_Y_split D h hf hTU hclass
  have hT_eq : T.1 ∩ Y D = T.1 := eq_of_subset_of_card_le inter_subset_left (by rw [hT3, hL])
  have hU_eq : U.1 ∩ Y D = U.1 := eq_of_subset_of_card_le inter_subset_left (by rw [hU3, hR])
  rw [hT_eq, hU_eq] at hY hd
  have hnY {v : V} (hv : v ∈ W D) : v ∉ Y D := by
    have hi : v ∈ W D ∪ W34 D := mem_union_left _ hv
    rw [Wset_eq D] at hi
    exact fun he => (mem_sdiff.mp hi).2 (mem_insert_of_mem he)
  have hnone (a : ↑(Triples (Circumstances.M D))) (ha : a ∈ cblk (Circumstances.c D) f) :
      Disjoint a.1 (W D) := by
    apply disjoint_left.mpr
    intro z hz hzW
    apply hnY hzW
    rw [hclass, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (inter_eq_left.mp hT_eq) hz
    · exact (inter_eq_left.mp hU_eq) hz
  obtain ⟨r, hr, hP, hcover⟩ := two_class_cover_from_pairs D h hf hf2 hnone
  exact ⟨⟨T, U, hTU, hTc, hUc, hclass, hT3, hU3, hY, hd, r, hr, hP, hcover⟩⟩

end C00OProof_PlainTwoClass
end


section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00OProof_NormalizedCertificate

private structure Block where
  vertices : Nat
  edges : Nat
  deriving DecidableEq

private def edge (a b : Nat) : Nat := 1 <<< (12 * min a b + max a b)

private def pairMasks (vs : List Nat) : List Nat :=
  vs.flatMap fun u => vs.filterMap fun v => if u < v then some (edge u v) else none

private def block (vs : List Nat) : Block where
  vertices := vs.foldl (fun s v => s ||| (1 <<< v)) 0
  edges := (pairMasks vs).foldl (· ||| ·) 0

private abbrev Raw := List (List Nat) × List (List Nat)

private def W : List Nat := List.range 5
private def W012 : List Nat := List.range 3

private def W34 : List Nat := [3, 4]
private def positivePartners : List Nat := [1, 2, 3, 4]
private def shifts : List Nat := [1, 2]

private def allPairs (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.filterMap fun b => if a < b then some [a, b] else none

private def triplesFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.filterMap fun c =>
    if a < b && b < c then some [a, b, c] else none

private def quadsFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => (triplesFrom xs).filterMap fun bs =>
    if a < bs.head! then some (a :: bs) else none

private def triples : List Block := [
  ⟨7, 0x4006⟩,
  ⟨11, 0x800a⟩,
  ⟨19, 0x10012⟩,
  ⟨35, 0x20022⟩,
  ⟨67, 0x40042⟩,
  ⟨131, 0x80082⟩,
  ⟨259, 0x100102⟩,
  ⟨515, 0x200202⟩,
  ⟨1027, 0x400402⟩,
  ⟨13, 0x800000c⟩,
  ⟨21, 0x10000014⟩,
  ⟨37, 0x20000024⟩,
  ⟨69, 0x40000044⟩,
  ⟨133, 0x80000084⟩,
  ⟨261, 0x100000104⟩,
  ⟨517, 0x200000204⟩,
  ⟨1029, 0x400000404⟩,
  ⟨25, 0x10000000018⟩,
  ⟨41, 0x20000000028⟩,
  ⟨73, 0x40000000048⟩,
  ⟨137, 0x80000000088⟩,
  ⟨265, 0x100000000108⟩,
  ⟨521, 0x200000000208⟩,
  ⟨1033, 0x400000000408⟩,
  ⟨49, 0x20000000000030⟩,
  ⟨81, 0x40000000000050⟩,
  ⟨145, 0x80000000000090⟩,
  ⟨273, 0x100000000000110⟩,
  ⟨529, 0x200000000000210⟩,
  ⟨1041, 0x400000000000410⟩,
  ⟨97, 0x40000000000000060⟩,
  ⟨161, 0x800000000000000a0⟩,
  ⟨289, 0x100000000000000120⟩,
  ⟨545, 0x200000000000000220⟩,
  ⟨1057, 0x400000000000000420⟩,
  ⟨193, 0x800000000000000000c0⟩,
  ⟨321, 0x100000000000000000140⟩,
  ⟨577, 0x200000000000000000240⟩,
  ⟨1089, 0x400000000000000000440⟩,
  ⟨385, 0x100000000000000000000180⟩,
  ⟨641, 0x200000000000000000000280⟩,
  ⟨1153, 0x400000000000000000000480⟩,
  ⟨769, 0x200000000000000000000000300⟩,
  ⟨1281, 0x400000000000000000000000500⟩,
  ⟨1537, 0x400000000000000000000000000600⟩,
  ⟨14, 0x800c000⟩,
  ⟨22, 0x10014000⟩,
  ⟨38, 0x20024000⟩,
  ⟨70, 0x40044000⟩,
  ⟨134, 0x80084000⟩,
  ⟨262, 0x100104000⟩,
  ⟨518, 0x200204000⟩,
  ⟨1030, 0x400404000⟩,
  ⟨26, 0x10000018000⟩,
  ⟨42, 0x20000028000⟩,
  ⟨74, 0x40000048000⟩,
  ⟨138, 0x80000088000⟩,
  ⟨266, 0x100000108000⟩,
  ⟨522, 0x200000208000⟩,
  ⟨1034, 0x400000408000⟩,
  ⟨50, 0x20000000030000⟩,
  ⟨82, 0x40000000050000⟩,
  ⟨146, 0x80000000090000⟩,
  ⟨274, 0x100000000110000⟩,
  ⟨530, 0x200000000210000⟩,
  ⟨1042, 0x400000000410000⟩,
  ⟨98, 0x40000000000060000⟩,
  ⟨162, 0x800000000000a0000⟩,
  ⟨290, 0x100000000000120000⟩,
  ⟨546, 0x200000000000220000⟩,
  ⟨1058, 0x400000000000420000⟩,
  ⟨194, 0x800000000000000c0000⟩,
  ⟨322, 0x100000000000000140000⟩,
  ⟨578, 0x200000000000000240000⟩,
  ⟨1090, 0x400000000000000440000⟩,
  ⟨386, 0x100000000000000000180000⟩,
  ⟨642, 0x200000000000000000280000⟩,
  ⟨1154, 0x400000000000000000480000⟩,
  ⟨770, 0x200000000000000000000300000⟩,
  ⟨1282, 0x400000000000000000000500000⟩,
  ⟨1538, 0x400000000000000000000000600000⟩,
  ⟨28, 0x10018000000⟩,
  ⟨44, 0x20028000000⟩,
  ⟨76, 0x40048000000⟩,
  ⟨140, 0x80088000000⟩,
  ⟨268, 0x100108000000⟩,
  ⟨524, 0x200208000000⟩,
  ⟨1036, 0x400408000000⟩,
  ⟨52, 0x20000030000000⟩,
  ⟨84, 0x40000050000000⟩,
  ⟨148, 0x80000090000000⟩,
  ⟨276, 0x100000110000000⟩,
  ⟨532, 0x200000210000000⟩,
  ⟨1044, 0x400000410000000⟩,
  ⟨100, 0x40000000060000000⟩,
  ⟨164, 0x800000000a0000000⟩,
  ⟨292, 0x100000000120000000⟩,
  ⟨548, 0x200000000220000000⟩,
  ⟨1060, 0x400000000420000000⟩,
  ⟨196, 0x800000000000c0000000⟩,
  ⟨324, 0x100000000000140000000⟩,
  ⟨580, 0x200000000000240000000⟩,
  ⟨1092, 0x400000000000440000000⟩,
  ⟨388, 0x100000000000000180000000⟩,
  ⟨644, 0x200000000000000280000000⟩,
  ⟨1156, 0x400000000000000480000000⟩,
  ⟨772, 0x200000000000000000300000000⟩,
  ⟨1284, 0x400000000000000000500000000⟩,
  ⟨1540, 0x400000000000000000000600000000⟩,
  ⟨56, 0x20030000000000⟩,
  ⟨88, 0x40050000000000⟩,
  ⟨152, 0x80090000000000⟩,
  ⟨280, 0x100110000000000⟩,
  ⟨536, 0x200210000000000⟩,
  ⟨1048, 0x400410000000000⟩,
  ⟨104, 0x40000060000000000⟩,
  ⟨168, 0x800000a0000000000⟩,
  ⟨296, 0x100000120000000000⟩,
  ⟨552, 0x200000220000000000⟩,
  ⟨1064, 0x400000420000000000⟩,
  ⟨200, 0x800000000c0000000000⟩,
  ⟨328, 0x100000000140000000000⟩,
  ⟨584, 0x200000000240000000000⟩,
  ⟨1096, 0x400000000440000000000⟩,
  ⟨392, 0x100000000000180000000000⟩,
  ⟨648, 0x200000000000280000000000⟩,
  ⟨1160, 0x400000000000480000000000⟩,
  ⟨776, 0x200000000000000300000000000⟩,
  ⟨1288, 0x400000000000000500000000000⟩,
  ⟨1544, 0x400000000000000000600000000000⟩,
  ⟨112, 0x40060000000000000⟩,
  ⟨176, 0x800a0000000000000⟩,
  ⟨304, 0x100120000000000000⟩,
  ⟨560, 0x200220000000000000⟩,
  ⟨1072, 0x400420000000000000⟩,
  ⟨208, 0x800000c0000000000000⟩,
  ⟨336, 0x100000140000000000000⟩,
  ⟨592, 0x200000240000000000000⟩,
  ⟨1104, 0x400000440000000000000⟩,
  ⟨400, 0x100000000180000000000000⟩,
  ⟨656, 0x200000000280000000000000⟩,
  ⟨1168, 0x400000000480000000000000⟩,
  ⟨784, 0x200000000000300000000000000⟩,
  ⟨1296, 0x400000000000500000000000000⟩,
  ⟨1552, 0x400000000000000600000000000000⟩,
  ⟨224, 0x800c0000000000000000⟩,
  ⟨352, 0x100140000000000000000⟩,
  ⟨608, 0x200240000000000000000⟩,
  ⟨1120, 0x400440000000000000000⟩,
  ⟨416, 0x100000180000000000000000⟩,
  ⟨672, 0x200000280000000000000000⟩,
  ⟨1184, 0x400000480000000000000000⟩,
  ⟨800, 0x200000000300000000000000000⟩,
  ⟨1312, 0x400000000500000000000000000⟩,
  ⟨1568, 0x400000000000600000000000000000⟩,
  ⟨448, 0x100180000000000000000000⟩,
  ⟨704, 0x200280000000000000000000⟩,
  ⟨1216, 0x400480000000000000000000⟩,
  ⟨832, 0x200000300000000000000000000⟩,
  ⟨1344, 0x400000500000000000000000000⟩,
  ⟨1600, 0x400000000600000000000000000000⟩,
  ⟨896, 0x200300000000000000000000000⟩,
  ⟨1408, 0x400500000000000000000000000⟩,
  ⟨1664, 0x400000600000000000000000000000⟩,
  ⟨1792, 0x400600000000000000000000000000⟩
]

private def quads : List Block := [
  ⟨15, 0x800c00e⟩,
  ⟨23, 0x10014016⟩,
  ⟨39, 0x20024026⟩,
  ⟨71, 0x40044046⟩,
  ⟨135, 0x80084086⟩,
  ⟨263, 0x100104106⟩,
  ⟨519, 0x200204206⟩,
  ⟨1031, 0x400404406⟩,
  ⟨27, 0x1000001801a⟩,
  ⟨43, 0x2000002802a⟩,
  ⟨75, 0x4000004804a⟩,
  ⟨139, 0x8000008808a⟩,
  ⟨267, 0x10000010810a⟩,
  ⟨523, 0x20000020820a⟩,
  ⟨1035, 0x40000040840a⟩,
  ⟨51, 0x20000000030032⟩,
  ⟨83, 0x40000000050052⟩,
  ⟨147, 0x80000000090092⟩,
  ⟨275, 0x100000000110112⟩,
  ⟨531, 0x200000000210212⟩,
  ⟨1043, 0x400000000410412⟩,
  ⟨99, 0x40000000000060062⟩,
  ⟨163, 0x800000000000a00a2⟩,
  ⟨291, 0x100000000000120122⟩,
  ⟨547, 0x200000000000220222⟩,
  ⟨1059, 0x400000000000420422⟩,
  ⟨195, 0x800000000000000c00c2⟩,
  ⟨323, 0x100000000000000140142⟩,
  ⟨579, 0x200000000000000240242⟩,
  ⟨1091, 0x400000000000000440442⟩,
  ⟨387, 0x100000000000000000180182⟩,
  ⟨643, 0x200000000000000000280282⟩,
  ⟨1155, 0x400000000000000000480482⟩,
  ⟨771, 0x200000000000000000000300302⟩,
  ⟨1283, 0x400000000000000000000500502⟩,
  ⟨1539, 0x400000000000000000000000600602⟩,
  ⟨29, 0x1001800001c⟩,
  ⟨45, 0x2002800002c⟩,
  ⟨77, 0x4004800004c⟩,
  ⟨141, 0x8008800008c⟩,
  ⟨269, 0x10010800010c⟩,
  ⟨525, 0x20020800020c⟩,
  ⟨1037, 0x40040800040c⟩,
  ⟨53, 0x20000030000034⟩,
  ⟨85, 0x40000050000054⟩,
  ⟨149, 0x80000090000094⟩,
  ⟨277, 0x100000110000114⟩,
  ⟨533, 0x200000210000214⟩,
  ⟨1045, 0x400000410000414⟩,
  ⟨101, 0x40000000060000064⟩,
  ⟨165, 0x800000000a00000a4⟩,
  ⟨293, 0x100000000120000124⟩,
  ⟨549, 0x200000000220000224⟩,
  ⟨1061, 0x400000000420000424⟩,
  ⟨197, 0x800000000000c00000c4⟩,
  ⟨325, 0x100000000000140000144⟩,
  ⟨581, 0x200000000000240000244⟩,
  ⟨1093, 0x400000000000440000444⟩,
  ⟨389, 0x100000000000000180000184⟩,
  ⟨645, 0x200000000000000280000284⟩,
  ⟨1157, 0x400000000000000480000484⟩,
  ⟨773, 0x200000000000000000300000304⟩,
  ⟨1285, 0x400000000000000000500000504⟩,
  ⟨1541, 0x400000000000000000000600000604⟩,
  ⟨57, 0x20030000000038⟩,
  ⟨89, 0x40050000000058⟩,
  ⟨153, 0x80090000000098⟩,
  ⟨281, 0x100110000000118⟩,
  ⟨537, 0x200210000000218⟩,
  ⟨1049, 0x400410000000418⟩,
  ⟨105, 0x40000060000000068⟩,
  ⟨169, 0x800000a00000000a8⟩,
  ⟨297, 0x100000120000000128⟩,
  ⟨553, 0x200000220000000228⟩,
  ⟨1065, 0x400000420000000428⟩,
  ⟨201, 0x800000000c00000000c8⟩,
  ⟨329, 0x100000000140000000148⟩,
  ⟨585, 0x200000000240000000248⟩,
  ⟨1097, 0x400000000440000000448⟩,
  ⟨393, 0x100000000000180000000188⟩,
  ⟨649, 0x200000000000280000000288⟩,
  ⟨1161, 0x400000000000480000000488⟩,
  ⟨777, 0x200000000000000300000000308⟩,
  ⟨1289, 0x400000000000000500000000508⟩,
  ⟨1545, 0x400000000000000000600000000608⟩,
  ⟨113, 0x40060000000000070⟩,
  ⟨177, 0x800a00000000000b0⟩,
  ⟨305, 0x100120000000000130⟩,
  ⟨561, 0x200220000000000230⟩,
  ⟨1073, 0x400420000000000430⟩,
  ⟨209, 0x800000c00000000000d0⟩,
  ⟨337, 0x100000140000000000150⟩,
  ⟨593, 0x200000240000000000250⟩,
  ⟨1105, 0x400000440000000000450⟩,
  ⟨401, 0x100000000180000000000190⟩,
  ⟨657, 0x200000000280000000000290⟩,
  ⟨1169, 0x400000000480000000000490⟩,
  ⟨785, 0x200000000000300000000000310⟩,
  ⟨1297, 0x400000000000500000000000510⟩,
  ⟨1553, 0x400000000000000600000000000610⟩,
  ⟨225, 0x800c00000000000000e0⟩,
  ⟨353, 0x100140000000000000160⟩,
  ⟨609, 0x200240000000000000260⟩,
  ⟨1121, 0x400440000000000000460⟩,
  ⟨417, 0x1000001800000000000001a0⟩,
  ⟨673, 0x2000002800000000000002a0⟩,
  ⟨1185, 0x4000004800000000000004a0⟩,
  ⟨801, 0x200000000300000000000000320⟩,
  ⟨1313, 0x400000000500000000000000520⟩,
  ⟨1569, 0x400000000000600000000000000620⟩,
  ⟨449, 0x1001800000000000000001c0⟩,
  ⟨705, 0x2002800000000000000002c0⟩,
  ⟨1217, 0x4004800000000000000004c0⟩,
  ⟨833, 0x200000300000000000000000340⟩,
  ⟨1345, 0x400000500000000000000000540⟩,
  ⟨1601, 0x400000000600000000000000000640⟩,
  ⟨897, 0x200300000000000000000000380⟩,
  ⟨1409, 0x400500000000000000000000580⟩,
  ⟨1665, 0x400000600000000000000000000680⟩,
  ⟨1793, 0x400600000000000000000000000700⟩,
  ⟨30, 0x1001801c000⟩,
  ⟨46, 0x2002802c000⟩,
  ⟨78, 0x4004804c000⟩,
  ⟨142, 0x8008808c000⟩,
  ⟨270, 0x10010810c000⟩,
  ⟨526, 0x20020820c000⟩,
  ⟨1038, 0x40040840c000⟩,
  ⟨54, 0x20000030034000⟩,
  ⟨86, 0x40000050054000⟩,
  ⟨150, 0x80000090094000⟩,
  ⟨278, 0x100000110114000⟩,
  ⟨534, 0x200000210214000⟩,
  ⟨1046, 0x400000410414000⟩,
  ⟨102, 0x40000000060064000⟩,
  ⟨166, 0x800000000a00a4000⟩,
  ⟨294, 0x100000000120124000⟩,
  ⟨550, 0x200000000220224000⟩,
  ⟨1062, 0x400000000420424000⟩,
  ⟨198, 0x800000000000c00c4000⟩,
  ⟨326, 0x100000000000140144000⟩,
  ⟨582, 0x200000000000240244000⟩,
  ⟨1094, 0x400000000000440444000⟩,
  ⟨390, 0x100000000000000180184000⟩,
  ⟨646, 0x200000000000000280284000⟩,
  ⟨1158, 0x400000000000000480484000⟩,
  ⟨774, 0x200000000000000000300304000⟩,
  ⟨1286, 0x400000000000000000500504000⟩,
  ⟨1542, 0x400000000000000000000600604000⟩,
  ⟨58, 0x20030000038000⟩,
  ⟨90, 0x40050000058000⟩,
  ⟨154, 0x80090000098000⟩,
  ⟨282, 0x100110000118000⟩,
  ⟨538, 0x200210000218000⟩,
  ⟨1050, 0x400410000418000⟩,
  ⟨106, 0x40000060000068000⟩,
  ⟨170, 0x800000a00000a8000⟩,
  ⟨298, 0x100000120000128000⟩,
  ⟨554, 0x200000220000228000⟩,
  ⟨1066, 0x400000420000428000⟩,
  ⟨202, 0x800000000c00000c8000⟩,
  ⟨330, 0x100000000140000148000⟩,
  ⟨586, 0x200000000240000248000⟩,
  ⟨1098, 0x400000000440000448000⟩,
  ⟨394, 0x100000000000180000188000⟩,
  ⟨650, 0x200000000000280000288000⟩,
  ⟨1162, 0x400000000000480000488000⟩,
  ⟨778, 0x200000000000000300000308000⟩,
  ⟨1290, 0x400000000000000500000508000⟩,
  ⟨1546, 0x400000000000000000600000608000⟩,
  ⟨114, 0x40060000000070000⟩,
  ⟨178, 0x800a00000000b0000⟩,
  ⟨306, 0x100120000000130000⟩,
  ⟨562, 0x200220000000230000⟩,
  ⟨1074, 0x400420000000430000⟩,
  ⟨210, 0x800000c00000000d0000⟩,
  ⟨338, 0x100000140000000150000⟩,
  ⟨594, 0x200000240000000250000⟩,
  ⟨1106, 0x400000440000000450000⟩,
  ⟨402, 0x100000000180000000190000⟩,
  ⟨658, 0x200000000280000000290000⟩,
  ⟨1170, 0x400000000480000000490000⟩,
  ⟨786, 0x200000000000300000000310000⟩,
  ⟨1298, 0x400000000000500000000510000⟩,
  ⟨1554, 0x400000000000000600000000610000⟩,
  ⟨226, 0x800c00000000000e0000⟩,
  ⟨354, 0x100140000000000160000⟩,
  ⟨610, 0x200240000000000260000⟩,
  ⟨1122, 0x400440000000000460000⟩,
  ⟨418, 0x1000001800000000001a0000⟩,
  ⟨674, 0x2000002800000000002a0000⟩,
  ⟨1186, 0x4000004800000000004a0000⟩,
  ⟨802, 0x200000000300000000000320000⟩,
  ⟨1314, 0x400000000500000000000520000⟩,
  ⟨1570, 0x400000000000600000000000620000⟩,
  ⟨450, 0x1001800000000000001c0000⟩,
  ⟨706, 0x2002800000000000002c0000⟩,
  ⟨1218, 0x4004800000000000004c0000⟩,
  ⟨834, 0x200000300000000000000340000⟩,
  ⟨1346, 0x400000500000000000000540000⟩,
  ⟨1602, 0x400000000600000000000000640000⟩,
  ⟨898, 0x200300000000000000000380000⟩,
  ⟨1410, 0x400500000000000000000580000⟩,
  ⟨1666, 0x400000600000000000000000680000⟩,
  ⟨1794, 0x400600000000000000000000700000⟩,
  ⟨60, 0x20030038000000⟩,
  ⟨92, 0x40050058000000⟩,
  ⟨156, 0x80090098000000⟩,
  ⟨284, 0x100110118000000⟩,
  ⟨540, 0x200210218000000⟩,
  ⟨1052, 0x400410418000000⟩,
  ⟨108, 0x40000060068000000⟩,
  ⟨172, 0x800000a00a8000000⟩,
  ⟨300, 0x100000120128000000⟩,
  ⟨556, 0x200000220228000000⟩,
  ⟨1068, 0x400000420428000000⟩,
  ⟨204, 0x800000000c00c8000000⟩,
  ⟨332, 0x100000000140148000000⟩,
  ⟨588, 0x200000000240248000000⟩,
  ⟨1100, 0x400000000440448000000⟩,
  ⟨396, 0x100000000000180188000000⟩,
  ⟨652, 0x200000000000280288000000⟩,
  ⟨1164, 0x400000000000480488000000⟩,
  ⟨780, 0x200000000000000300308000000⟩,
  ⟨1292, 0x400000000000000500508000000⟩,
  ⟨1548, 0x400000000000000000600608000000⟩,
  ⟨116, 0x40060000070000000⟩,
  ⟨180, 0x800a00000b0000000⟩,
  ⟨308, 0x100120000130000000⟩,
  ⟨564, 0x200220000230000000⟩,
  ⟨1076, 0x400420000430000000⟩,
  ⟨212, 0x800000c00000d0000000⟩,
  ⟨340, 0x100000140000150000000⟩,
  ⟨596, 0x200000240000250000000⟩,
  ⟨1108, 0x400000440000450000000⟩,
  ⟨404, 0x100000000180000190000000⟩,
  ⟨660, 0x200000000280000290000000⟩,
  ⟨1172, 0x400000000480000490000000⟩,
  ⟨788, 0x200000000000300000310000000⟩,
  ⟨1300, 0x400000000000500000510000000⟩,
  ⟨1556, 0x400000000000000600000610000000⟩,
  ⟨228, 0x800c00000000e0000000⟩,
  ⟨356, 0x100140000000160000000⟩,
  ⟨612, 0x200240000000260000000⟩,
  ⟨1124, 0x400440000000460000000⟩,
  ⟨420, 0x1000001800000001a0000000⟩,
  ⟨676, 0x2000002800000002a0000000⟩,
  ⟨1188, 0x4000004800000004a0000000⟩,
  ⟨804, 0x200000000300000000320000000⟩,
  ⟨1316, 0x400000000500000000520000000⟩,
  ⟨1572, 0x400000000000600000000620000000⟩,
  ⟨452, 0x1001800000000001c0000000⟩,
  ⟨708, 0x2002800000000002c0000000⟩,
  ⟨1220, 0x4004800000000004c0000000⟩,
  ⟨836, 0x200000300000000000340000000⟩,
  ⟨1348, 0x400000500000000000540000000⟩,
  ⟨1604, 0x400000000600000000000640000000⟩,
  ⟨900, 0x200300000000000000380000000⟩,
  ⟨1412, 0x400500000000000000580000000⟩,
  ⟨1668, 0x400000600000000000000680000000⟩,
  ⟨1796, 0x400600000000000000000700000000⟩,
  ⟨120, 0x40060070000000000⟩,
  ⟨184, 0x800a00b0000000000⟩,
  ⟨312, 0x100120130000000000⟩,
  ⟨568, 0x200220230000000000⟩,
  ⟨1080, 0x400420430000000000⟩,
  ⟨216, 0x800000c00d0000000000⟩,
  ⟨344, 0x100000140150000000000⟩,
  ⟨600, 0x200000240250000000000⟩,
  ⟨1112, 0x400000440450000000000⟩,
  ⟨408, 0x100000000180190000000000⟩,
  ⟨664, 0x200000000280290000000000⟩,
  ⟨1176, 0x400000000480490000000000⟩,
  ⟨792, 0x200000000000300310000000000⟩,
  ⟨1304, 0x400000000000500510000000000⟩,
  ⟨1560, 0x400000000000000600610000000000⟩,
  ⟨232, 0x800c00000e0000000000⟩,
  ⟨360, 0x100140000160000000000⟩,
  ⟨616, 0x200240000260000000000⟩,
  ⟨1128, 0x400440000460000000000⟩,
  ⟨424, 0x1000001800001a0000000000⟩,
  ⟨680, 0x2000002800002a0000000000⟩,
  ⟨1192, 0x4000004800004a0000000000⟩,
  ⟨808, 0x200000000300000320000000000⟩,
  ⟨1320, 0x400000000500000520000000000⟩,
  ⟨1576, 0x400000000000600000620000000000⟩,
  ⟨456, 0x1001800000001c0000000000⟩,
  ⟨712, 0x2002800000002c0000000000⟩,
  ⟨1224, 0x4004800000004c0000000000⟩,
  ⟨840, 0x200000300000000340000000000⟩,
  ⟨1352, 0x400000500000000540000000000⟩,
  ⟨1608, 0x400000000600000000640000000000⟩,
  ⟨904, 0x200300000000000380000000000⟩,
  ⟨1416, 0x400500000000000580000000000⟩,
  ⟨1672, 0x400000600000000000680000000000⟩,
  ⟨1800, 0x400600000000000000700000000000⟩,
  ⟨240, 0x800c00e0000000000000⟩,
  ⟨368, 0x100140160000000000000⟩,
  ⟨624, 0x200240260000000000000⟩,
  ⟨1136, 0x400440460000000000000⟩,
  ⟨432, 0x1000001801a0000000000000⟩,
  ⟨688, 0x2000002802a0000000000000⟩,
  ⟨1200, 0x4000004804a0000000000000⟩,
  ⟨816, 0x200000000300320000000000000⟩,
  ⟨1328, 0x400000000500520000000000000⟩,
  ⟨1584, 0x400000000000600620000000000000⟩,
  ⟨464, 0x1001800001c0000000000000⟩,
  ⟨720, 0x2002800002c0000000000000⟩,
  ⟨1232, 0x4004800004c0000000000000⟩,
  ⟨848, 0x200000300000340000000000000⟩,
  ⟨1360, 0x400000500000540000000000000⟩,
  ⟨1616, 0x400000000600000640000000000000⟩,
  ⟨912, 0x200300000000380000000000000⟩,
  ⟨1424, 0x400500000000580000000000000⟩,
  ⟨1680, 0x400000600000000680000000000000⟩,
  ⟨1808, 0x400600000000000700000000000000⟩,
  ⟨480, 0x1001801c0000000000000000⟩,
  ⟨736, 0x2002802c0000000000000000⟩,
  ⟨1248, 0x4004804c0000000000000000⟩,
  ⟨864, 0x200000300340000000000000000⟩,
  ⟨1376, 0x400000500540000000000000000⟩,
  ⟨1632, 0x400000000600640000000000000000⟩,
  ⟨928, 0x200300000380000000000000000⟩,
  ⟨1440, 0x400500000580000000000000000⟩,
  ⟨1696, 0x400000600000680000000000000000⟩,
  ⟨1824, 0x400600000000700000000000000000⟩,
  ⟨960, 0x200300380000000000000000000⟩,
  ⟨1472, 0x400500580000000000000000000⟩,
  ⟨1728, 0x400000600680000000000000000000⟩,
  ⟨1856, 0x400600000700000000000000000000⟩,
  ⟨1920, 0x400600700000000000000000000000⟩
]

private def permutations3 {α : Type} : List α → List (List α)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => []

private def associate (slots : List (List Nat)) (shift : Nat) : List (List Nat) :=
  slots.zipIdx.map fun (ws, j) => ws ++ [5 + j, 8 + (j + shift) % 3]

private def Tx : List Nat := [3, 4, 11]
private def xEdges : List (List Nat) := (List.range 3 ++ List.range' 5 6).map fun v => [v, 11]

private def rawW012 : List Raw :=
  positivePartners.flatMap fun u =>
    (positivePartners.erase u).flatMap fun v =>
      shifts.flatMap fun shift =>
        (permutations3 ((positivePartners.erase v).map List.singleton)).map fun vs =>
          (associate ((positivePartners.erase u).map List.singleton) 0 ++
            associate vs shift ++ [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u], [0, v]])

private def rootPairs (u : Option Nat) : List (List Nat) :=
  match u with
  | none => []
  | some u => [[u, 3]]

private def slotsAt34 (u : Option Nat) : List (List Nat) :=
  (match u with
   | none => W012
   | some u => (W012.erase u) ++ [4]).map List.singleton

private def W34Partners : List (Option Nat) := none :: W012.map some

private def rawW34 : List Raw :=
  W34Partners.flatMap fun u =>
    W34Partners.flatMap fun v =>
      if u.isSome && u == v then []
      else shifts.flatMap fun shift =>
        (permutations3 (slotsAt34 v)).flatMap fun vs =>
          W012.map fun j =>
            (associate (slotsAt34 u) 0 ++ associate vs shift ++
              [[3, 5, 6, 7], [8, 9, 10], Tx],
             rootPairs u ++ rootPairs v ++ [[j, 4], W012.erase j])

private abbrev SlotChoice := List (List Nat) × List (List Nat)

private def ordinarySlots : List SlotChoice :=
  ((W012.map List.singleton), []) ::
    ((allPairs W).filter (· != W34)).map fun p =>
      ((W.filter (· ∉ p)).map List.singleton, [p])

private def quadSlots : List SlotChoice :=
  W34.flatMap fun r =>
    let points := W012 ++ [r]
    (allPairs points).map fun pair =>
      let groups := pair :: (points.filter (· ∉ pair)).map List.singleton
      (groups.mergeSort (fun a b => a.head! ≤ b.head!), [])

private def rawOutside (quadInO : Bool) : List Raw :=
  (if quadInO then ordinarySlots else quadSlots).flatMap fun (a, ea) =>
    ordinarySlots.flatMap fun (b, eb) =>
      shifts.flatMap fun shift =>
        (permutations3 b).flatMap fun vs =>
          W34.flatMap fun r =>
            W012.map fun u =>
              (associate a 0 ++ associate vs shift ++ [[5, 6, 7], [8, 9, 10], Tx],
                ea ++ eb ++ [[u, r], W012.erase u])

private def unionEdges (bs : List Block) : Option Nat :=
  bs.foldlM (fun acc b => if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk1 :
    (triples = (triplesFrom (List.range 11)).map block) := by
  have triples_eq : triples = (triplesFrom (List.range 11)).map block := by
      decide +kernel
  exact triples_eq

private theorem triples_eq : triples = (triplesFrom (List.range 11)).map block := seqChk1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk2 :
    (quads = (quadsFrom (List.range 11)).map block) := by
  have quads_eq : quads = (quadsFrom (List.range 11)).map block := by
      decide +kernel
  exact quads_eq

private theorem quads_eq : quads = (quadsFrom (List.range 11)).map block := seqChk2

private structure State where
  fixed : Array Nat
  forbidden : Nat
  quadInO : Bool
  deriving DecidableEq

private def mkState (quadInO : Bool) (r : Raw) : Option State :=
  let blocks := r.1.map block
  (unionEdges (blocks ++ (r.2 ++ xEdges).map block)).map fun pairs =>
    ⟨(blocks.map (·.vertices)).toArray, pairs, quadInO⟩

private def states : List State :=
  rawW012.filterMap (mkState false) ++ rawW34.filterMap (mkState false) ++
    (rawOutside false).filterMap (mkState false) ++ (rawOutside true).filterMap (mkState true)

private def disjoint (a b : Nat) : Bool := a &&& b == 0


private inductive Mode where
  | quadW012
  | quadW34
  | quadF3
  | quadO

private def Mode.raw : Mode → List Raw
  | .quadW012 => rawW012
  | .quadW34 => rawW34
  | .quadF3 => rawOutside false
  | .quadO => rawOutside true

private def Mode.quadInO : Mode → Bool
  | .quadO => true
  | _ => false

private theorem generated_state {mode : Mode} {raw : Raw} {state : State}
    (hr : raw ∈ mode.raw) (hstate : mkState mode.quadInO raw = some state) :
    state ∈ states := by
  have h := List.mem_filterMap.mpr ⟨raw, hr, hstate⟩
  cases mode <;> simp [states, Mode.raw, Mode.quadInO] at h ⊢ <;> grind

private theorem mergeEdgeMasks_exists (bs : List Block) (acc : Nat)
    (hdisj : bs.Pairwise fun a b => a.edges &&& b.edges = 0)
    (ha : ∀ b ∈ bs, acc &&& b.edges = 0) :
    ∃ k, bs.foldlM (m := Option) (fun acc b =>
      if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc = some k := by
  induction bs generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a tail ih =>
    have hta := (List.pairwise_cons.mp hdisj).1
    have htail := (List.pairwise_cons.mp hdisj).2
    have hacc : ∀ b ∈ tail, (acc ||| a.edges) &&& b.edges = 0 := by
      intro b hb
      rw [Nat.and_or_distrib_right, ha b (by simp [hb]), hta b hb]
      rfl
    obtain ⟨k, hk⟩ := ih (acc ||| a.edges) htail hacc
    refine ⟨k, ?_⟩
    simpa [List.foldlM_cons, ha a (by simp)] using hk

private theorem fold_or_test (xs : List Nat) (acc i : Nat) :
    (xs.foldl (· ||| ·) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ n ∈ xs, n.testBit i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tail ih =>
    simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    grind

private theorem edge_test (vs : List Nat) (i : Nat) :
    (block vs).edges.testBit i = true ↔
      ∃ u ∈ vs, ∃ v ∈ vs, u < v ∧ 12 * u + v = i := by
  change ((pairMasks vs).foldl (· ||| ·) 0).testBit i = true ↔ _
  rw [fold_or_test]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, pairMasks, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro ⟨n, ⟨u, hu, v, hv, he⟩, ht⟩
    split at he
    · rename_i h
      obtain rfl := Option.some.inj he
      simp [edge, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h),
        Nat.one_shiftLeft, Nat.testBit_two_pow] at ht
      exact ⟨u, hu, v, hv, h, ht⟩
    · contradiction
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨edge u v, ⟨u, hu, v, hv, by simp [huv]⟩, ?_⟩
    simp [edge, Nat.min_eq_left (Nat.le_of_lt huv), Nat.max_eq_right (Nat.le_of_lt huv),
      Nat.one_shiftLeft]

private theorem linear_masks {a b : List Nat}
    (ha : ∀ v ∈ a, v < 12) (hb : ∀ v ∈ b, v < 12)
    (hlinear : ∀ u ∈ a, ∀ v ∈ a, u ∈ b → v ∈ b → u = v) :
    (block a).edges &&& (block b).edges = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hh : ((block a).edges.testBit i && (block b).edges.testBit i) = true
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨ha', hb'⟩ := hh
    obtain ⟨u, hu, v, hv, huv, he⟩ := (edge_test a i).mp ha'
    obtain ⟨w, hw, z, hz, _, hz'⟩ := (edge_test b i).mp hb'
    have hv12 := ha v hv
    have hz12 := hb z hz
    have hu' : u = w := by omega
    have hv' : v = z := by omega
    have hEq := hlinear u hu v hv (hu'.symm ▸ hw) (hv'.symm ▸ hz)
    omega
  · exact Bool.eq_false_iff.mpr hh

private theorem fold_vertices_test (vs : List Nat) (acc n : Nat) :
    (vs.foldl (fun s v => s ||| (1 <<< v)) acc).testBit n =
      (acc.testBit n || vs.contains n) := by
  induction vs generalizing acc with
  | nil => simp
  | cons v tail ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, List.contains_cons]
    by_cases hv : v = n
    · subst v
      simp
    · have hn : n ≠ v := fun he => hv he.symm
      rw [Nat.testBit_two_pow_of_ne hv]
      have hbeq : (n == v) = false := by simp [hn]
      rw [hbeq, Bool.or_false, Bool.false_or]

private theorem block_disjoint_sound {a b : List Nat}
    (h : ((block a).vertices &&& (block b).vertices) = 0) :
    ∀ v ∈ a, v ∉ b := by
  intro v ha hb
  have ha' : (block a).vertices.testBit v = true := by
    simp [block, fold_vertices_test, ha]
  have hb' : (block b).vertices.testBit v = true := by
    simp [block, fold_vertices_test, hb]
  have hh := congrArg (fun z : Nat => z.testBit v) h
  simp [Nat.testBit_and, ha', hb'] at hh

private def eligible (state : State) (bs : List Block) : List Block :=
  bs.filter fun b => disjoint state.forbidden b.edges

private def ordinaryAt (bs : List Block) (v : Nat) : List Block :=
  bs.filter fun b => disjoint b.vertices (1 <<< v)

private def extraClass (bs : List Block) : List Block :=
  bs.filter fun b =>
    let w := b.vertices &&& 7
    disjoint b.vertices 24 && w != 0 && w != 7

private def colorings : List (Array Nat) := [
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 4, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 0, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 1, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 2, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 5, 2, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 5, 3, 4],
  #[0, 1, 1, 2, 2, 2, 3, 3, 2, 0, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 4, 2]
]

private def required (color : Array Nat) : List (Nat × Nat) :=
  (List.range 13).flatMap fun a => (List.range 13).filterMap fun b =>
    if a < b && (getElem! color (a)) == (getElem! color (b)) then some (a, b) else none

private def requirements : List (List (Nat × Nat)) := [
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (11, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 10)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 11)],
  [(0, 1), (0, 2), (0, 8), (1, 2), (1, 8), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 10), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 10), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 11), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 11), (8, 12)],
  [(0, 9), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (10, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 12), (7, 8), (7, 9), (8, 9), (10, 11)]
]

private def fitPairs (vs : Array Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun (i, j) => disjoint (getElem! vs (i)) (getElem! vs (j))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk3 :
    (requirements = colorings.map required) := by
  have requirements_eq : requirements = colorings.map required := by
      decide +kernel
  exact requirements_eq

private theorem requirements_eq : requirements = colorings.map required := seqChk3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk4 :
    (colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((getElem! c (i)) < 6))) = true) := by
  have colorsRange : colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((getElem! c (i)) < 6))) = true := by decide +kernel
  exact colorsRange

private theorem colorsRange : colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((getElem! c (i)) < 6))) = true := seqChk4

private def paint (c : Array Nat) (hc : c ∈ colorings) (i : Fin 13) : Fin 6 :=
  ⟨(getElem! c (i.val)), of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp colorsRange c hc) i.val
      (List.mem_range.mpr i.isLt))⟩

private theorem required_mem {c : Array Nat} {a b : Fin 13}
    (hab : a < b) (hc : (getElem! c (a.val)) = (getElem! c (b.val))) :
    (a.val, b.val) ∈ required c := by
  apply List.mem_flatMap.mpr
  refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
  have hab' : (a.val : Nat) < b.val := hab
  simp [hab', hc]

theorem paint_sound {vs c : Array Nat} (hc : c ∈ colorings)
    (h : fitPairs vs (required c) = true) (a b : Fin 13) (hne : a ≠ b)
    (heq : paint c hc a = paint c hc b) : (getElem! vs (a.val)) &&& (getElem! vs (b.val)) = 0 := by
  have hEq : (getElem! c (a.val)) = (getElem! c (b.val)) := congrArg Fin.val heq
  have hn : a.val ≠ b.val := fun he => hne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hn with hab | hba
  · exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hab hEq))
  · rw [Nat.and_comm]
    exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hba hEq.symm))

private def checkState (state : State) : Bool :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.all fun a =>
    os1.all fun b => !disjoint a.edges b.edges ||
      let ab := a.edges ||| b.edges
      os2.all fun c => !disjoint ab c.edges ||
        let abc := ab ||| c.edges
        extra.all fun d => !disjoint abc d.edges ||
          requirements.any (fitPairs ((((state.fixed.push a.vertices).push b.vertices).push
            c.vertices).push d.vertices))

private theorem checkState_sound {state : State} {a b c d : Block}
    (h : checkState state = true)
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ∃ color ∈ colorings, fitPairs ((((state.fixed.push a.vertices).push b.vertices).push
      c.vertices).push d.vertices) (required color) = true := by
  unfold checkState at h
  have ha' := List.all_eq_true.mp h a ha
  have hb' := List.all_eq_true.mp ha' b hb
  rw [hab, Bool.not_true, Bool.false_or] at hb'
  have hc' := List.all_eq_true.mp hb' c hc
  rw [habc, Bool.not_true, Bool.false_or] at hc'
  have hd' := List.all_eq_true.mp hc' d hd
  rw [habcd, Bool.not_true, Bool.false_or] at hd'
  obtain ⟨p, hp, hfit⟩ := List.any_eq_true.mp hd'
  rw [requirements_eq] at hp
  obtain ⟨color, hcolor, rfl⟩ := List.mem_map.mp hp
  exact ⟨color, hcolor, hfit⟩

private def checkWindow (start count : Nat) : Bool :=
  ((states.drop start).take count).all checkState

private def unpack (word : Nat) : State :=
  { fixed := ((List.range 9).map (fun j => (word >>> (1 + 12 * j)) &&& 4095)).toArray
    forbidden := word >>> 109
    quadInO := word % 2 == 1 }

private def packState (state : State) : Nat :=
  state.fixed.toList.zipIdx.foldl (fun t (vertices, j) => t ||| (vertices <<< (1 + 12 * j)))
    ((state.forbidden <<< 109) ||| (if state.quadInO then 1 else 0))

private def admissible (state : State) : List (Array Nat) :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.flatMap fun a => os1.flatMap fun b =>
    if disjoint a.edges b.edges then
      let ab := a.edges ||| b.edges
      os2.flatMap fun c =>
        if disjoint ab c.edges then
          let abc := ab ||| c.edges
          extra.filterMap fun d =>
            if disjoint abc d.edges then
              some ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices)
            else none
        else []
    else []

private def checkSuffixes : List (Array Nat) → Nat → Nat → Bool
  | [], n, _ => n == 0
  | x :: xs, n + 1, word =>
    match requirements[word &&& 15]? with
    | some req => fitPairs x req && checkSuffixes xs n (word >>> 4)
    | none => false
  | _ :: _, 0, _ => false

private theorem admissible_mem {state : State} {a b c d : Block}
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices) ∈
      admissible state := by
  unfold admissible
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, ?_⟩
  simp only [hab, if_true]
  apply List.mem_flatMap.mpr
  refine ⟨c, hc, ?_⟩
  simp only [habc, if_true]
  exact List.mem_filterMap.mpr ⟨d, hd, by simp [habcd]⟩

private theorem checked_suffix_color {forms : List (Array Nat)} {xs : Array Nat}
    {count word : Nat} (h : checkSuffixes forms count word = true) (hm : xs ∈ forms) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  induction forms generalizing count word with
  | nil => simp at hm
  | cons x tail ih =>
    cases count with
    | zero => simp [checkSuffixes] at h
    | succ n =>
      simp only [checkSuffixes] at h
      cases he : requirements[word &&& 15]? with
      | none => simp [he] at h
      | some q =>
        rw [he, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | ht
        · have hqm : q ∈ requirements := List.mem_iff_getElem?.mpr ⟨_, he⟩
          rw [requirements_eq] at hqm
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqm
          exact ⟨c, hc, h.1⟩
        · exact ih h.2 ht

end C00OProof_NormalizedCertificate
end


section
/- Encode the optional assigned pair of a free color with three triples
when the two-block free color has no quad. -/

open C00OProof_NormalizedCertificate
open C00OProof_NormalizedCertificate (W W012 W34 shifts permutations3 associate Tx rawOutside ordinarySlots SlotChoice)

namespace C00OProof_OutsideRaw

private abbrev PairChoice := Option (Fin 5 × Fin 5)

private def goodPair : PairChoice → Prop
  | none => True
  | some (a, b) => a < b ∧ ¬ (a = 3 ∧ b = 4)

private instance (q : PairChoice) : Decidable (goodPair q) := by
  cases q with
  | none => exact isTrue True.intro
  | some p => cases p; unfold goodPair; infer_instance

private def allowed : PairChoice → Fin 5 → Prop
  | none, w => w.val < 3
  | some (a, b), w => w ≠ a ∧ w ≠ b

private instance (q : PairChoice) (w : Fin 5) : Decidable (allowed q w) := by
  cases q with
  | none => unfold allowed; infer_instance
  | some p => cases p; unfold allowed; infer_instance

private def choice : PairChoice → SlotChoice
  | none => (W012.map List.singleton, [])
  | some (a, b) =>
    let pair := [a.val, b.val]
    ((W.filter (· ∉ pair)).map List.singleton, [pair])

private def slots (a b c : Fin 5) : List (List Nat) := [[a.val], [b.val], [c.val]]

private def layoutO (u v : PairChoice) (a b c d e f : Fin 5) (k j : Fin 3) (r : Fin 5) : Raw :=
  (associate (slots a b c) 0 ++ associate (slots d e f) k.val ++
    [[5, 6, 7], [8, 9, 10], Tx],
   (choice u).2 ++ (choice v).2 ++ [[j.val, r.val], W012.erase j.val])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk5 :
    (∀ q : PairChoice, goodPair q → choice q ∈ ordinarySlots) ∧
    (∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts) ∧
    (∀ j : Fin 3, j.val ∈ W012) ∧
    (∀ r : Fin 5, r = 3 ∨ r = 4 → r.val ∈ W34) := by
  have choice_mem : ∀ q : PairChoice, goodPair q → choice q ∈ ordinarySlots := by
      decide +kernel
  have shift_mem : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := by
      decide +kernel
  have inner_mem : ∀ j : Fin 3, j.val ∈ W012 := by
      decide +kernel
  have outer_mem : ∀ r : Fin 5, r = 3 ∨ r = 4 → r.val ∈ W34 := by
      decide +kernel
  exact ⟨choice_mem, shift_mem, inner_mem, outer_mem⟩

private theorem choice_mem : ∀ q : PairChoice, goodPair q → choice q ∈ ordinarySlots := seqChk5.1
private theorem shift_mem : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := seqChk5.2.1
private theorem inner_mem : ∀ j : Fin 3, j.val ∈ W012 := seqChk5.2.2.1
private theorem outer_mem : ∀ r : Fin 5, r = 3 ∨ r = 4 → r.val ∈ W34 := seqChk5.2.2.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk6 :
    (    ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a < b → b < c →
      slots a b c = (choice q).1) ∧
    (    ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 (choice q).1) := by
  have first_slots :     ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a < b → b < c →
      slots a b c = (choice q).1 := by
      decide +kernel
  have second_slots :     ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 (choice q).1 := by
      decide +kernel
  exact ⟨first_slots, second_slots⟩

private theorem first_slots :     ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a < b → b < c →
      slots a b c = (choice q).1 := seqChk6.1
private theorem second_slots :     ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 (choice q).1 := seqChk6.2

theorem layoutO_mem (u v : PairChoice) (a b c d e f : Fin 5) (k j : Fin 3) (r : Fin 5)
    (hu : goodPair u) (hv : goodPair v) (hk : k ≠ 0) (hr : r = 3 ∨ r = 4)
    (h1 : allowed u a) (h2 : allowed u b) (h3 : allowed u c) (hab : a < b) (hbc : b < c)
    (h4 : allowed v d) (h5 : allowed v e) (h6 : allowed v f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    layoutO u v a b c d e f k j r ∈ rawOutside true := by
  unfold rawOutside
  simp only [if_true]
  refine List.mem_flatMap.mpr ⟨choice u, choice_mem u hu, ?_⟩
  refine List.mem_flatMap.mpr ⟨choice v, choice_mem v hv, ?_⟩
  refine List.mem_flatMap.mpr ⟨k.val, shift_mem k hk, ?_⟩
  refine List.mem_flatMap.mpr ⟨slots d e f, second_slots v d e f hv h4 h5 h6 hde hdf hef, ?_⟩
  refine List.mem_flatMap.mpr ⟨r.val, outer_mem r hr, ?_⟩
  apply List.mem_map.mpr
  refine ⟨j.val, inner_mem j, ?_⟩
  rw [layoutO, first_slots u a b c hu h1 h2 h3 hab hbc]

end C00OProof_OutsideRaw
end


section
namespace C00OProof_LabelParts

variable {V : Type}

private abbrev Roles := Fin 5 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 1))

private structure Parts (V : Type) where
  W : Fin 5 ↪ V
  Y0 : Fin 3 ↪ V
  Y1 : Fin 3 ↪ V
  x : V
  sepWY0 : ∀ i j, W i ≠ Y0 j
  sepWY1 : ∀ i j, W i ≠ Y1 j
  sepY : ∀ i j, Y0 i ≠ Y1 j
  sepWx : ∀ i, W i ≠ x
  sepY0x : ∀ i, Y0 i ≠ x
  sepY1x : ∀ i, Y1 i ≠ x

private def Parts.point (p : Parts V) : Roles → V
  | .inl i => p.W i
  | .inr (.inl i) => p.Y0 i
  | .inr (.inr (.inl i)) => p.Y1 i
  | .inr (.inr (.inr _)) => p.x

theorem Parts.point_injective (p : Parts V) : Function.Injective p.point := by
  rintro (i | i | i | i) (j | j | j | j) h
  · exact congrArg Sum.inl (p.W.injective h)
  · exact (p.sepWY0 i j h).elim
  · exact (p.sepWY1 i j h).elim
  · exact (p.sepWx i h).elim
  · exact (p.sepWY0 j i h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inl k)) (p.Y0.injective h)
  · exact (p.sepY i j h).elim
  · exact (p.sepY0x i h).elim
  · exact (p.sepWY1 j i h.symm).elim
  · exact (p.sepY j i h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k))) (p.Y1.injective h)
  · exact (p.sepY1x i h).elim
  · exact (p.sepWx j h.symm).elim
  · exact (p.sepY0x j h.symm).elim
  · exact (p.sepY1x j h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subsingleton.elim i j)

private def roleIndex : Roles ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv (m := 3) (n := 1)))).trans
    ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv (m := 3) (n := 4))).trans
      (finSumFinEquiv (m := 5) (n := 7)))

private noncomputable def Parts.pointEquiv [Fintype V] (p : Parts V)
    (h : Fintype.card V = 12) : Roles ≃ V := by
  have hc : Fintype.card Roles = Fintype.card V := by rw [h]; decide
  exact Equiv.ofBijective p.point
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨p.point_injective, hc⟩)

private noncomputable def Parts.label [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    V ≃ Fin 12 :=
  (p.pointEquiv h).symm.trans roleIndex

theorem Parts.label_point [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (r : Roles) : p.label h (p.point r) = roleIndex r := by
  change roleIndex ((p.pointEquiv h).symm ((p.pointEquiv h) r)) = roleIndex r
  rw [Equiv.symm_apply_apply]

theorem Parts.label_x [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    (p.label h p.x).val = 11 :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inr 0))))).trans (by decide +kernel)


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk7 :
    (∀ i : Fin 5, (roleIndex (.inl i)).val = i.val) := by
  have roleIndex_W : ∀ i : Fin 5, (roleIndex (.inl i)).val = i.val := by
      decide +kernel
  exact roleIndex_W

private theorem roleIndex_W : ∀ i : Fin 5, (roleIndex (.inl i)).val = i.val := seqChk7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk8 :
    (    ∀ i : Fin 3, (roleIndex (.inr (.inl i))).val = 5 + i.val) ∧
    (    ∀ i : Fin 3, (roleIndex (.inr (.inr (.inl i)))).val = 8 + i.val) := by
  have roleIndex_Y0 :     ∀ i : Fin 3, (roleIndex (.inr (.inl i))).val = 5 + i.val := by
      decide +kernel
  have roleIndex_Y1 :     ∀ i : Fin 3, (roleIndex (.inr (.inr (.inl i)))).val = 8 + i.val := by
      decide +kernel
  exact ⟨roleIndex_Y0, roleIndex_Y1⟩

private theorem roleIndex_Y0 :     ∀ i : Fin 3, (roleIndex (.inr (.inl i))).val = 5 + i.val := seqChk8.1
private theorem roleIndex_Y1 :     ∀ i : Fin 3, (roleIndex (.inr (.inr (.inl i)))).val = 8 + i.val := seqChk8.2

theorem Parts.label_W [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 5) : (p.label h (p.W i)).val = i.val :=
  (congrArg Fin.val (p.label_point h (.inl i))).trans (roleIndex_W i)

theorem Parts.label_Y0 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y0 i)).val = 5 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inl i)))).trans (roleIndex_Y0 i)

theorem Parts.label_Y1 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y1 i)).val = 8 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inl i))))).trans (roleIndex_Y1 i)

open Finset

private noncomputable def keyImage {α β : Type} [Fintype α] [DecidableEq β]
    (key : α → β) : Finset β := univ.image key

private noncomputable def keyEquiv {α β : Type} [Fintype α] [DecidableEq β]
    (key : α ↪ β) : α ≃ ↑(keyImage key) := by
  let k : α → ↑(keyImage key) := fun a => ⟨key a, mem_image.mpr ⟨a, mem_univ a, rfl⟩⟩
  refine Equiv.ofBijective k ⟨fun a b h => key.injective (congrArg Subtype.val h), ?_⟩
  intro b
  obtain ⟨a, _, ha⟩ := mem_image.mp b.2
  exact ⟨a, Subtype.ext ha⟩

private noncomputable def sortedByKey {α β : Type} [Fintype α] [LinearOrder β]
    (key : α ↪ β) : Fin (Fintype.card α) ≃ α := by
  have hc : (keyImage key).card = Fintype.card α := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (keyEquiv key)).symm
  exact ((keyImage key).orderIsoOfFin hc).toEquiv.trans (keyEquiv key).symm

theorem sortedByKey_strict {α β : Type} [Fintype α] [LinearOrder β] (key : α ↪ β) :
    StrictMono (fun i : Fin (Fintype.card α) => key (sortedByKey key i)) := by
  have hc : (keyImage key).card = Fintype.card α := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (keyEquiv key)).symm
  intro i j hij
  change key ((keyEquiv key).symm ((keyImage key).orderIsoOfFin hc i)) <
    key ((keyEquiv key).symm ((keyImage key).orderIsoOfFin hc j))
  have hkey (b : keyImage key) : key ((keyEquiv key).symm b) = b.1 :=
    congrArg Subtype.val ((keyEquiv key).apply_symm_apply b)
  rw [hkey, hkey]
  exact ((keyImage key).orderIsoOfFin hc).strictMono hij

end C00OProof_LabelParts
end


section
/- Point labels with the selected W012 vertex at zero. -/

open Finset
open E19H4Absorb7Pd9
open private V B nb remaining from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x Circumstances.M Circumstances.A from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW ordinaryColor outerW rootedW WbyGroup rootedW_mem Wset_eq Wset_card)

namespace C00OProof_W012Labels

private theorem chooseRoot (D : Circumstances) {w : V} (hw : w ∈ W D) :
    ∃ root : Fin 3, ordinaryW D root = w := by
  simp only [W, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem rootedOrdinary (D : Circumstances) (root j : Fin 3) :
    rootedW D root (Fin.castAdd 2 j) = ordinaryW D (Equiv.swap 0 root j) := by
  let e := finSumFinEquiv (m := 3) (n := 2)
  have he : e.symm (Fin.castAdd 2 j) = .inl j := e.symm_apply_eq.mpr rfl
  change WbyGroup D ((Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _))
    (e.symm (Fin.castAdd 2 j))) = _
  rw [he]
  rfl

private theorem rootedZero (D : Circumstances) (root : Fin 3) :
    rootedW D root 0 = ordinaryW D root := by
  change rootedW D root (Fin.castAdd 2 (0 : Fin 3)) = ordinaryW D root
  rw [rootedOrdinary, Equiv.swap_apply_left]

private theorem rootedOuter (D : Circumstances) (root : Fin 3) (j : Fin 2) :
    rootedW D root (Fin.natAdd 3 j) = outerW D j := by
  let e := finSumFinEquiv (m := 3) (n := 2)
  have he : e.symm (Fin.natAdd 3 j) = .inr j := e.symm_apply_eq.mpr rfl
  change WbyGroup D ((Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _))
    (e.symm (Fin.natAdd 3 j))) = _
  rw [he]
  rfl

private noncomputable def rootedWEquiv (D : Circumstances) (root : Fin 3) :
    Fin 5 ≃ ↥(W D ∪ W34 D) := by
  let f : Fin 5 → ↥(W D ∪ W34 D) := fun i => ⟨rootedW D root i, rootedW_mem D root i⟩
  have hinj : Function.Injective f := fun _ _ h =>
    (rootedW D root).injective (congrArg Subtype.val h)
  have hC : Fintype.card (Fin 5) = Fintype.card ↥(W D ∪ W34 D) := by
    rw [Fintype.card_fin, Fintype.card_coe, Wset_card D]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hC⟩)

private lemma y_not_x (D : Circumstances) {v : V} (hv : v ∈ Y D) : v ≠ Circumstances.x D := by
  intro he
  have hx : Circumstances.x D ∈ Y D := he ▸ hv
  exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl

private def frameParts (D : Circumstances) (root : Fin 3) {L R : B}
    (eL : Fin 3 ≃ ↥L) (eR : Fin 3 ≃ ↥R) (hL : L ⊆ Y D) (hR : R ⊆ Y D)
    (hLR : Disjoint L R) : C00OProof_LabelParts.Parts V := by
  have hWsep (i : Fin 5) : rootedW D root i ∉ insert (Circumstances.x D) (Y D) := by
    have hw := rootedW_mem D root i
    rw [Wset_eq D] at hw
    exact (mem_sdiff.mp hw).2
  refine ⟨rootedW D root,
    ⟨fun i => (eL i).1, fun _ _ he => eL.injective (Subtype.ext he)⟩,
    ⟨fun i => (eR i).1, fun _ _ he => eR.injective (Subtype.ext he)⟩,
    Circumstances.x D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j he => hWsep i (mem_insert_of_mem (he.symm ▸ hL (eL j).2))
  · exact fun i j he => hWsep i (mem_insert_of_mem (he.symm ▸ hR (eR j).2))
  · intro i j he
    change (eL i).1 = (eR j).1 at he
    exact disjoint_left.mp hLR (eL i).2 (he.symm ▸ (eR j).2)
  · exact fun i he => hWsep i (mem_insert.mpr (Or.inl he))
  · exact fun i => y_not_x D (hL (eL i).2)
  · exact fun i => y_not_x D (hR (eR i).2)

end C00OProof_W012Labels
end


section
/- Index the W point of each triple by the fixed five-point labeling.
The first free color uses these indices in increasing order. -/

open Finset
open private V B I cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (rootedW ordinaryW)
open C00OProof_W012Labels (rootedWEquiv rootedZero)

namespace C00OProof_W012SlotOrder

private noncomputable def pointIndex (D : Circumstances) (root : Fin 3) (v : V)
    (hv : v ∈ W D ∪ W34 D) : Fin 5 :=
  (rootedWEquiv D root).symm ⟨v, hv⟩

theorem pointIndex_to_point (D : Circumstances) (root : Fin 3) (v : V)
    (hv : v ∈ W D ∪ W34 D) : rootedW D root (pointIndex D root v hv) = v := by
  change ((rootedWEquiv D root) ((rootedWEquiv D root).symm ⟨v, hv⟩)).1 = v
  rw [Equiv.apply_symm_apply]

theorem pointIndex_ne_zero (D : Circumstances) (root : Fin 3) {v : V}
    (hv : v ∈ W D ∪ W34 D) (hne : v ≠ ordinaryW D root) :
    pointIndex D root v hv ≠ 0 := by
  intro h0
  have hp := pointIndex_to_point D root v hv
  rw [h0, rootedZero] at hp
  exact hne hp.symm

private def include_slot (D : Circumstances) (p : B) :
    ↥((W D ∪ W34 D) \ p) ↪ ↥(W D ∪ W34 D) :=
  ⟨fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩, fun a b h =>
    Subtype.ext (congrArg (fun v : ↥(W D ∪ W34 D) => v.1) h)⟩

private noncomputable def slotIndex (D : Circumstances) (root : Fin 3) {g : I} {p : B}
    (e : ↥(cblk (Circumstances.c D) g) ≃ ↥((W D ∪ W34 D) \ p)) :
    ↥(cblk (Circumstances.c D) g) ↪ Fin 5 :=
  e.toEmbedding.trans ((include_slot D p).trans (rootedWEquiv D root).symm.toEmbedding)

theorem slotIndex_to_point (D : Circumstances) (root : Fin 3) {g : I} {p : B}
    (e : ↥(cblk (Circumstances.c D) g) ≃ ↥((W D ∪ W34 D) \ p))
    (T : ↥(cblk (Circumstances.c D) g)) :
    rootedW D root (slotIndex D root e T) = (e T).1 :=
  pointIndex_to_point D root (e T).1 (mem_sdiff.mp (e T).2).1

theorem slotIndex_avoids_pair (D : Circumstances) (root : Fin 3) {g : I} {p : B}
    (e : ↥(cblk (Circumstances.c D) g) ≃ ↥((W D ∪ W34 D) \ p))
    (T : ↥(cblk (Circumstances.c D) g)) {i : Fin 5} (hi : rootedW D root i ∈ p) :
    slotIndex D root e T ≠ i := by
  intro he
  have hp := slotIndex_to_point D root e T
  rw [he] at hp
  exact (mem_sdiff.mp (e T).2).2 (hp ▸ hi)

private noncomputable def sortedThree {α : Type} [Fintype α] (e : α ↪ Fin 5)
    (h : Fintype.card α = 3) : Fin 3 ≃ α :=
  (finCongr h.symm).trans (C00OProof_LabelParts.sortedByKey e)

theorem sortedThree_strict {α : Type} [Fintype α] (e : α ↪ Fin 5)
    (h : Fintype.card α = 3) : StrictMono (fun i => e (sortedThree e h i)) := by
  intro i j hij
  exact C00OProof_LabelParts.sortedByKey_strict e
    (show (finCongr h.symm) i < (finCongr h.symm) j from hij)

end C00OProof_W012SlotOrder
end


section
/- If the two-block free color's quad meets W34, a different free
color uses either no assigned pair or one pair from that quad point
to W012. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs csz cblk used from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hw03 SubA2Frame.hw04
  SubA2Frame.hw13 SubA2Frame.hw14 SubA2Frame.hw23 SubA2Frame.hw24
  suba2_color_used_card
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.labels
  Circumstances.frame Circumstances.core Circumstances.valid Circumstances.proper
  Circumstances.residualSix finalSubcases oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F W W34 Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (Wset_eq Wset_card pairsInColor quadsInColor oneFromEachHalf freeClassOnlyWAssigned threeClassWithPair freeClassFull freeColorUsage quad_two_block_YSplit)

namespace C00OProof_W34Geometry

private theorem other_class_avoids_quad_Wpoint (D : Circumstances) (h : finalSubcases D)
    {f g : I} (hf : f ∈ F D) (hg : g ∈ F D) (hfg : f ≠ g)
    (hf2 : csz (Circumstances.c D) f = 2) (hg3 : csz (Circumstances.c D) g = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hQf : Circumstances.c D Q = f)
    {w : V} (hw : w ∈ W D ∪ W34 D) (hwQ : w ∈ Q.1) :
    ∀ T ∈ cblk (Circumstances.c D) g, w ∉ T.1 := by
  have hCQ : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, hQf⟩
  obtain ⟨P, U, hne, hclass⟩ := card_eq_two.mp hf2
  have hset : ∃ R ≠ Q, cblk (Circumstances.c D) f = {Q, R} := by
    rw [hclass, mem_insert, mem_singleton] at hCQ
    rcases hCQ with rfl | rfl
    · exact ⟨U, hne.symm, hclass⟩
    · exact ⟨P, hne, hclass.trans (Finset.pair_comm _ _)⟩
  obtain ⟨R, hR, hfa⟩ := hset
  intro T ht hwT
  have hTc : Circumstances.c D T = g := (mem_filter.mp ht).2
  have hTQ : T.1 ≠ Q.1 := fun h => hfg (hQf.symm.trans ((Subtype.ext h : T = Q) ▸ hTc))
  have ht1 := (oneFromEachHalf D h hf hg hfg hg3 hR.symm hfa T ht).1
  have htpos : 0 < (T.1 ∩ (Q.1 ∩ Y D)).card := by rw [ht1]; decide
  obtain ⟨v, hv⟩ := card_pos.mp htpos
  have hwY : w ∉ Y D := by
    rw [Wset_eq D] at hw
    exact fun he => (mem_sdiff.mp hw).2 (mem_insert_of_mem he)
  have hneWV : w ≠ v := fun he => hwY (he.symm ▸ (mem_inter.mp (mem_inter.mp hv).2).2)
  have hlinear := QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp Q.2).1) hTQ
  exact hneWV (card_le_one.mp hlinear _ (mem_inter.mpr ⟨hwT, hwQ⟩) _
    (mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩))

private theorem pair_not_contained_in_W34 (D : Circumstances)
    {e : B} (he : e ∈ Pairs (Circumstances.M D)) : ¬ e ⊆ W34 D := by
  intro hes
  let L := Circumstances.labels D
  let T := SubA2Frame.Tx L
  have hsubset : W34 D ⊆ T.1 := by
    intro v hv
    rw [SubA2Frame.hTx_eq L]
    exact mem_insert_of_mem hv
  have hne : e ≠ T.1 := by
    intro ee
    have h3 := (mem_filter.mp T.2).2
    rw [← ee, pair2 he] at h3
    omega
  have hlinear := QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp he).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) hne
  have heT : e ∩ T.1 = e := inter_eq_left.mpr (hes.trans hsubset)
  rw [heT, pair2 he] at hlinear
  omega

theorem outer_quad_pair_choice (D : Circumstances) (h : finalSubcases D)
    {f g : I} (hf : f ∈ F D) (hg : g ∈ F D) (hfg : f ≠ g)
    (h2 : csz (Circumstances.c D) f = 2) (h3 : csz (Circumstances.c D) g = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hQf : Circumstances.c D Q = f)
    {w : V} (hw : w ∈ W34 D) (hwQ : w ∈ Q.1) :
    pairsInColor D g = ∅ ∨ ∃ u ∈ W D,
      pairsInColor D g = {(({w, u} : B), g)} := by
  by_cases hnone : pairsInColor D g = ∅
  · exact Or.inl hnone
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hnone
  obtain ⟨hP, _, hcover⟩ := threeClassWithPair D hg h3 hp
  have hpA := (mem_filter.mp hp).1
  have hpg := (mem_filter.mp hp).2
  have hpPair := ((Circumstances.valid D).1 _ hpA).1
  have hpW := freeClassOnlyWAssigned D h hg hp
  have hwp : w ∈ p.1 := by
    by_contra he
    have hwn : w ≠ Circumstances.x D := by
      have hh : w ∈ W D ∪ W34 D := mem_union_right _ hw
      rw [Wset_eq D] at hh
      exact fun ex => (mem_sdiff.mp hh).2 (mem_insert.mpr (Or.inl ex))
    obtain ⟨T, ht, hwT⟩ := hcover w hwn he
    exact other_class_avoids_quad_Wpoint D h hf hg hfg h2 h3 Q hQf
      (mem_union_right _ hw) hwQ T ht hwT
  obtain ⟨u, v, _, hpair⟩ := card_eq_two.mp (pair2 hpPair)
  have hww : w = u ∨ w = v := by simpa [hpair] using hwp
  have hform : ∃ z, p.1 = {w, z} := by
    rcases hww with rfl | rfl
    · exact ⟨v, hpair⟩
    · exact ⟨u, hpair.trans (Finset.pair_comm _ _)⟩
  obtain ⟨z, hz⟩ := hform
  have hzW : z ∈ W D ∪ W34 D := hpW (by rw [hz]; simp)
  rcases mem_union.mp hzW with hzW | hz34
  · exact Or.inr ⟨z, hzW, hP.trans (congrArg (fun e => ({e} : Finset (B × I))) (Prod.ext hz hpg))⟩
  · have hsub : p.1 ⊆ W34 D := by
      intro u hu
      rw [hz, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hw
      · exact hz34
    exact (pair_not_contained_in_W34 D hpPair hsub).elim


private theorem W_separated_from_W34 (D : Circumstances) : Disjoint (W D) (W34 D) := by
  let L := Circumstances.labels D
  have h03 := SubA2Frame.hw03 L
  have h04 := SubA2Frame.hw04 L
  have h13 := SubA2Frame.hw13 L
  have h14 := SubA2Frame.hw14 L
  have h23 := SubA2Frame.hw23 L
  have h24 := SubA2Frame.hw24 L
  apply disjoint_left.mpr
  intro v h1 h2
  simp only [W, W34, mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl
  · exact h2.elim h03 h04
  · exact h2.elim h13 h14
  · exact h2.elim h23 h24

set_option maxHeartbeats 1000000 in
theorem two_class_pairs_cover_outer_complement (D : Circumstances) (h : finalSubcases D)
    (hn : oneQuadThirteen D) {f : I} (hf : f ∈ F D) (hf2 : csz (Circumstances.c D) f = 2)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4) (hQf : Circumstances.c D Q = f)
    {w : V} (hw : w ∈ W34 D) (hwQ : w ∈ Q.1) :
    (pairsInColor D f).card = 2 ∧
      (pairsInColor D f).biUnion Prod.fst = (W D ∪ W34 D).erase w := by
  let C := cblk (Circumstances.c D) f
  let P := pairsInColor D f
  have hQC : Q ∈ C := mem_filter.mpr ⟨mem_attach _ _, hQf⟩
  obtain ⟨hQY, U, hU, hUQ, hUY, hU3⟩ := quad_two_block_YSplit D h hf hf2 Q hq hn hQf
  have hC : C = {Q, U} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hQC (singleton_subset_iff.mpr hU))
    rw [card_pair hUQ.symm]
    exact hf2.le
  have hyout : Disjoint (W D ∪ W34 D) (Y D) := by
    apply disjoint_left.mpr
    intro v hv hy
    rw [Wset_eq D] at hv
    exact (mem_sdiff.mp hv).2 (mem_insert_of_mem hy)
  have hwY : w ∉ Y D := fun hy => disjoint_left.mp hyout (mem_union_right _ hw) hy
  have hQform : Q.1 = insert w (Q.1 ∩ Y D) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hwQ inter_subset_left)
    rw [card_insert_of_notMem (fun he => hwY (mem_inter.mp he).2), hQY, hq]
  have hY6 : (Y D).card = 6 :=
    (nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) _).trans (Circumstances.residualSix D)
  have hUinY : U.1 ⊆ Y D := by
    have hEq : U.1 ∩ Y D = U.1 := by
      apply eq_of_subset_of_card_le inter_subset_left
      rw [hUY, card_sdiff_of_subset inter_subset_right, hY6, hQY, hU3]
    exact inter_eq_left.mp hEq
  have hzero (T : ↑(Triples (Circumstances.M D))) (ht : T ∈ C) :
      (T.1 ∩ W D).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvW := (mem_inter.mp hv).2
    have hvY : v ∉ Y D := fun he => disjoint_left.mp hyout (mem_union_left _ hvW) he
    rw [hC, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · have hvQ := (mem_inter.mp hv).1
      rw [hQform, mem_insert] at hvQ
      rcases hvQ with rfl | hvQ
      · exact disjoint_left.mp (W_separated_from_W34 D) hvW hw
      · exact hvY (mem_inter.mp hvQ).2
    · exact hvY (hUinY (mem_inter.mp hv).1)
  have hW : (W D).card = 3 := by
    let L := Circumstances.labels D
    simp [W, w0, w1, w2, L, SubA2Frame.hw01 L, SubA2Frame.hw02 L, SubA2Frame.hw12 L]
  have hfull : ∀ v ∈ W D, f ∈ used (Circumstances.c D) (Circumstances.A D) v := by
    intro v hv
    exact (mem_filter.mp (freeClassFull D hf (mem_union_left _ hv))).2
  have hcount := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f (W D)
  rw [filter_eq_self.mpr hfull, hW] at hcount
  change 3 = (∑ T ∈ C, (T.1 ∩ W D).card) + ∑ p ∈ P, (p.1 ∩ W D).card at hcount
  have hsum0 : ∑ T ∈ C, (T.1 ∩ W D).card = 0 := sum_eq_zero hzero
  have hpmax : ∑ p ∈ P, (p.1 ∩ W D).card ≤ 2 * P.card := by
    calc
      _ ≤ ∑ _p ∈ P, 2 := sum_le_sum fun p hp =>
        (card_le_card inter_subset_left).trans (pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1).le
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hsum0, zero_add] at hcount
  have hqpos : 0 < (quadsInColor D f).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQC, hq⟩⟩
  have hmass := freeColorUsage D hf
  rw [hf2] at hmass
  have hP : P.card = 2 := by
    change _ + _ + 2 * P.card ≤ 11 at hmass
    omega
  refine ⟨hP, ?_⟩
  have hsub : P.biUnion Prod.fst ⊆ (W D ∪ W34 D).erase w := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv
    have hD := (Circumstances.valid D).1 _ (mem_filter.mp hp).1 |>.2 Q
      (hQf.trans (mem_filter.mp hp).2.symm)
    exact mem_erase.mpr ⟨fun he => disjoint_left.mp hD hwQ (he ▸ hvp),
      freeClassOnlyWAssigned D h hf hp hvp⟩
  apply eq_of_subset_of_card_le hsub
  rw [card_erase_of_mem (mem_union_right _ hw), Wset_card D]
  obtain ⟨p, q, hne, hEq⟩ := card_eq_two.mp hP
  have hp : p ∈ P := by rw [hEq]; simp
  have hq' : q ∈ P := by rw [hEq]; simp
  have hpA := (mem_filter.mp hp).1
  have hqA := (mem_filter.mp hq').1
  have hd := ((Circumstances.valid D).2 _ hpA _ hqA hne).2
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq').2.symm)
  rw [hEq, biUnion_insert, singleton_biUnion, card_union_of_disjoint hd,
    pair2 ((Circumstances.valid D).1 _ hpA).1, pair2 ((Circumstances.valid D).1 _ hqA).1]

end C00OProof_W34Geometry
end


section
/- Index a three-triple free color whose assigned pair may lie anywhere
among the five W points. -/

open Finset E19H4Absorb7Pd9
open C00OProof_W012SlotOrder C00OProof_SlotFootprints
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.valid
  oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F W W34 Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW outerW outerW_mem rootedW rootedW_mem WbyGroup_injective WbyGroup pairsInColor freeClassOnlyWAssigned)
open C00OProof_W012Labels (chooseRoot rootedOrdinary rootedOuter)
open C00OProof_W34Geometry (pair_not_contained_in_W34)

namespace C00OProof_OrdinarySlotRows

private structure Slots (D : Circumstances) (root : Fin 3) (f : I) where
  pair : C00OProof_OutsideRaw.PairChoice
  good_pair : C00OProof_OutsideRaw.goodPair pair
  index : ↥(cblk (Circumstances.c D) f) ↪ Fin 5
  point_mem : ∀ T, rootedW D root (index T) ∈ T.1.1
  allowed : ∀ T, C00OProof_OutsideRaw.allowed pair (index T)
  pairs : pair.elim (pairsInColor D f = ∅)
    (fun (a, b) => pairsInColor D f = {(({rootedW D root a, rootedW D root b} : B), f)})

private noncomputable def ordinaryIndex (D : Circumstances) (root : Fin 3) (w : ↥(W D)) : Fin 3 :=
  Equiv.swap 0 root (Classical.choose (chooseRoot D w.2))

private theorem ordinaryIndex_spec (D : Circumstances) (root : Fin 3) (w : ↥(W D)) :
    rootedW D root (Fin.castAdd 2 (ordinaryIndex D root w)) = w.1 := by
  rw [rootedOrdinary]
  change ordinaryW D (Equiv.swap 0 root (Equiv.swap 0 root (Classical.choose (chooseRoot D w.2)))) = w.1
  rw [Equiv.swap_apply_self]
  exact Classical.choose_spec (chooseRoot D w.2)

private theorem ordinaryIndex_injective (D : Circumstances) (root : Fin 3) :
    Function.Injective (ordinaryIndex D root) := by
  intro a b he
  exact Subtype.ext ((ordinaryIndex_spec D root a).symm.trans
    ((congrArg (fun i : Fin 3 => rootedW D root (Fin.castAdd 2 i)) he).trans
      (ordinaryIndex_spec D root b)))

private theorem numeric_pair (D : Circumstances) (root : Fin 3) {p : B} (hp : p.card = 2)
    (hpW : p ⊆ W D ∪ W34 D) (hpNot : ¬ p ⊆ W34 D) :
    ∃ a b : Fin 5, p = {rootedW D root a, rootedW D root b} ∧ C00OProof_OutsideRaw.goodPair (some (a, b)) := by
  obtain ⟨v, w, hvw, hpEq⟩ := card_eq_two.mp hp
  have hvp : v ∈ p := by rw [hpEq]; simp
  have hwp : w ∈ p := by rw [hpEq]; simp
  let i := pointIndex D root v (hpW hvp)
  let j := pointIndex D root w (hpW hwp)
  have hi : rootedW D root i = v := pointIndex_to_point D root v (hpW hvp)
  have hj : rootedW D root j = w := pointIndex_to_point D root w (hpW hwp)
  have hn : i ≠ j := fun he => hvw (hi.symm.trans ((congrArg (rootedW D root) he).trans hj))
  have hw3 : rootedW D root 3 ∈ W34 D := by
    change rootedW D root (Fin.natAdd 3 (0 : Fin 2)) ∈ _
    rw [rootedOuter]
    exact outerW_mem D 0
  have hw4 : rootedW D root 4 ∈ W34 D := by
    change rootedW D root (Fin.natAdd 3 (1 : Fin 2)) ∈ _
    rw [rootedOuter]
    exact outerW_mem D 1
  have build (a b : Fin 5) (hab : a < b)
      (hset : p = {rootedW D root a, rootedW D root b}) :
      C00OProof_OutsideRaw.goodPair (some (a, b)) := by
    refine ⟨hab, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hpNot (hset.symm ▸ insert_subset hw3 (singleton_subset_iff.mpr hw4))
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have he : p = {rootedW D root i, rootedW D root j} := by rw [hi, hj]; exact hpEq
    exact ⟨i, j, he, build i j hlt he⟩
  · have he : p = {rootedW D root j, rootedW D root i} := by
      rw [hi, hj, Finset.pair_comm]
      exact hpEq
    exact ⟨j, i, he, build j i hgt he⟩

theorem extract (D : Circumstances) (h : finalSubcases D) (hn : oneQuadThirteen D)
    {f : I} (hf : f ∈ F D) (h3 : csz (Circumstances.c D) f = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4) (hQf : Circumstances.c D Q ≠ f)
    (root : Fin 3) (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R)
    (hL : ∀ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ R).card = 1) :
    Nonempty (Slots D root f) := by
  rcases triple_free_classes D h hn hf h3 Q hq hQf L R hYR hLR hL hR with
    ⟨hp, e, he⟩ | ⟨p, hP, e, he⟩
  · let slot : ↥(cblk (Circumstances.c D) f) ↪ Fin 5 :=
      ⟨fun T => Fin.castAdd 2 (ordinaryIndex D root (e T)), fun a b hab =>
        e.injective (ordinaryIndex_injective D root
          (Fin.ext (congrArg (fun i : Fin 5 => i.val) hab)))⟩
    refine ⟨⟨none, True.intro, slot, ?_, ?_, hp⟩⟩
    · intro T
      change rootedW D root (Fin.castAdd 2 (ordinaryIndex D root (e T))) ∈ T.1.1
      rw [ordinaryIndex_spec]
      exact he T
    · exact fun T => (ordinaryIndex D root (e T)).isLt
  · have hp : p ∈ pairsInColor D f := by rw [hP]; simp
    have ha := (mem_filter.mp hp).1
    have hcol := (mem_filter.mp hp).2
    have hpP := ((Circumstances.valid D).1 _ ha).1
    obtain ⟨a, b, heq, hgood⟩ := numeric_pair D root (pair2 hpP)
      (freeClassOnlyWAssigned D h hf hp) (pair_not_contained_in_W34 D hpP)
    let slot := slotIndex D root e
    refine ⟨⟨some (a, b), hgood, slot, ?_, ?_, ?_⟩⟩
    · intro T
      change rootedW D root (slotIndex D root e T) ∈ T.1.1
      rw [slotIndex_to_point]
      exact he T
    · intro T
      refine ⟨slotIndex_avoids_pair D root e T ?_, slotIndex_avoids_pair D root e T ?_⟩
      · rw [heq]; simp
      · rw [heq]; simp
    · change pairsInColor D f = {(({rootedW D root a, rootedW D root b} : B), f)}
      rw [hP, show p = (({rootedW D root a, rootedW D root b} : B), f) from Prod.ext heq hcol]

end C00OProof_OrdinarySlotRows
end


section
/- Order the two free classes by their common first half of Y.
Their second-half indices then differ by a nonzero shift. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00OProof_NormalizeGeometry (halfEquiv halfMap_mem matching matching_distinct relative_three_cycle)

namespace C00OProof_W012Matching

private structure IndexedMatchings (D : Circumstances) (g j : I) (L R : B) where
  left : Fin 3 ≃ ↥L
  right : Fin 3 ≃ ↥R
  first : Fin 3 ≃ ↥(cblk (Circumstances.c D) g)
  second : Fin 3 ≃ ↥(cblk (Circumstances.c D) j)
  shift : Fin 3
  shift_ne : shift ≠ 0
  first_left : ∀ i, (left i).1 ∈ (first i).1.1
  first_right : ∀ i, (right i).1 ∈ (first i).1.1
  second_left : ∀ i, (left i).1 ∈ (second i).1.1
  second_right : ∀ i, (right (i + shift)).1 ∈ (second i).1.1

theorem indexed_matchings (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (L R : B) (hLR : Disjoint L R)
    (gL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (gR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (jL : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ L).card = 1)
    (jR : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ R).card = 1)
    (hgl : csz (Circumstances.c D) g = L.card) (hgr : csz (Circumstances.c D) g = R.card)
    (hjl : csz (Circumstances.c D) j = L.card) (hjr : csz (Circumstances.c D) j = R.card)
    (first : Fin 3 ≃ ↥(cblk (Circumstances.c D) g)) :
    ∃ M : IndexedMatchings D g j L R, M.first = first := by
  let eGL := halfEquiv D g L gL hgl
  let eGR := halfEquiv D g R gR hgr
  let eJL := halfEquiv D j L jL hjl
  let eJR := halfEquiv D j R jR hjr
  let eL := first.trans eGL
  let eR := first.trans eGR
  let second := eL.trans eJL.symm
  have hdiff := matching_distinct D hgj L R hLR gL gR jL jR hgl hgr hjl hjr
  obtain ⟨shift, hshift, hcycle⟩ := relative_three_cycle
    (matching D g L R gL gR hgl hgr) (matching D j L R jL jR hjl hjr) hdiff eL
  refine ⟨⟨eL, eR, first, second, shift, hshift, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun i => halfMap_mem _ _ gL (first i)
  · exact fun i => halfMap_mem _ _ gR (first i)
  · intro i
    have h := halfMap_mem _ _ jL (second i)
    change (eJL (eJL.symm (eL i))).1 ∈ (second i).1.1 at h
    rwa [eJL.apply_symm_apply] at h
  · intro i
    have he : eJR (second i) = eR (i + shift) := by
      have hi := hcycle i
      change eJR (second i) = eGR (eGL.symm (eGL (first (i + shift)))) at hi
      rwa [eGL.symm_apply_apply] at hi
    have h := halfMap_mem _ _ jR (second i)
    change (eJR (second i)).1 ∈ (second i).1.1 at h
    rwa [he] at h

end C00OProof_W012Matching
end


section
/- Membership for the W012 layout obtained by normalizing its assigned
pairs, the two matchings, and the order of the first matching. -/

open C00OProof_NormalizedCertificate
open C00OProof_NormalizedCertificate (positivePartners shifts permutations3 associate Tx rawW012)

namespace C00OProof_W012Raw

private def allowed (u w : Fin 5) : Prop := w ≠ 0 ∧ w ≠ u

private instance (u w : Fin 5) : Decidable (allowed u w) := by
  unfold allowed
  infer_instance

private def slots (a b c : Fin 5) : List (List Nat) :=
  [[a.val], [b.val], [c.val]]

private def layout (u v a b c d e f : Fin 5) (k : Fin 3) : Raw :=
  (associate (slots a b c) 0 ++ associate (slots d e f) k.val ++
    [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u.val], [0, v.val]])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk9 :
    (∀ u : Fin 5, u ≠ 0 → u.val ∈ positivePartners) ∧
    (∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts) ∧
    (    ∀ u a b c : Fin 5, u ≠ 0 → allowed u a → allowed u b → allowed u c →
      a < b → b < c → slots a b c = (positivePartners.erase u.val).map List.singleton) := by
  have positivePartner : ∀ u : Fin 5, u ≠ 0 → u.val ∈ positivePartners := by
      decide +kernel
  have shiftOfNonzero : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := by
      decide +kernel
  have first_slots :     ∀ u a b c : Fin 5, u ≠ 0 → allowed u a → allowed u b → allowed u c →
      a < b → b < c → slots a b c = (positivePartners.erase u.val).map List.singleton := by
      decide +kernel
  exact ⟨positivePartner, shiftOfNonzero, first_slots⟩

private theorem positivePartner : ∀ u : Fin 5, u ≠ 0 → u.val ∈ positivePartners := seqChk9.1
private theorem shiftOfNonzero : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := seqChk9.2.1
private theorem first_slots :     ∀ u a b c : Fin 5, u ≠ 0 → allowed u a → allowed u b → allowed u c →
      a < b → b < c → slots a b c = (positivePartners.erase u.val).map List.singleton := seqChk9.2.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk10 :
    (    ∀ v a b c : Fin 5, v ≠ 0 → allowed v a → allowed v b → allowed v c →
      a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 ((positivePartners.erase v.val).map List.singleton)) := by
  have second_slots :     ∀ v a b c : Fin 5, v ≠ 0 → allowed v a → allowed v b → allowed v c →
      a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 ((positivePartners.erase v.val).map List.singleton) := by
      decide +kernel
  exact second_slots

private theorem second_slots :     ∀ v a b c : Fin 5, v ≠ 0 → allowed v a → allowed v b → allowed v c →
      a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 ((positivePartners.erase v.val).map List.singleton) := seqChk10

theorem layout_mem (u v a b c d e f : Fin 5) (k : Fin 3)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hk : k ≠ 0)
    (h1 : allowed u a) (h2 : allowed u b) (h3 : allowed u c)
    (hab : a < b) (hbc : b < c)
    (h4 : allowed v d) (h5 : allowed v e) (h6 : allowed v f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    layout u v a b c d e f k ∈ rawW012 := by
  unfold rawW012
  refine List.mem_flatMap.mpr ⟨u.val, positivePartner u hu, ?_⟩
  refine List.mem_flatMap.mpr ⟨v.val, ?_, ?_⟩
  · apply (List.mem_erase_of_ne ?_).mpr (positivePartner v hv)
    exact fun he => huv (Fin.ext he.symm)
  refine List.mem_flatMap.mpr ⟨k.val, shiftOfNonzero k hk, ?_⟩
  apply List.mem_map.mpr
  refine ⟨slots d e f, second_slots v d e f hv h4 h5 h6 hde hdf hef, ?_⟩
  rw [layout, first_slots u a b c hu h1 h2 h3 hab hbc]

end C00OProof_W012Raw
end


section
/- Extract the first six rows of the normalized W012 layout from the
two free colors, their two halves of Y, and their assigned pairs. -/

open Finset C00OProof_NormalizedCertificate C00OProof_W012Matching C00OProof_W012SlotOrder
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW rootedW ordinaryW_mem otherBlock_is_triple pairsInColor assignedPartners_at_W012_quad threeClassWSlots)
open C00OProof_W012Labels (frameParts rootedZero)
open C00OProof_NormalizedCertificate (rawW012)

namespace C00OProof_W012FreeLayout

private structure Layout (D : Circumstances) (root : Fin 3) (g j : I) (L R : B) where
  matching : IndexedMatchings D g j L R
  points : C00OProof_LabelParts.Parts V
  points_W : points.W = rootedW D root
  points_x : points.x = Circumstances.x D
  points_L : ∀ i, points.Y0 i = (matching.left i).1
  points_R : ∀ i, points.Y1 i = (matching.right i).1
  partnerG : Fin 5
  partnerJ : Fin 5
  slotsG : Fin 3 → Fin 5
  slotsJ : Fin 3 → Fin 5
  first_pair : (({points.W 0, points.W partnerG} : B), g) ∈ Circumstances.A D
  second_pair : (({points.W 0, points.W partnerJ} : B), j) ∈ Circumstances.A D
  first_triples : ∀ i, (matching.first i).1.1 = {points.W (slotsG i), points.Y0 i, points.Y1 i}
  second_triples : ∀ i, (matching.second i).1.1 =
    {points.W (slotsJ i), points.Y0 i, points.Y1 (i + matching.shift)}
  raw_mem : C00OProof_W012Raw.layout partnerG partnerJ (slotsG 0) (slotsG 1) (slotsG 2)
    (slotsJ 0) (slotsJ 1) (slotsJ 2) matching.shift ∈ rawW012

private theorem eq_triple_of_points (p : C00OProof_LabelParts.Parts V) (s : B) (hc : s.card = 3)
    (w : Fin 5) (a b : Fin 3) (hw : p.W w ∈ s) (ha : p.Y0 a ∈ s) (hb : p.Y1 b ∈ s) :
    s = {p.W w, p.Y0 a, p.Y1 b} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset hw (insert_subset ha (singleton_subset_iff.mpr hb)))
  rw [hc]
  simp [p.sepWY0 w a, p.sepWY1 w b, p.sepY a b]

set_option maxHeartbeats 1000000 in
theorem construct (D : Circumstances) (h : finalSubcases D) (hcounts : oneQuadThirteen D)
    {f g j : I} (hf : f ∈ F D) (hg : g ∈ F D) (hj : j ∈ F D) (hgj : g ≠ j)
    (hf2 : csz (Circumstances.c D) f = 2)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hQ : Q.1.card = 4)
    (hQf : Circumstances.c D Q = f) (root : Fin 3) (hroot : ordinaryW D root ∈ Q.1)
    (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R) (hL : L.card = 3) (hR : R.card = 3)
    (hgl : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hgr : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hjl : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ L).card = 1)
    (hjr : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ R).card = 1) :
    Nonempty (Layout D root g j L R) := by
  let w := ordinaryW D root
  obtain ⟨u, hu, v, hv, hwu, hwv, huv, hgu, hjv⟩ :=
    assignedPartners_at_W012_quad D h hf hg hj hgj hf2 hg3 hj3 Q hQ hQf
      (ordinaryW_mem D root) hroot
  have hQcg : Circumstances.c D Q ≠ g := by
    rw [hQf]
    intro he
    rw [he, hg3] at hf2
    omega
  have hQcj : Circumstances.c D Q ≠ j := by
    rw [hQf]
    intro he
    rw [he, hj3] at hf2
    omega
  have hpg : (({w, u} : B), g) ∈ pairsInColor D g := mem_filter.mpr ⟨hgu, rfl⟩
  have hpj : (({w, v} : B), j) ∈ pairsInColor D j := mem_filter.mpr ⟨hjv, rfl⟩
  obtain ⟨eG, heG⟩ := threeClassWSlots D h hcounts hg hg3 Q hQ hQcg
    L R hYR hLR hgl hgr hpg
  obtain ⟨eJ, heJ⟩ := threeClassWSlots D h hcounts hj hj3 Q hQ hQcj
    L R hYR hLR hjl hjr hpj
  have hCg : Fintype.card ↥(cblk (Circumstances.c D) g) = 3 := by
    rw [Fintype.card_coe]
    exact hg3
  let first := sortedThree (slotIndex D root eG) hCg
  obtain ⟨M, hM⟩ := indexed_matchings D hgj L R hLR hgl hgr hjl hjr
    (hg3.trans hL.symm) (hg3.trans hR.symm) (hj3.trans hL.symm) (hj3.trans hR.symm) first
  let P := frameParts D root M.left M.right
    (hYR.symm ▸ subset_union_left) (hYR.symm ▸ subset_union_right) hLR
  let a := pointIndex D root u hu
  let b := pointIndex D root v hv
  let A : Fin 3 → Fin 5 := fun i => slotIndex D root eG (M.first i)
  let B' : Fin 3 → Fin 5 := fun i => slotIndex D root eJ (M.second i)
  have ha : P.W a = u := pointIndex_to_point D root u hu
  have hb : P.W b = v := pointIndex_to_point D root v hv
  have hz : P.W 0 = w := rootedZero D root
  have hA (i : Fin 3) : A i ≠ 0 ∧ A i ≠ a :=
    ⟨slotIndex_avoids_pair D root eG (M.first i) (by
        change P.W 0 ∈ ({w, u} : B)
        rw [hz]
        simp),
      slotIndex_avoids_pair D root eG (M.first i) (by
        change P.W a ∈ ({w, u} : B)
        rw [ha]
        simp)⟩
  have hB (i : Fin 3) : B' i ≠ 0 ∧ B' i ≠ b :=
    ⟨slotIndex_avoids_pair D root eJ (M.second i) (by
        change P.W 0 ∈ ({w, v} : B)
        rw [hz]
        simp),
      slotIndex_avoids_pair D root eJ (M.second i) (by
        change P.W b ∈ ({w, v} : B)
        rw [hb]
        simp)⟩
  have hsort : StrictMono A := by
    change StrictMono (fun i => slotIndex D root eG (M.first i))
    rw [hM]
    exact sortedThree_strict (slotIndex D root eG) hCg
  have hinj : Function.Injective B' := (slotIndex D root eJ).injective.comp M.second.injective
  have ha0 : a ≠ 0 := pointIndex_ne_zero D root hu hwu.symm
  have hb0 : b ≠ 0 := pointIndex_ne_zero D root hv hwv.symm
  have hab : a ≠ b := fun he => huv (ha.symm.trans ((congrArg P.W he).trans hb))
  have hmemb := C00OProof_W012Raw.layout_mem a b (A 0) (A 1) (A 2) (B' 0) (B' 1) (B' 2) M.shift
    ha0 hb0 hab M.shift_ne (hA 0) (hA 1) (hA 2)
    (hsort (by decide : (0 : Fin 3) < 1)) (hsort (by decide : (1 : Fin 3) < 2))
    (hB 0) (hB 1) (hB 2)
    (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he))
    (fun he => (by decide : (0 : Fin 3) ≠ 2) (hinj he))
    (fun he => (by decide : (1 : Fin 3) ≠ 2) (hinj he))
  refine ⟨⟨M, P, rfl, rfl, fun _ => rfl, fun _ => rfl, a, b, A, B', ?_, ?_, ?_, ?_, hmemb⟩⟩
  · rw [hz, ha]
    exact hgu
  · rw [hz, hb]
    exact hjv
  · intro i
    have hTc := (mem_filter.mp (M.first i).2).2
    have h3 := otherBlock_is_triple D hcounts Q hQ (fun he => hQcg (he ▸ hTc))
    apply eq_triple_of_points P _ h3
    · change rootedW D root (slotIndex D root eG (M.first i)) ∈ (M.first i).1.1
      rw [slotIndex_to_point]
      exact heG (M.first i)
    · exact M.first_left i
    · exact M.first_right i
  · intro i
    have hTc := (mem_filter.mp (M.second i).2).2
    have h3 := otherBlock_is_triple D hcounts Q hQ (fun he => hQcj (he ▸ hTc))
    apply eq_triple_of_points P _ h3
    · change rootedW D root (slotIndex D root eJ (M.second i)) ∈ (M.second i).1.1
      rw [slotIndex_to_point]
      exact heJ (M.second i)
    · exact M.second_left i
    · exact M.second_right i

end C00OProof_W012FreeLayout
end


section
/- Assemble the two three-triple free colors for the branch in which
the quad is ordinary. -/

open Finset C00OProof_W012Matching C00OProof_W012SlotOrder C00OProof_NormalizedCertificate
open private V B I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x finalSubcases oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (rootedW otherBlock_is_triple)
open C00OProof_W012Labels (frameParts)
open C00OProof_W012FreeLayout (eq_triple_of_points)
open C00OProof_NormalizedCertificate (rawOutside)

namespace C00OProof_OFreeLayout

private structure Layout (D : Circumstances) (root : Fin 3) (g j : I) (L R : B) where
  matchings : IndexedMatchings D g j L R
  points : C00OProof_LabelParts.Parts V
  points_W : points.W = rootedW D root
  points_x : points.x = Circumstances.x D
  points_L : ∀ i, points.Y0 i = (matchings.left i).1
  points_R : ∀ i, points.Y1 i = (matchings.right i).1
  firstSlots : C00OProof_OrdinarySlotRows.Slots D root g
  secondSlots : C00OProof_OrdinarySlotRows.Slots D root j
  first_triples : ∀ i, (matchings.first i).1.1 =
    {points.W (firstSlots.index (matchings.first i)), points.Y0 i, points.Y1 i}
  second_triples : ∀ i, (matchings.second i).1.1 =
    {points.W (secondSlots.index (matchings.second i)), points.Y0 i,
      points.Y1 (i + matchings.shift)}
  raw_mem : ∀ (k : Fin 3) (r : Fin 5), r = 3 ∨ r = 4 →
    C00OProof_OutsideRaw.layoutO firstSlots.pair secondSlots.pair
      (firstSlots.index (matchings.first 0)) (firstSlots.index (matchings.first 1))
      (firstSlots.index (matchings.first 2)) (secondSlots.index (matchings.second 0))
      (secondSlots.index (matchings.second 1)) (secondSlots.index (matchings.second 2))
      matchings.shift k r ∈ rawOutside true

set_option maxHeartbeats 1000000 in
theorem construct (D : Circumstances) (h : finalSubcases D) (hn : oneQuadThirteen D)
    {g j : I} (hg : g ∈ F D) (hj : j ∈ F D) (hgj : g ≠ j)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQg : Circumstances.c D Q ≠ g) (hQj : Circumstances.c D Q ≠ j) (root : Fin 3)
    (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R) (hL : L.card = 3) (hR : R.card = 3)
    (gL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (gR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (jL : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ L).card = 1)
    (jR : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ R).card = 1) :
    Nonempty (Layout D root g j L R) := by
  obtain ⟨G⟩ := C00OProof_OrdinarySlotRows.extract D h hn hg hg3 Q hq hQg root L R hYR hLR gL gR
  obtain ⟨J⟩ := C00OProof_OrdinarySlotRows.extract D h hn hj hj3 Q hq hQj root L R hYR hLR jL jR
  have hCg : Fintype.card ↥(cblk (Circumstances.c D) g) = 3 := by
    rw [Fintype.card_coe]
    exact hg3
  let first := sortedThree G.index hCg
  obtain ⟨M, hM⟩ := indexed_matchings D hgj L R hLR gL gR jL jR
    (hg3.trans hL.symm) (hg3.trans hR.symm) (hj3.trans hL.symm) (hj3.trans hR.symm) first
  let P := frameParts D root M.left M.right
    (hYR.symm ▸ subset_union_left) (hYR.symm ▸ subset_union_right) hLR
  have hsort : StrictMono (fun i => G.index (M.first i)) := by
    rw [hM]
    exact sortedThree_strict G.index hCg
  have hinj : Function.Injective (fun i => J.index (M.second i)) := J.index.injective.comp M.second.injective
  refine ⟨⟨M, P, rfl, rfl, fun _ => rfl, fun _ => rfl, G, J, ?_, ?_, ?_⟩⟩
  · intro i
    have hTc := (mem_filter.mp (M.first i).2).2
    have h3 := otherBlock_is_triple D hn Q hq (fun he => hQg (he ▸ hTc))
    exact eq_triple_of_points P _ h3 _ _ _ (G.point_mem (M.first i))
      (M.first_left i) (M.first_right i)
  · intro i
    have hTc := (mem_filter.mp (M.second i).2).2
    have h3 := otherBlock_is_triple D hn Q hq (fun he => hQj (he ▸ hTc))
    exact eq_triple_of_points P _ h3 _ _ _ (J.point_mem (M.second i))
      (M.second_left i) (M.second_right i)
  · intro k r hr
    exact C00OProof_OutsideRaw.layoutO_mem G.pair J.pair _ _ _ _ _ _ _ k r
      G.good_pair J.good_pair M.shift_ne hr
      (G.allowed (M.first 0)) (G.allowed (M.first 1)) (G.allowed (M.first 2))
      (hsort (by decide : (0 : Fin 3) < 1)) (hsort (by decide : (1 : Fin 3) < 2))
      (J.allowed (M.second 0)) (J.allowed (M.second 1)) (J.allowed (M.second 2))
      (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he))
      (fun he => (by decide : (0 : Fin 3) ≠ 2) (hinj he))
      (fun he => (by decide : (1 : Fin 3) ≠ 2) (hinj he))

end C00OProof_OFreeLayout
end


section
/- Select the three ordinary blocks in the order of their excluded
W012 points. -/

open Finset
open private V B I cblk Triples csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.nonemptyColors oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private O F i0 i1 i2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW ordinaryColor rootedW ordinaryColor_mem chosen_ordinary_pair ordinary_block_avoids_pair otherBlock_is_triple)
open C00OProof_W012Labels (rootedOrdinary)

namespace C00OProof_W012Ordinary

private def colorAt (D : Circumstances) (root i : Fin 3) : I :=
  ordinaryColor D (Equiv.swap 0 root i)

theorem colorAt_mem (D : Circumstances) (root i : Fin 3) : colorAt D root i ∈ O D :=
  ordinaryColor_mem D _

private lemma ordinaryColor_injective (D : Circumstances) :
    Function.Injective (ordinaryColor D) := by
  let F := Circumstances.labels D
  have h01 := SubA2Frame.hi01 F
  have h02 := SubA2Frame.hi02 F
  have h12 := SubA2Frame.hi12 F
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp [ordinaryColor, i0, i1, i2, F, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hab ⊢

theorem colorAt_injective (D : Circumstances) (root : Fin 3) :
    Function.Injective (colorAt D root) :=
  (ordinaryColor_injective D).comp (Equiv.swap 0 root).injective

private structure Rows (D : Circumstances) (root : Fin 3) where
  blockAt : Fin 3 → ↑(Triples (Circumstances.M D))
  colors : ∀ i, Circumstances.c D (blockAt i) = colorAt D root i
  avoidsX : ∀ i, Circumstances.x D ∉ (blockAt i).1
  avoidsW : ∀ i, rootedW D root (Fin.castAdd 2 i) ∉ (blockAt i).1
  size : ∀ i, (blockAt i).1.card = 3

theorem rows_injective {D : Circumstances} {root : Fin 3} (r : Rows D root) :
    Function.Injective r.blockAt := by
  intro i j he
  exact colorAt_injective D root ((r.colors i).symm.trans
    ((congrArg (Circumstances.c D) he).trans (r.colors j)))

theorem extract (D : Circumstances) (root : Fin 3) (hcounts : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q ∈ F D) : Nonempty (Rows D root) := by
  have hrow (i : Fin 3) : ∃ T : ↑(Triples (Circumstances.M D)),
      Circumstances.c D T = colorAt D root i := by
    have hpos : 0 < (cblk (Circumstances.c D) (colorAt D root i)).card :=
      Circumstances.nonemptyColors D _
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    exact ⟨T, (mem_filter.mp hT).2⟩
  choose row hcolor using hrow
  have haver (i : Fin 3) : Circumstances.x D ∉ (row i).1 ∧
      rootedW D root (Fin.castAdd 2 i) ∉ (row i).1 := by
    rw [rootedOrdinary]
    exact ordinary_block_avoids_pair D
      (chosen_ordinary_pair D (Equiv.swap 0 root i)) (hcolor i)
  refine ⟨⟨row, hcolor, fun i => (haver i).1, fun i => (haver i).2, ?_⟩⟩
  intro i
  apply otherBlock_is_triple D hcounts Q hq
  intro he
  have ho := colorAt_mem D root i
  have hQi : Circumstances.c D Q = colorAt D root i := he ▸ hcolor i
  exact (mem_sdiff.mp hQf).2 (mem_insert_of_mem (hQi.symm ▸ ho))

end C00OProof_W012Ordinary
end


section
/- Order the ordinary rows so that the unique quad has index zero. -/

open Finset
open private V B I Triples cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x
  Circumstances.nonemptyColors oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private O i0 i1 i2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryColor rootedW chosen_ordinary_pair ordinary_block_avoids_pair otherBlock_is_triple)
open C00OProof_W012Labels (rootedOrdinary)

namespace C00OProof_OOrdinary

private theorem ordinary_index (D : Circumstances) {c : I} (hc : c ∈ O D) :
    ∃ i : Fin 3, ordinaryColor D i = c := by
  simp only [O, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private structure Rows (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) where
  root : Fin 3
  blockAt : Fin 3 → ↑(Triples (Circumstances.M D))
  first_is_quad : blockAt 0 = Q
  color : ∀ i, Circumstances.c D (blockAt i) = C00OProof_W012Ordinary.colorAt D root i
  size_other : ∀ i, i ≠ 0 → (blockAt i).1.card = 3
  avoidsX : ∀ i, Circumstances.x D ∉ (blockAt i).1
  avoidsW : ∀ i, rootedW D root (Fin.castAdd 2 i) ∉ (blockAt i).1

theorem rows_injective {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (r : Rows D Q) :
    Function.Injective r.blockAt := by
  intro a b he
  apply C00OProof_W012Ordinary.colorAt_injective D r.root
  exact (r.color a).symm.trans ((congrArg (Circumstances.c D) he).trans (r.color b))

theorem extract (D : Circumstances) (hn : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hO : Circumstances.c D Q ∈ O D) : Nonempty (Rows D Q) := by
  obtain ⟨root, hroot⟩ := ordinary_index D hO
  have hzero : Circumstances.c D Q = C00OProof_W012Ordinary.colorAt D root 0 := by
    change Circumstances.c D Q = ordinaryColor D (Equiv.swap 0 root 0)
    rw [Equiv.swap_apply_left, hroot]
  have hrow (i : Fin 3) : ∃ T : ↑(Triples (Circumstances.M D)),
      Circumstances.c D T = C00OProof_W012Ordinary.colorAt D root i := by
    have hpos : 0 < (cblk (Circumstances.c D) (C00OProof_W012Ordinary.colorAt D root i)).card :=
      Circumstances.nonemptyColors D _
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    exact ⟨T, (mem_filter.mp hT).2⟩
  choose T hT using hrow
  let r : Fin 3 → ↑(Triples (Circumstances.M D)) := fun i => if i = 0 then Q else T i
  have hr (i : Fin 3) : Circumstances.c D (r i) = C00OProof_W012Ordinary.colorAt D root i := by
    by_cases hi : i = 0
    · subst i
      simpa [r] using hzero
    · simpa [r, hi] using hT i
  have hav (i : Fin 3) : Circumstances.x D ∉ (r i).1 ∧
      rootedW D root (Fin.castAdd 2 i) ∉ (r i).1 := by
    rw [rootedOrdinary]
    exact ordinary_block_avoids_pair D (chosen_ordinary_pair D (Equiv.swap 0 root i)) (hr i)
  refine ⟨⟨root, r, by simp [r], hr, ?_, fun i => (hav i).1, fun i => (hav i).2⟩⟩
  intro i hi
  apply otherBlock_is_triple D hn Q hq
  intro he
  have hh : C00OProof_W012Ordinary.colorAt D root i = C00OProof_W012Ordinary.colorAt D root 0 :=
    (hr i).symm.trans ((congrArg (Circumstances.c D) he).trans hzero)
  exact hi (C00OProof_W012Ordinary.colorAt_injective D root hh)

end C00OProof_OOrdinary
end


section
/- Give the outer quad point label 3 and keep the ordinary point
labels in their original order. -/

open Finset E19H4Absorb7Pd9
open private V B from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW outerW ordinaryW_mem outerW_mem WbyGroup WbyGroup_injective Wset_eq Wset_card)
open C00OProof_W012Labels (y_not_x)

namespace C00OProof_W34Labels

private def outerRooted (D : Circumstances) (root : Fin 2) : Fin 5 ↪ V :=
  ((finSumFinEquiv (m := 3) (n := 2)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 root))).toEmbedding.trans
      ⟨WbyGroup D, WbyGroup_injective D⟩

theorem outerRooted_ordinary (D : Circumstances) (root : Fin 2) (i : Fin 3) :
    outerRooted D root (Fin.castAdd 2 i) = ordinaryW D i := by
  let e := finSumFinEquiv (m := 3) (n := 2)
  have he : e.symm (Fin.castAdd 2 i) = .inl i := e.symm_apply_eq.mpr rfl
  change WbyGroup D ((Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 root))
    (e.symm (Fin.castAdd 2 i))) = _
  rw [he]
  rfl

theorem outerRooted_outer (D : Circumstances) (root : Fin 2) (j : Fin 2) :
    outerRooted D root (Fin.natAdd 3 j) = outerW D (Equiv.swap 0 root j) := by
  let e := finSumFinEquiv (m := 3) (n := 2)
  have he : e.symm (Fin.natAdd 3 j) = .inr j := e.symm_apply_eq.mpr rfl
  change WbyGroup D ((Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 root))
    (e.symm (Fin.natAdd 3 j))) = _
  rw [he]
  rfl

theorem outerRooted_three (D : Circumstances) (root : Fin 2) :
    outerRooted D root 3 = outerW D root := by
  change outerRooted D root (Fin.natAdd 3 (0 : Fin 2)) = _
  rw [outerRooted_outer, Equiv.swap_apply_left]

theorem outerRooted_four_mem (D : Circumstances) (root : Fin 2) :
    outerRooted D root 4 ∈ W34 D := by
  change outerRooted D root (Fin.natAdd 3 (1 : Fin 2)) ∈ _
  rw [outerRooted_outer]
  exact outerW_mem D _

theorem outerRooted_mem (D : Circumstances) (root : Fin 2) (j : Fin 5) :
    outerRooted D root j ∈ W D ∪ W34 D := by
  let e := ((finSumFinEquiv (m := 3) (n := 2)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 root)))
  change WbyGroup D (e j) ∈ W D ∪ W34 D
  cases e j with
  | inl i => exact mem_union_left _ (ordinaryW_mem D i)
  | inr i => exact mem_union_right _ (outerW_mem D i)

private noncomputable def outerRootedEquiv (D : Circumstances) (root : Fin 2) :
    Fin 5 ≃ ↥(W D ∪ W34 D) := by
  let f : Fin 5 → ↥(W D ∪ W34 D) := fun j => ⟨outerRooted D root j, outerRooted_mem D root j⟩
  have hinj : Function.Injective f := fun _ _ h =>
    (outerRooted D root).injective (congrArg Subtype.val h)
  have hC : Fintype.card (Fin 5) = Fintype.card ↥(W D ∪ W34 D) := by
    rw [Fintype.card_fin, Fintype.card_coe, Wset_card D]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hC⟩)

theorem chooseOuter (D : Circumstances) {w : V} (hw : w ∈ W34 D) :
    ∃ root : Fin 2, outerW D root = w := by
  simp only [W34, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private def outerFrameParts (D : Circumstances) (root : Fin 2) {L R : B}
    (eL : Fin 3 ≃ ↥L) (eR : Fin 3 ≃ ↥R) (hL : L ⊆ Y D) (hR : R ⊆ Y D)
    (hLR : Disjoint L R) : C00OProof_LabelParts.Parts V := by
  have hWsep (i : Fin 5) : outerRooted D root i ∉ insert (Circumstances.x D) (Y D) := by
    have hw := outerRooted_mem D root i
    rw [Wset_eq D] at hw
    exact (mem_sdiff.mp hw).2
  refine ⟨outerRooted D root,
    ⟨fun i => (eL i).1, fun _ _ he => eL.injective (Subtype.ext he)⟩,
    ⟨fun i => (eR i).1, fun _ _ he => eR.injective (Subtype.ext he)⟩,
    Circumstances.x D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j he => hWsep i (mem_insert_of_mem (he.symm ▸ hL (eL j).2))
  · exact fun i j he => hWsep i (mem_insert_of_mem (he.symm ▸ hR (eR j).2))
  · intro i j he
    change (eL i).1 = (eR j).1 at he
    exact disjoint_left.mp hLR (eL i).2 (he.symm ▸ (eR j).2)
  · exact fun i he => hWsep i (mem_insert.mpr (Or.inl he))
  · exact fun i => y_not_x D (hL (eL i).2)
  · exact fun i => y_not_x D (hR (eR i).2)

end C00OProof_W34Labels
end


section
/- Normalize the free colors and the three ordinary rows when the
unique quad belongs to an ordinary color. -/

open Finset C00OProof_SlotFootprints
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c colorSize finalSubcases oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F O from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW outerW rootedW WbyGroup WbyGroup_injective pairsInColor free_three_classes paletteSizes oneFromEachHalf sameClass_Y_split)
open C00OProof_W012Labels (chooseRoot rootedOrdinary rootedOuter)
open C00OProof_W34Labels (chooseOuter)

namespace C00OProof_OQuad

private structure Layout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) where
  ordinary : C00OProof_OOrdinary.Rows D Q
  f : I
  g : I
  j : I
  f_free : f ∈ F D
  g_free : g ∈ F D
  j_free : j ∈ F D
  g_ne_j : g ≠ j
  g_ne_f : g ≠ f
  j_ne_f : j ≠ f
  plain : C00OProof_PlainTwoClass.Shape D f
  free : C00OProof_OFreeLayout.Layout D ordinary.root g j plain.T.1 plain.U.1
  crossIndex : Fin 3
  outerIndex : Fin 5
  outer_ok : outerIndex = 3 ∨ outerIndex = 4
  pair_shapes : pairsInColor D f =
    {(({free.points.W (Fin.castAdd 2 crossIndex), free.points.W outerIndex} : B), f),
      ((W D).erase (free.points.W (Fin.castAdd 2 crossIndex)), f)}

set_option maxHeartbeats 1000000 in
theorem extract (D : Circumstances) (hc : colorSize D = 2) (h : finalSubcases D)
    (hn : oneQuadThirteen D) (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hO : Circumstances.c D Q ∈ O D) : Nonempty (Layout D Q) := by
  obtain ⟨R⟩ := C00OProof_OOrdinary.extract D hn Q hq hO
  obtain ⟨_, f, hf, hf2, _⟩ := paletteSizes D h hc hn
  obtain ⟨g, hg, j, hj, hgj, hg3, hj3⟩ := free_three_classes D h
  have hfg : f ≠ g := fun he => by rw [he, hg3] at hf2; omega
  have hfj : f ≠ j := fun he => by rw [he, hj3] at hf2; omega
  have hQne (a : I) (ha : a ∈ F D) : Circumstances.c D Q ≠ a := fun he =>
    (mem_sdiff.mp ha).2 (mem_insert_of_mem (he ▸ hO))
  obtain ⟨P⟩ := C00OProof_PlainTwoClass.extract D h hn hf hf2 Q hq (hQne f hf)
  have hY := sameClass_Y_split D h hf P.distinct P.class_eq
  have hEqT : P.T.1 ∩ Y D = P.T.1 := inter_eq_left.mpr (fun v hv => P.split_Y.symm ▸ mem_union_left _ hv)
  have hEqU : P.U.1 ∩ Y D = P.U.1 := inter_eq_left.mpr (fun v hv => P.split_Y.symm ▸ mem_union_right _ hv)
  have hg1 := oneFromEachHalf D h hf hg hfg hg3 P.distinct P.class_eq
  have hj1 := oneFromEachHalf D h hf hj hfj hj3 P.distinct P.class_eq
  rw [hEqT, hEqU] at hg1 hj1
  obtain ⟨M⟩ := C00OProof_OFreeLayout.construct D h hn hg hj hgj hg3 hj3 Q hq (hQne g hg) (hQne j hj)
    R.root P.T.1 P.U.1 P.split_Y P.disjoint P.first_size P.second_size
    (fun T ht => (hg1 T ht).1) (fun T ht => (hg1 T ht).2)
    (fun T ht => (hj1 T ht).1) (fun T ht => (hj1 T ht).2)
  have h34 : (W34 D).card = 2 := by
    change ({outerW D 0, outerW D 1} : B).card = 2
    apply card_pair
    intro he
    have hh : WbyGroup D (.inr 0) = WbyGroup D (.inr 1) := he
    have hne := WbyGroup_injective D hh
    simp at hne
  have hpos : 0 < ((W34 D).erase P.missingOuter).card := by
    rw [card_erase_of_mem P.missing_mem, h34]
    decide
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  obtain ⟨hvne, hv34⟩ := mem_erase.mp hv
  obtain ⟨i, hi⟩ := chooseOuter D hv34
  let o := Fin.natAdd 3 i
  have hvo : M.points.W o = v := by rw [M.points_W, rootedOuter, hi]
  obtain ⟨u, hu, hpair⟩ := pair_partition D f P.pair_card P.missing_mem hv34 hvne.symm P.pair_union
  obtain ⟨k, hk⟩ := chooseRoot D hu
  let k' := Equiv.swap 0 R.root k
  have hku : M.points.W (Fin.castAdd 2 k') = u := by
    rw [M.points_W, rootedOrdinary]
    change ordinaryW D (Equiv.swap 0 R.root (Equiv.swap 0 R.root k)) = u
    rw [Equiv.swap_apply_self, hk]
  have ho : o = 3 ∨ o = 4 := by fin_cases i <;> decide
  refine ⟨⟨R, f, g, j, hf, hg, hj, hgj, hfg.symm, hfj.symm, P, M, k', o, ho, ?_⟩⟩
  rw [hku, hvo]
  exact hpair

end C00OProof_OQuad
end


section
/- Identify the two blocks of the two-block free color and put their
quad point in the zero position of the W012 layout. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c oneQuadThirteen finalSubcases
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW rootedW Wset_eq sameClass_Y_split oneFromEachHalf free_three_classes quad_two_block_YSplit)
open C00OProof_W012Labels (chooseRoot rootedZero)

namespace C00OProof_W012Quad

private structure QuadLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) where
  root : Fin 3
  firstColor : I
  secondColor : I
  first_free : firstColor ∈ F D
  second_free : secondColor ∈ F D
  colors_ne : firstColor ≠ secondColor
  quad_ne_first : Circumstances.c D Q ≠ firstColor
  quad_ne_second : Circumstances.c D Q ≠ secondColor
  L : B
  R : B
  L_in_Y : L ⊆ Y D
  R_in_Y : R ⊆ Y D
  other : ↑(Triples (Circumstances.M D))
  other_ne : other ≠ Q
  other_color : Circumstances.c D other = Circumstances.c D Q
  free : C00OProof_W012FreeLayout.Layout D root firstColor secondColor L R
  quad_points : Q.1 = insert (free.points.W 0) L
  other_points : other.1 = R

set_option maxHeartbeats 800000 in
theorem extract (D : Circumstances) (h : finalSubcases D) (hcounts : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hf : Circumstances.c D Q ∈ F D) (h2 : csz (Circumstances.c D) (Circumstances.c D Q) = 2)
    {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) : Nonempty (QuadLayout D Q) := by
  let f := Circumstances.c D Q
  obtain ⟨_, U, hUc, hUQ, _, hU3⟩ := quad_two_block_YSplit D h hf h2 Q hq hcounts rfl
  have hQf : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hC : cblk (Circumstances.c D) f = {Q, U} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hQf (singleton_subset_iff.mpr hUc))
    rw [card_pair hUQ.symm]
    exact h2.le
  let L := Q.1 ∩ Y D
  let R := U.1 ∩ Y D
  obtain ⟨hL, hR, hYR, hLR⟩ := sameClass_Y_split D h hf hUQ.symm hC
  obtain ⟨root, hroot⟩ := chooseRoot D hw
  obtain ⟨g, hg, j, hj, hgj, hg3, hj3⟩ := free_three_classes D h
  have hfg : f ≠ g := fun he => by
    have hf2 : csz (Circumstances.c D) f = 2 := h2
    rw [he, hg3] at hf2
    omega
  have hfj : f ≠ j := fun he => by
    have hf2 : csz (Circumstances.c D) f = 2 := h2
    rw [he, hj3] at hf2
    omega
  have hg1 := oneFromEachHalf D h hf hg hfg hg3 hUQ.symm hC
  have hj1 := oneFromEachHalf D h hf hj hfj hj3 hUQ.symm hC
  obtain ⟨M⟩ := C00OProof_W012FreeLayout.construct D h hcounts hf hg hj hgj h2 hg3 hj3 Q hq rfl root
    (hroot.symm ▸ hwQ) L R hYR hLR hL hR
    (fun T ht => (hg1 T ht).1) (fun T ht => (hg1 T ht).2)
    (fun T ht => (hj1 T ht).1) (fun T ht => (hj1 T ht).2)
  have hZero : M.points.W 0 = w := by rw [M.points_W, rootedZero, hroot]
  have hwL : w ∉ L := by
    have hW := Wset_eq D ▸ mem_union_left (W34 D) hw
    exact fun he => (mem_sdiff.mp hW).2 (mem_insert_of_mem (mem_inter.mp he).2)
  have hQL : Q.1 = insert w L := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hwQ inter_subset_left)
    rw [card_insert_of_notMem hwL, hq]
    change 4 ≤ (Q.1 ∩ Y D).card + 1
    rw [hL]
  have hUR : U.1 = R := by
    symm
    apply eq_of_subset_of_card_le inter_subset_left
    rw [hU3]
    exact hR.ge
  exact ⟨⟨root, g, j, hg, hj, hgj, hfg, hfj, L, R, inter_subset_right, inter_subset_right, U, hUQ, (mem_filter.mp hUc).2,
    M, hZero.symm ▸ hQL, hUR⟩⟩

end C00OProof_W012Quad
end


section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00OProof_NormalizedCertificate
open C00OProof_NormalizedCertificate (block edge_test fold_vertices_test mergeEdgeMasks_exists unionEdges triples quads triplesFrom quadsFrom triples_eq quads_eq eligible ordinaryAt extraClass disjoint xEdges mkState admissible admissible_mem)

namespace C00OProof_MaskBridge

theorem block_eq_of_mem {a b : List Nat} (h : ∀ v, v ∈ a ↔ v ∈ b) :
    block a = block b := by
  have hv : (block a).vertices = (block b).vertices := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i ∈ a
    · simp [block, fold_vertices_test, hi, (h i).mp hi]
    · have hj : i ∉ b := fun hj => hi ((h i).mpr hj)
      simp [block, fold_vertices_test, hi, hj]
  have he : (block a).edges = (block b).edges := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit : (block a).edges.testBit i = true ↔ (block b).edges.testBit i = true := by
      rw [edge_test, edge_test]
      simp only [h]
    cases hleft : (block a).edges.testBit i <;>
      cases hright : (block b).edges.testBit i <;>
      simp_all
  cases hl : block a
  cases hr : block b
  simp_all

private def merge (bs : List Block) (acc : Nat) : Option Nat :=
  bs.foldlM (m := Option) (fun acc b =>
    if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc

private theorem merge_value {bs : List Block} {acc k : Nat}
    (h : merge bs acc = some k) :
    (bs.map Block.edges).foldl (· ||| ·) acc = k := by
  induction bs generalizing acc with
  | nil => simpa [merge] using h
  | cons a tail ih =>
    have hf : merge (a :: tail) acc =
        if acc &&& a.edges == 0 then merge tail (acc ||| a.edges) else none := by
      simp only [merge, List.foldlM_cons]
      split <;> rfl
    rw [hf] at h
    split at h
    · exact ih h
    · contradiction

theorem merge_fixed (bs : List Block)
    (h : bs.Pairwise fun a b => a.edges &&& b.edges = 0) :
    unionEdges bs = some ((bs.map Block.edges).foldl (· ||| ·) 0) := by
  obtain ⟨k, hk⟩ := mergeEdgeMasks_exists bs 0 h (by simp)
  have hm : merge bs 0 = some k := hk
  have he := merge_value hm
  change merge bs 0 = _
  rw [he]
  exact hm

theorem fold_edges_avoids (bs : List Block) {acc : Nat} (b : Block)
    (ha : acc &&& b.edges = 0) (h : ∀ a ∈ bs, a.edges &&& b.edges = 0) :
    ((bs.map Block.edges).foldl (· ||| ·) acc) &&& b.edges = 0 := by
  induction bs generalizing acc with
  | nil => exact ha
  | cons a tail ih =>
    change ((tail.map Block.edges).foldl (· ||| ·) (acc ||| a.edges)) &&& b.edges = 0
    apply ih
    · rw [Nat.and_or_distrib_right, ha, h a (by simp)]
      rfl
    · exact fun c hc => h c (List.mem_cons_of_mem _ hc)


private theorem triple_list_mem {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 11) :
    [a, b, c] ∈ triplesFrom (List.range 11) := by
  unfold triplesFrom
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, by simp [hab, hbc]⟩

theorem triple_block_mem {points : List Nat} {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c]) : block points ∈ triples := by
  rw [block_eq_of_mem hpoints, triples_eq]
  exact List.mem_map.mpr ⟨[a, b, c], triple_list_mem hab hbc hc, rfl⟩

theorem quad_block_mem {points : List Nat} {a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c, d]) : block points ∈ quads := by
  rw [block_eq_of_mem hpoints, quads_eq]
  apply List.mem_map.mpr
  refine ⟨[a, b, c, d], ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  have hhead : a < ([b, c, d] : List Nat).head! := hab
  exact List.mem_filterMap.mpr ⟨[b, c, d], triple_list_mem hbc hcd hd, by rw [if_pos hhead]⟩

private theorem vertex_mask_bit (points : List Nat) (v : Nat) :
    (block points).vertices.testBit v = true ↔ v ∈ points := by
  simp [block, fold_vertices_test]

theorem avoids_vertex {points : List Nat} {v : Nat} (h : v ∉ points) :
    (block points).vertices &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.one_shiftLeft]
  by_cases hi : v = i
  · subst i
    have hv : (block points).vertices.testBit v = false := Bool.eq_false_iff.mpr
      (fun he => h ((vertex_mask_bit points v).mp he))
    simp [hv]
  · simp [Nat.testBit_two_pow_of_ne hi]

theorem ordinary_mem {state : State} {candidates : List Block} {points : List Nat} {v : Nat}
    (hc : block points ∈ candidates)
    (he : state.forbidden &&& (block points).edges = 0)
    (h : v ∉ points) : block points ∈ ordinaryAt (eligible state candidates) v := by
  simp [ordinaryAt, eligible, disjoint, hc, he, avoids_vertex h]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk11 :
    (∀ v : Fin 3, (7 : Nat).testBit v.val = true) := by
  have low_three_bit : ∀ v : Fin 3, (7 : Nat).testBit v.val = true := by
      decide +kernel
  exact low_three_bit

private theorem low_three_bit : ∀ v : Fin 3, (7 : Nat).testBit v.val = true := seqChk11

theorem extra_mem {state : State} {points : List Nat}
    (hc : block points ∈ triples)
    (hp : state.forbidden &&& (block points).edges = 0)
    (h3 : 3 ∉ points) (h4 : 4 ∉ points)
    (present absent : Fin 3) (hyes : present.val ∈ points) (hno : absent.val ∉ points) :
    block points ∈ extraClass (eligible state triples) := by
  have h34 : (block points).vertices &&& 24 = 0 := by
    change (block points).vertices &&& ((1 <<< 3) ||| (1 <<< 4)) = 0
    rw [Nat.and_or_distrib_left, avoids_vertex h3, avoids_vertex h4]
    rfl
  have hhit : (block points).vertices &&& 7 ≠ 0 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit present.val) he
    simp only [Nat.testBit_and, Nat.zero_testBit, low_three_bit,
      (vertex_mask_bit points present.val).mpr hyes, Bool.and_self] at hb
    contradiction
  have hmiss : (block points).vertices &&& 7 ≠ 7 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit absent.val) he
    have hbit : (block points).vertices.testBit absent.val = false := Bool.eq_false_iff.mpr
      (fun h => hno ((vertex_mask_bit points absent.val).mp h))
    simp only [Nat.testBit_and, low_three_bit, hbit, Bool.and_true] at hb
    contradiction
  simp [extraClass, eligible, disjoint, hc, hp, h34, hhit, hmiss]


/- A linear list of labeled blocks and reserved pairs gives an admissible
suffix for the W012 checker. -/
theorem admissible_w012_of_linear (raw : Raw) (a b c d : List Nat)
    (ha : block a ∈ triples) (hb : block b ∈ triples)
    (hc : block c ∈ triples) (hd : block d ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c) (h3 : 3 ∉ d) (h4 : 4 ∉ d)
    (yes no : Fin 3) (hyes : yes.val ∈ d) (hno : no.val ∉ d)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, block d]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState false raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push (block d).vertices) ∈ admissible state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, false⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState false raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, block d]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  have hdd := extra_mem (state := state) hd (hres (block d) (by simp)) h3 h4 yes no hyes hno
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA (block d) (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB (block d) (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 (block d) (by simp)
  refine ⟨state, hm, admissible_mem haa hbb hcc hdd ?_ ?_ ?_⟩
  · simp [disjoint, hab]
  · simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  · simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]

end C00OProof_MaskBridge
end


section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00OProof_NormalizedCertificate C00OProof_MaskBridge
open C00OProof_NormalizedCertificate (block linear_masks triples quads)

namespace C00OProof_EncodedFamily

variable {V : Type} [DecidableEq V]

private def Encodes (label : V ↪ Fin 12) (points : List Nat) (s : Finset V) : Prop :=
  ∀ n : Nat, n ∈ points ↔ ∃ v ∈ s, (label v).val = n

private noncomputable def enumerate (label : V ↪ Fin 12) (s : Finset V) : List Nat :=
  s.toList.map fun v => (label v).val

theorem enumerate_encodes (label : V ↪ Fin 12) (s : Finset V) :
    Encodes label (enumerate label s) s := by
  intro n
  simp [enumerate]

theorem block_eq_of_encoding {label : V ↪ Fin 12} {points : List Nat} {s : Finset V}
    (h : Encodes label points s) : block points = block (enumerate label s) :=
  block_eq_of_mem fun n => (h n).trans ((enumerate_encodes label s) n).symm

theorem masks_eq_of_family_encoding {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (h : List.Forall₂ (Encodes label) points blocks) :
    points.map block = blocks.map (fun s => block (enumerate label s)) := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp [block_eq_of_encoding he, ih]

theorem mask_linear {label : V ↪ Fin 12} {xs ys : List Nat} {s t : Finset V}
    (hx : Encodes label xs s) (hy : Encodes label ys t) (hlin : (s ∩ t).card ≤ 1) :
    (block xs).edges &&& (block ys).edges = 0 := by
  apply linear_masks
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hx n).mp hn
    exact (label v).isLt
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hy n).mp hn
    exact (label v).isLt
  · intro n hn m hm hn' hm'
    obtain ⟨a, ha, hr⟩ := (hx n).mp hn
    obtain ⟨b, hb, hs⟩ := (hx m).mp hm
    obtain ⟨a', ha', hr'⟩ := (hy n).mp hn'
    obtain ⟨b', hb', hs'⟩ := (hy m).mp hm'
    have ea : a = a' := label.injective (Fin.ext (hr.trans hr'.symm))
    have eb : b = b' := label.injective (Fin.ext (hs.trans hs'.symm))
    have e := card_le_one.mp hlin a (mem_inter.mpr ⟨ha, ea.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, eb.symm ▸ hb'⟩)
    exact hr.symm.trans ((congrArg (fun v => (label v).val) e).trans hs)

theorem family_mask_linear {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (he : List.Forall₂ (Encodes label) points blocks)
    (hl : blocks.Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    (points.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  rw [masks_eq_of_family_encoding he, List.pairwise_map]
  exact hl.imp fun h => mask_linear (enumerate_encodes label _) (enumerate_encodes label _) h

private def embedIndex (label : V ↪ Fin 12) : V ↪ Nat :=
  ⟨fun v => (label v).val, fun _ _ he => label.injective (Fin.ext he)⟩

theorem triple_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 3)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ triples := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcxs : c ∈ xs := (hs c).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he c).mp hcxs
    apply triple_block_mem hab hbc (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

theorem quad_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 4)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ quads := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hdxs : d ∈ xs := (hs d).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he d).mp hdxs
    apply quad_block_mem hab hbc hcd (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

end C00OProof_EncodedFamily
end


section
/- Encode the two blocks in the distinguished color. -/

open Finset C00OProof_EncodedFamily
open private V B I Triples cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  colorSize finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W w0 w1 w2 i3 wCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW rootedW outerW proper_disjoint distinguishedExtra_shape)
open C00OProof_W012Labels (rootedOrdinary rootedOuter chooseRoot)

namespace C00OProof_W012Extra

private noncomputable def label (p : C00OProof_LabelParts.Parts V) : V ↪ Fin 12 :=
  (p.label (by decide)).toEmbedding

private theorem label_W (p : C00OProof_LabelParts.Parts V) (i : Fin 5) :
    (label p (p.W i)).val = i.val := p.label_W (by decide) i

private theorem label_x (p : C00OProof_LabelParts.Parts V) : (label p p.x).val = 11 :=
  p.label_x (by decide)

theorem avoids_named_point {p : C00OProof_LabelParts.Parts V} {s : B} {vs : List Nat}
    {u : V} {n : Nat} (he : Encodes (label p) vs s) (hn : (label p u).val = n)
    (hu : u ∉ s) : n ∉ vs := by
  intro h
  obtain ⟨v, hv, hvn⟩ := (he n).mp h
  have e := (label p).injective (Fin.ext (hvn.trans hn.symm))
  exact hu (e ▸ hv)

theorem label_outer₃ (D : Circumstances) (root : Fin 3) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) : (label p (SubA2Frame.w3 (Circumstances.labels D))).val = 3 := by
  have he : p.W 3 = SubA2Frame.w3 (Circumstances.labels D) := by
    rw [hp]
    exact rootedOuter D root 0
  rw [← he]
  exact label_W p 3

theorem label_outer₄ (D : Circumstances) (root : Fin 3) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) : (label p (SubA2Frame.w4 (Circumstances.labels D))).val = 4 := by
  have he : p.W 4 = SubA2Frame.w4 (Circumstances.labels D) := by
    rw [hp]
    exact rootedOuter D root 1
  rw [← he]
  exact label_W p 4

theorem tx_encoding (D : Circumstances) (root : Fin 3) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) (hx : p.x = Circumstances.x D) :
    Encodes (label p) [3, 4, 11] (SubA2Frame.Tx (Circumstances.labels D)).1 := by
  intro n
  have hx' : (label p (Circumstances.x D)).val = 11 := hx ▸ label_x p
  rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  rw [hx', label_outer₃ D root p hp, label_outer₄ D root p hp]
  tauto

theorem all_below_x {D : Circumstances} {p : C00OProof_LabelParts.Parts V} (hx : p.x = Circumstances.x D)
    {s : B} (hs : Circumstances.x D ∉ s) : ∀ v ∈ s, (label p v).val < 11 := by
  intro v hv
  have hlt := (label p v).isLt
  have he : (label p v).val ≠ 11 := by
    intro he
    have hvx : v = p.x := (label p).injective (Fin.ext (he.trans (label_x p).symm))
    exact hs ((hvx.trans hx) ▸ hv)
  omega

theorem covered_w_index (D : Circumstances) (root : Fin 3) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) {w : V} (hw : w ∈ W D) :
    ∃ i : Fin 3, p.W (Fin.castAdd 2 i) = w ∧ (label p w).val = i.val := by
  obtain ⟨j, hj⟩ := chooseRoot D hw
  let i := Equiv.swap 0 root j
  have he : p.W (Fin.castAdd 2 i) = w := by
    rw [hp, rootedOrdinary]
    change ordinaryW D (Equiv.swap 0 root (Equiv.swap 0 root j)) = w
    rw [Equiv.swap_apply_self]
    exact hj
  refine ⟨i, he, ?_⟩
  rw [← he]
  exact label_W p (Fin.castAdd 2 i)

private structure ExtraRow (D : Circumstances) (p : C00OProof_LabelParts.Parts V) where
  T : ↑(Triples (Circumstances.M D))
  distinct : T ≠ SubA2Frame.Tx (Circumstances.labels D)
  color : Circumstances.c D T = i3 D
  size : T.1.card = 3
  below : ∀ v ∈ T.1, (label p v).val < 11
  avoidsThree : 3 ∉ enumerate (label p) T.1
  avoidsFour : 4 ∉ enumerate (label p) T.1
  present : Fin 3
  absent : Fin 3
  hasPresent : present.val ∈ enumerate (label p) T.1
  lacksAbsent : absent.val ∉ enumerate (label p) T.1

set_option maxHeartbeats 800000 in
theorem extra_encoding (D : Circumstances) (hc : colorSize D = 2) (h : finalSubcases D)
    (root : Fin 3) (p : C00OProof_LabelParts.Parts V) (hp : p.W = rootedW D root)
    (hx : p.x = Circumstances.x D) : Nonempty (ExtraRow D p) := by
  obtain ⟨T, hneq, hcT, hT3, _, hw, _⟩ := distinguishedExtra_shape D hc h
  let F := Circumstances.labels D
  let Tx := SubA2Frame.Tx F
  have hdisj := proper_disjoint D
    (show Tx ∈ cblk (Circumstances.c D) (i3 D) from
      mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc F⟩)
    (show T ∈ cblk (Circumstances.c D) (i3 D) from mem_filter.mpr ⟨mem_attach _ _, hcT⟩) hneq.symm
  have hnone {v : V} (hv : v ∈ ({Circumstances.x D, SubA2Frame.w3 F, SubA2Frame.w4 F} : B)) :
      v ∉ T.1 := by
    intro hvT
    exact disjoint_left.mp hdisj ((SubA2Frame.hTx_eq F).symm ▸ hv) hvT
  have hWCard : (W D).card = 3 := by
    simp [W, w0, w1, w2, F, SubA2Frame.hw01 F, SubA2Frame.hw02 F, SubA2Frame.hw12 F]
  have hchoose : wCount D = 1 ∨ wCount D = 2 :=
    h.1.elim (fun he => Or.inl he.1) (fun he => Or.inr he.1)
  have hpos : 0 < (T.1 ∩ W D).card := by
    rcases hchoose with he | he <;> rw [hw, he] <;> decide
  have hbound : (T.1 ∩ W D).card < 3 := by
    rcases hchoose with he | he <;> rw [hw, he] <;> decide
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  have hnot : ¬ W D ⊆ T.1 := fun he => by
    rw [inter_eq_right.mpr he, hWCard] at hbound
    omega
  obtain ⟨v, hvW, hv⟩ := not_subset.mp hnot
  obtain ⟨yes, _, hy⟩ := covered_w_index D root p hp (mem_inter.mp hu).2
  obtain ⟨no, _, hn⟩ := covered_w_index D root p hp hvW
  let he := enumerate_encodes (label p) T.1
  refine ⟨⟨T, hneq, hcT, hT3, all_below_x hx (hnone (by simp)), ?_, ?_, yes, no, ?_, ?_⟩⟩
  · exact avoids_named_point he (label_outer₃ D root p hp) (hnone (mem_insert_of_mem (mem_insert.mpr (Or.inl rfl))))
  · exact avoids_named_point he (label_outer₄ D root p hp) (hnone (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  · exact (he _).mpr ⟨u, (mem_inter.mp hu).1, hy⟩
  · exact avoids_named_point he hn hv

end C00OProof_W012Extra
end


section
/- The nine reserved pairs through label 11 share no pair with a block
that avoids label 11. The fixed block through 11 avoids the nine pairs. -/

open C00OProof_NormalizedCertificate
open C00OProof_NormalizedCertificate (rawW012 block xEdges Tx linear_masks disjoint)

namespace C00OProof_W012FixedEdges

private theorem avoids_x_edge (vs e : List Nat) (hvs : ∀ n ∈ vs, n < 11)
    (he : e ∈ xEdges) : (block vs).edges &&& (block e).edges = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hlt : i < 11 := by
    rcases List.mem_append.mp hi with hi | hi
    · have := List.mem_range.mp hi
      omega
    · obtain ⟨j, hj, hi⟩ := List.mem_range'.mp hi
      omega
  apply linear_masks (fun n hn => Nat.lt_trans (hvs n hn) (by decide))
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
  · intro u hu v hv huE hvE
    have hU := hvs u hu
    have hV := hvs v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at huE hvE
    rcases huE with rfl | rfl <;> rcases hvE with rfl | rfl <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk12 :
    (    rawW012.all (fun r => (r.1 ++ r.2).all
      (fun vs => vs == Tx || vs.all (fun n => decide (n < 11)))) = true) ∧
    (    xEdges.all (fun e => disjoint (block Tx).edges (block e).edges) = true) := by
  have raw_avoids_x_except_Tx :     rawW012.all (fun r => (r.1 ++ r.2).all
      (fun vs => vs == Tx || vs.all (fun n => decide (n < 11)))) = true := by
      decide +kernel
  have Tx_avoids_x_edges :     xEdges.all (fun e => disjoint (block Tx).edges (block e).edges) = true := by
      decide +kernel
  exact ⟨raw_avoids_x_except_Tx, Tx_avoids_x_edges⟩

private theorem raw_avoids_x_except_Tx :     rawW012.all (fun r => (r.1 ++ r.2).all
      (fun vs => vs == Tx || vs.all (fun n => decide (n < 11)))) = true := seqChk12.1
private theorem Tx_avoids_x_edges :     xEdges.all (fun e => disjoint (block Tx).edges (block e).edges) = true := seqChk12.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk13 :
    (    (xEdges.map block).Pairwise (fun s t => s.edges &&& t.edges = 0)) := by
  have x_pairwise :     (xEdges.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
      decide +kernel
  exact x_pairwise

private theorem x_pairwise :     (xEdges.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := seqChk13

private theorem raw_compatible (r : Raw) (hr : r ∈ rawW012) (vs : List Nat)
    (hv : vs ∈ r.1 ++ r.2) (e : List Nat) (he : e ∈ xEdges) :
    (block vs).edges &&& (block e).edges = 0 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp raw_avoids_x_except_Tx r hr) vs hv
  rcases Bool.or_eq_true_iff.mp hh with hTx | hb
  · rw [beq_iff_eq.mp hTx]
    exact beq_iff_eq.mp (List.all_eq_true.mp Tx_avoids_x_edges e he)
  · apply avoids_x_edge vs e _ he
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp hb n hn)

theorem add_x_edges (r : Raw) (hr : r ∈ rawW012) (suffix : List (List Nat))
    (hbound : ∀ s ∈ suffix, ∀ n ∈ s, n < 11)
    (hlin : ((r.1.map block ++ r.2.map block) ++ suffix.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0)) :
    ((r.1.map block ++ (r.2 ++ xEdges).map block) ++ suffix.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0) := by
  let a := r.1.map block ++ r.2.map block
  let b := xEdges.map block
  let c := suffix.map block
  obtain ⟨hA, hC, hAC⟩ := List.pairwise_append.mp hlin
  have hAB : (a ++ b).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
    refine List.pairwise_append.mpr ⟨hA, x_pairwise, ?_⟩
    intro s hs t ht
    change s ∈ r.1.map block ++ r.2.map block at hs
    rw [← List.map_append] at hs
    obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact raw_compatible r hr vs hvs e he
  have hAll : ((a ++ b) ++ c).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
    refine List.pairwise_append.mpr ⟨hAB, hC, ?_⟩
    intro s hs t ht
    rcases List.mem_append.mp hs with ha | hb
    · exact hAC s ha t ht
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp ht
      rw [Nat.and_comm]
      exact avoids_x_edge vs e (hbound vs hvs) he
  simpa [a, b, c, List.map_append, List.append_assoc] using hAll

end C00OProof_W012FixedEdges
end


section
/- The fixed rows of the W012 certificate encode nine actual large
blocks and two actual assigned pairs. -/

open Finset C00OProof_EncodedFamily C00OProof_NormalizedCertificate C00OProof_W012Extra
open private V B Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OProof_NormalizedCertificate (associate Tx rawW012)
open C00OProof_W012Raw (slots)

namespace C00OProof_W012Rows

private abbrev QLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) :=
  C00OProof_W012Quad.QuadLayout D Q

private def raw {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : Raw :=
  let m := K.free
  C00OProof_W012Raw.layout m.partnerG m.partnerJ
    (m.slotsG 0) (m.slotsG 1) (m.slotsG 2) (m.slotsJ 0) (m.slotsJ 1) (m.slotsJ 2) m.matching.shift

theorem raw_mem {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    raw K ∈ rawW012 := K.free.raw_mem

private def firstRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matching.first i).1

private def secondRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matching.second i).1

private def fixedRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  firstRows K ++ secondRows K ++ [Q, K.other, SubA2Frame.Tx (Circumstances.labels D)]

private def freePairs {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : List B :=
  [{K.free.points.W 0, K.free.points.W K.free.partnerG},
    {K.free.points.W 0, K.free.points.W K.free.partnerJ}]

private theorem encodes_triple (p : C00OProof_LabelParts.Parts V) (w : Fin 5) (a b : Fin 3) :
    Encodes (label p) [w.val, 5 + a.val, 8 + b.val] {p.W w, p.Y0 a, p.Y1 b} := by
  intro n
  have hw : (label p (p.W w)).val = w.val := p.label_W (by decide) w
  have ha : (label p (p.Y0 a)).val = 5 + a.val := p.label_Y0 (by decide) a
  have hb : (label p (p.Y1 b)).val = 8 + b.val := p.label_Y1 (by decide) b
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left, hw, ha, hb]
  tauto

private theorem encodes_pair (p : C00OProof_LabelParts.Parts V) (a b : Fin 5) :
    Encodes (label p) [a.val, b.val] {p.W a, p.W b} := by
  intro n
  have ha : (label p (p.W a)).val = a.val := p.label_W (by decide) a
  have hb : (label p (p.W b)).val = b.val := p.label_W (by decide) b
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left, ha, hb]
  tauto

private theorem half_mem (k n : Nat) :
    n ∈ [k, k + 1, k + 2] ↔ ∃ i : Fin 3, k + i.val = n := by
  constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h0 | h1 | h2)
    · exact ⟨0, (Nat.add_zero k).trans h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

private theorem half_encoding (p : C00OProof_LabelParts.Parts V) (k : Nat) {S : B}
    (e : Fin 3 ≃ ↥S) (h : ∀ i, (label p (e i).1).val = k + i.val) :
    Encodes (label p) [k, k + 1, k + 2] S := by
  intro n
  rw [half_mem]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(e i).1, (e i).2, (h i).trans hi⟩
  · rintro ⟨v, hv, he⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
    exact ⟨i, (h i).symm.trans (by rw [hi]; exact he)⟩

private theorem encoded_left {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [5, 6, 7] K.L := by
  apply half_encoding K.free.points 5 K.free.matching.left
  intro i
  rw [← K.free.points_L i]
  exact K.free.points.label_Y0 (by decide) i

private theorem encoded_right {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [8, 9, 10] K.R := by
  apply half_encoding K.free.points 8 K.free.matching.right
  intro i
  rw [← K.free.points_R i]
  exact K.free.points.label_Y1 (by decide) i

private theorem encoded_Q {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [0, 5, 6, 7] Q.1 := by
  intro n
  rw [K.quad_points, List.mem_cons, encoded_left K n]
  simp only [mem_insert, exists_eq_or_imp]
  have h0 : (label K.free.points (K.free.points.W 0)).val = 0 :=
    K.free.points.label_W (by decide) 0
  rw [h0]
  tauto

theorem fixed_rows_encoding {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    List.Forall₂ (Encodes (label K.free.points))
      (raw K).1 ((fixedRows K).map Subtype.val) := by
  let M := K.free
  have hg (i : Fin 3) :
      Encodes (label M.points) [(M.slotsG i).val, 5 + i.val, 8 + i.val] (M.matching.first i).1.1 := by
    rw [M.first_triples]
    exact encodes_triple M.points (M.slotsG i) i i
  have hj (i : Fin 3) :
      Encodes (label M.points) [(M.slotsJ i).val, 5 + i.val, 8 + (i + M.matching.shift).val]
        (M.matching.second i).1.1 := by
    rw [M.second_triples]
    exact encodes_triple M.points (M.slotsJ i) i (i + M.matching.shift)
  have hU : Encodes (label M.points) [8, 9, 10] K.other.1 :=
    K.other_points.symm ▸ encoded_right K
  exact .cons (hg 0) (.cons (hg 1) (.cons (hg 2)
    (.cons (hj 0) (.cons (hj 1) (.cons (hj 2) (.cons (encoded_Q K)
      (.cons hU (.cons (tx_encoding D K.root M.points M.points_W M.points_x) .nil))))))))

theorem fixed_pairs_encoding {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    List.Forall₂ (Encodes (label K.free.points)) (raw K).2 (freePairs K) := by
  exact .cons (encodes_pair _ 0 K.free.partnerG) (.cons (encodes_pair _ 0 K.free.partnerJ) .nil)

end C00OProof_W012Rows
end


section
/- Encode the nine fixed large blocks and the assigned pairs when the
quad belongs to the ordinary part of the layout. -/

open Finset C00OProof_EncodedFamily C00OProof_NormalizedCertificate C00OProof_W012Extra
open private V B I Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W W34 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (ordinaryW ordinaryW_mem rootedW)
open C00OProof_W012Labels (rootedOrdinary)
open C00OProof_W012Rows (encodes_triple encodes_pair half_encoding half_mem)
open C00OProof_NormalizedCertificate (W012 rawOutside)

namespace C00OProof_ORows

private abbrev QLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) :=
  C00OProof_OQuad.Layout D Q

private def raw {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : Raw :=
  let M := K.free.matchings
  let G := K.free.firstSlots
  let J := K.free.secondSlots
  C00OProof_OutsideRaw.layoutO G.pair J.pair
    (G.index (M.first 0)) (G.index (M.first 1)) (G.index (M.first 2))
    (J.index (M.second 0)) (J.index (M.second 1)) (J.index (M.second 2))
    M.shift K.crossIndex K.outerIndex

theorem raw_mem {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    raw K ∈ rawOutside true := K.free.raw_mem K.crossIndex K.outerIndex K.outer_ok

private def firstRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matchings.first i).1

private def secondRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matchings.second i).1

private def fixedRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  firstRows K ++ secondRows K ++ [K.plain.T, K.plain.U, SubA2Frame.Tx (Circumstances.labels D)]

private def optionalPair (p : C00OProof_LabelParts.Parts V) (q : C00OProof_OutsideRaw.PairChoice) : List B :=
  match q with
  | none => []
  | some (a, b) => [{p.W a, p.W b}]

private def freePairs {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : List B :=
  let P := K.free.points
  let u := P.W (Fin.castAdd 2 K.crossIndex)
  optionalPair P K.free.firstSlots.pair ++ optionalPair P K.free.secondSlots.pair ++
    [{u, P.W K.outerIndex}, (W D).erase u]

theorem ordinary_w_encoding (D : Circumstances) (root : Fin 3) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) : Encodes (label p) W012 (W D) := by
  intro n
  change n ∈ [0, 0 + 1, 0 + 2] ↔ _
  rw [half_mem]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨p.W (Fin.castAdd 2 i), ?_, (p.label_W (by decide) (Fin.castAdd 2 i)).trans
      ((Nat.zero_add i.val).symm.trans hi)⟩
    rw [hp, rootedOrdinary]
    exact ordinaryW_mem D _
  · rintro ⟨v, hv, he⟩
    obtain ⟨i, _, hi⟩ := covered_w_index D root p hp hv
    exact ⟨i, (Nat.zero_add i.val).trans (hi.symm.trans he)⟩

private theorem encoded_left {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [5, 6, 7] K.plain.T.1 := by
  apply half_encoding K.free.points 5 K.free.matchings.left
  intro i
  rw [← K.free.points_L i]
  exact K.free.points.label_Y0 (by decide) i

private theorem encoded_right {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [8, 9, 10] K.plain.U.1 := by
  apply half_encoding K.free.points 8 K.free.matchings.right
  intro i
  rw [← K.free.points_R i]
  exact K.free.points.label_Y1 (by decide) i

theorem fixed_rows_encoding {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    List.Forall₂ (Encodes (label K.free.points))
      (raw K).1 ((fixedRows K).map Subtype.val) := by
  let P := K.free.points
  let M := K.free.matchings
  have hg (i : Fin 3) : Encodes (label P)
      [(K.free.firstSlots.index (M.first i)).val, 5 + i.val, 8 + i.val] (M.first i).1.1 := by
    rw [K.free.first_triples]
    exact encodes_triple P (K.free.firstSlots.index (M.first i)) i i
  have hj (i : Fin 3) : Encodes (label P)
      [(K.free.secondSlots.index (M.second i)).val, 5 + i.val, 8 + (i + M.shift).val]
        (M.second i).1.1 := by
    rw [K.free.second_triples]
    exact encodes_triple P (K.free.secondSlots.index (M.second i)) i (i + M.shift)
  exact .cons (hg 0) (.cons (hg 1) (.cons (hg 2)
    (.cons (hj 0) (.cons (hj 1) (.cons (hj 2) (.cons (encoded_left K)
      (.cons (encoded_right K)
        (.cons (tx_encoding D K.ordinary.root P K.free.points_W K.free.points_x) .nil))))))))

private theorem optional_encoding (p : C00OProof_LabelParts.Parts V) (q : C00OProof_OutsideRaw.PairChoice) :
    List.Forall₂ (Encodes (label p)) (C00OProof_OutsideRaw.choice q).2 (optionalPair p q) := by
  cases q with
  | none => exact .nil
  | some ab =>
    obtain ⟨a, b⟩ := ab
    exact .cons (encodes_pair p a b) .nil

private theorem erase_encoding (D : Circumstances) (root : Fin 3) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) (j : Fin 3) :
    Encodes (label p) (W012.erase j.val) ((W D).erase (p.W (Fin.castAdd 2 j))) := by
  intro n
  have hN : W012.Nodup := by decide +kernel
  rw [hN.mem_erase_iff, ordinary_w_encoding D root p hp n]
  have hname : (label p (p.W (Fin.castAdd 2 j))).val = j.val := p.label_W (by decide) _
  constructor
  · rintro ⟨hn, v, hv, he⟩
    have hne : v ≠ p.W (Fin.castAdd 2 j) := fun h => hn (he.symm.trans (h.symm ▸ hname))
    exact ⟨v, mem_erase.mpr ⟨hne, hv⟩, he⟩
  · rintro ⟨v, hv, he⟩
    have hv' := mem_erase.mp hv
    refine ⟨?_, v, hv'.2, he⟩
    intro hen
    exact hv'.1 ((label p).injective (Fin.ext (he.trans (hen.trans hname.symm))))

theorem fixed_pairs_encoding {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    List.Forall₂ (Encodes (label K.free.points)) (raw K).2 (freePairs K) := by
  let p := K.free.points
  exact List.rel_append
    (List.rel_append (optional_encoding p K.free.firstSlots.pair)
      (optional_encoding p K.free.secondSlots.pair))
    (.cons (encodes_pair p (Fin.castAdd 2 K.crossIndex) K.outerIndex)
      (.cons (erase_encoding D K.ordinary.root p K.free.points_W K.crossIndex) .nil))

end C00OProof_ORows
end


section
/- The nine reserved pairs through label 11 share no pair with a block
that avoids label 11. The fixed block through 11 avoids the nine pairs. -/

open C00OProof_NormalizedCertificate
open C00OProof_NormalizedCertificate (rawOutside block xEdges Tx associate ordinarySlots permutations3 W012 W34)

open C00OProof_W012FixedEdges (Tx_avoids_x_edges x_pairwise avoids_x_edge)

namespace C00OProof_OFixedEdges

private def boundedRows (rows : List (List Nat)) : Bool :=
  rows.all fun vs => vs.all fun n => decide (n < 11)

private theorem bounded_rows {rows : List (List Nat)} (h : boundedRows rows = true)
    {vs : List Nat} (hv : vs ∈ rows) {i : Nat} (hi : i ∈ vs) : i < 11 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h vs hv) i hi)

private theorem associate_bound {rows : List (List Nat)} (hlen : rows.length = 3)
    (hb : boundedRows rows = true) (shift : Nat)
    {vs : List Nat} (hv : vs ∈ associate rows shift) : ∀ i ∈ vs, i < 11 := by
  obtain ⟨⟨ws, j⟩, hj, rfl⟩ := List.mem_map.mp hv
  have hws : ws ∈ rows := List.fst_mem_of_mem_zipIdx hj
  have hlt := List.snd_lt_of_mem_zipIdx hj
  have hm := Nat.mod_lt (j + shift) (show 0 < 3 by decide)
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact bounded_rows hb hws hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk14 :
    (    ordinarySlots.all (fun r =>
      r.1.length == 3 && boundedRows r.1 && boundedRows r.2 &&
        (permutations3 r.1).all (fun xs => xs.length == 3 && boundedRows xs)) = true) := by
  have ordinary_bounds :     ordinarySlots.all (fun r =>
      r.1.length == 3 && boundedRows r.1 && boundedRows r.2 &&
        (permutations3 r.1).all (fun xs => xs.length == 3 && boundedRows xs)) = true := by
      decide +kernel
  exact ordinary_bounds

private theorem ordinary_bounds :     ordinarySlots.all (fun r =>
      r.1.length == 3 && boundedRows r.1 && boundedRows r.2 &&
        (permutations3 r.1).all (fun xs => xs.length == 3 && boundedRows xs)) = true := seqChk14

private theorem raw_avoids_x_except_Tx (r : Raw) (hr : r ∈ rawOutside true)
    (vs : List Nat) (hv : vs ∈ r.1 ++ r.2) : vs = Tx ∨ ∀ n ∈ vs, n < 11 := by
  unfold rawOutside at hr
  simp only [if_pos rfl, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨⟨a, ea⟩, ha, ⟨b, eb⟩, hb, shift, _, bs, hbs, w, hw, u, hu, rfl⟩ := hr
  have ha' := List.all_eq_true.mp ordinary_bounds (a, ea) ha
  have hb' := List.all_eq_true.mp ordinary_bounds (b, eb) hb
  simp only [Bool.and_eq_true, beq_iff_eq] at ha' hb'
  have hp := List.all_eq_true.mp hb'.2 bs hbs
  rw [Bool.and_eq_true, beq_iff_eq] at hp
  rcases List.mem_append.mp hv with h | h
  · rcases List.mem_append.mp h with hab | hc
    · rcases List.mem_append.mp hab with haa | hbb
      · exact Or.inr (associate_bound ha'.1.1.1 ha'.1.1.2 0 haa)
      · exact Or.inr (associate_bound hp.1 hp.2 shift hbb)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · right
        simp
      · right
        simp
      · exact Or.inl rfl
  · rcases List.mem_append.mp h with hab | hc
    · rcases List.mem_append.mp hab with ha | hb
      · exact Or.inr (fun _ hi => bounded_rows ha'.1.2 ha hi)
      · exact Or.inr (fun _ hi => bounded_rows hb'.1.2 hb hi)
    · have hw' : w < 11 := List.all_eq_true.mp (by decide : W34.all (fun i => decide (i < 11)) = true) w hw |> of_decide_eq_true
      have hu' : u < 11 := List.all_eq_true.mp (by decide : W012.all (fun i => decide (i < 11)) = true) u hu |> of_decide_eq_true
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      right
      intro n hn
      rcases hc with rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hu'
        · exact hw'
      · exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : W012.all (fun i => decide (i < 11)) = true) n (List.mem_of_mem_erase hn))

private theorem raw_compatible (r : Raw) (hr : r ∈ rawOutside true) (vs : List Nat)
    (hv : vs ∈ r.1 ++ r.2) (e : List Nat) (he : e ∈ xEdges) :
    (block vs).edges &&& (block e).edges = 0 := by
  rcases raw_avoids_x_except_Tx r hr vs hv with rfl | hb
  · exact beq_iff_eq.mp (List.all_eq_true.mp Tx_avoids_x_edges e he)
  · exact avoids_x_edge vs e hb he

theorem add_x_edges (r : Raw) (hr : r ∈ rawOutside true) (suffix : List (List Nat))
    (hbound : ∀ s ∈ suffix, ∀ n ∈ s, n < 11)
    (hlin : ((r.1.map block ++ r.2.map block) ++ suffix.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0)) :
    ((r.1.map block ++ (r.2 ++ xEdges).map block) ++ suffix.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0) := by
  let a := r.1.map block ++ r.2.map block
  let b := xEdges.map block
  let c := suffix.map block
  obtain ⟨hA, hC, hAC⟩ := List.pairwise_append.mp hlin
  have hAB : (a ++ b).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
    refine List.pairwise_append.mpr ⟨hA, x_pairwise, ?_⟩
    intro s hs t ht
    change s ∈ r.1.map block ++ r.2.map block at hs
    rw [← List.map_append] at hs
    obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact raw_compatible r hr vs hvs e he
  have hAll : ((a ++ b) ++ c).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
    refine List.pairwise_append.mpr ⟨hAB, hC, ?_⟩
    intro s hs t ht
    rcases List.mem_append.mp hs with ha | hb
    · exact hAC s ha t ht
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp ht
      rw [Nat.and_comm]
      exact avoids_x_edge vs e (hbound vs hvs) he
  simpa [a, b, c, List.map_append, List.append_assoc] using hAll

end C00OProof_OFixedEdges
end


section
/- Positive colorings for the O quad case. The point masks and
suffix checker are shared with the W012 certificate. -/

open C00OProof_NormalizedCertificate
open C00OProof_NormalizedCertificate (rawW34 rawOutside packState unpack mkState admissible checkSuffixes SlotChoice ordinarySlots shifts permutations3 W34 W012 associate Tx checked_suffix_color required fitPairs)

namespace C00OProof_SharedO

private def packedStates : Array (Array Nat) := #[
  #[
    0x1001801c01a01d01781001021d41789ad1030e001c0304882448908484243,
    0x1001801c01a01d01781001021d41789ae1030e001c0304882448908484243,
    0x1001801c01a01d01781001021d41791ac9030e001c0304882448908484243,
    0x1001801c01a01d01781001021d417a1ac9030e001c0304882448908484243,
    0x1001801c01a01d01781001021d51781ac5030e001c0304882448908484243,
    0x1001801c01a01d01781001021d61781ac5030e001c0304882448908484243,
    0x1001801c01a01d01781001321d414a9ad1030e001c0310882448908484243,
    0x1001801c01a01d01781001321d414a9ae1030e001c0310882448908484243,
    0x1001801c01a01d01781001321d414b1ac9030e001c0310882448908484243,
    0x1001801c01a01d01781001321d514a1ac5030e001c0310882448908484243,
    0x1001801c01a01d01781001321d614a1ac5030e001c0310882448908484243,
    0x1001801c01a01d01781001461921789ad1030e001c0304882450908484243,
    0x1001801c01a01d01781001461921789ae1030e001c0304882450908484243,
    0x1001801c01a01d01781001461921791ac9030e001c0304882450908484243,
    0x1001801c01a01d017810014619217a1ac9030e001c0304882450908484243,
    0x1001801c01a01d01781001461931781ac5030e001c0304882450908484243,
    0x1001801c01a01d017810018a1d41789271030e001c0304890448908484243,
    0x1001801c01a01d017810018a1d41791269030e001c0304890448908484243,
    0x1001801c01a01d017810018a1d417a1269030e001c0304890448908484243,
    0x1001801c01a01d017810018a1d51781265030e001c0304890448908484243,
    0x1001801c01a01d017810018a1d61781265030e001c0304890448908484243,
    0x1001801c01a01d01781001921461789ad1030e001c0304882448910484243,
    0x1001801c01a01d01781001921461789ae1030e001c0304882448910484243,
    0x1001801c01a01d01781001921461791ac9030e001c0304882448910484243,
    0x1001801c01a01d017810019214617a1ac9030e001c0304882448910484243,
    0x1001801c01a01d01781001921471781ac5030e001c0304882448910484243,
    0x1001801c01a01d01781001921781469ad1030e001c0308882444910488243,
    0x1001801c01a01d01781001921781469ae1030e001c0308882444910488243,
    0x1001801c01a01d01781001921781471ac9030e001c0308882444910488243,
    0x1001801c01a01d01781001921781ac9471030e001c0308884442910488245,
    0x1001801c01a01d01781001921781ad1469030e001c0308884442910488245,
    0x1001801c01a01d01781001921781ae1469030e001c0308884442910488245
  ],
  #[
    0x1001801c01a01d01781001921791461ac5030e001c0308882444910488243,
    0x1001801c01a01d01781001921791ac1465030e001c0308884442910488245,
    0x1001801c01a01d017810019217a1461ac5030e001c0308882444910488243,
    0x1001801c01a01d017810019217a1ac1465030e001c0308884442910488245,
    0x1001801c01a01d01781001d613214a9ad1030e001c0308882450910484243,
    0x1001801c01a01d01781001d613214a9ae1030e001c0308882450910484243,
    0x1001801c01a01d01781001d613214b1ac9030e001c0308882450910484243,
    0x1001801c01a01d01781001d613314a1ac5030e001c0308882450910484243,
    0x1001801c01a01d01781001d614a1329ad1030e001c0304882450910488243,
    0x1001801c01a01d01781001d614a1329ae1030e001c0304882450910488243,
    0x1001801c01a01d01781001d614a1331ac9030e001c0304882450910488243,
    0x1001801c01a01d01781001d614a1ac9331030e001c0302884450910488245,
    0x1001801c01a01d01781001d614a1ad1329030e001c0302884450910488245,
    0x1001801c01a01d01781001d614a1ae1329030e001c0302884450910488245,
    0x1001801c01a01d01781001d614b1321ac5030e001c0304882450910488243,
    0x1001801c01a01d01781001d614b1ac1325030e001c0302884450910488245,
    0x1001801c01a01d01781001d617812698b1030e001c0308882450910488245,
    0x1001801c01a01d01781001d617812718a9030e001c0308882450910488245,
    0x1001801c01a01d01781001d617818a9271030e001c0308884450910488243,
    0x1001801c01a01d01781001d617818b1269030e001c0308884450910488243,
    0x1001801c01a01d01781001d617912618a5030e001c0308882450910488245,
    0x1001801c01a01d01781001d617918a1265030e001c0308884450910488243,
    0x1001801c01a01d01781001d617a12618a5030e001c0308882450910488245,
    0x1001801c01a01d01781001d617a18a1265030e001c0308884450910488243,
    0x1001801c01a01d01781001d618a1789271030e001c0304888450910484243,
    0x1001801c01a01d01781001d618a1791269030e001c0304888450910484243,
    0x1001801c01a01d01781001d618a17a1269030e001c0304888450910484243,
    0x1001801c01a01d01781001d618b1781265030e001c0304888450910484243,
    0x1001801c01a01d01781301021d41499ad1030e001c0320882448908484243,
    0x1001801c01a01d01781301021d41499ae1030e001c0320882448908484243,
    0x1001801c01a01d01781301021d414b1ac9030e001c0320882448908484243,
    0x1001801c01a01d01781301021d51491ac5030e001c0320882448908484243
  ],
  #[
    0x1001801c01a01d01781301021d61491ac5030e001c0320882448908484243,
    0x1001801c01a01d01781301461901499ac9030e001c0320882450908484243,
    0x1001801c01a01d017813014619014a9ac9030e001c0320882450908484243,
    0x1001801c01a01d01781301461911489ac5030e001c0320882450908484243,
    0x1001801c01a01d01781301461921489ac5030e001c0320882450908484243,
    0x1001801c01a01d017813018a1d41489255030e001c0320890448908484243,
    0x1001801c01a01d017813018a1d41489265030e001c0320890448908484243,
    0x1001801c01a01d017813018a1d4149124d030e001c0320890448908484243,
    0x1001801c01a01d017813018a1d414a124d030e001c0320890448908484243,
    0x1001801c01a01d01781301921461499ad1030e001c0320882448910484243,
    0x1001801c01a01d01781301921461499ae1030e001c0320882448910484243,
    0x1001801c01a01d017813019214614b1ac9030e001c0320882448910484243,
    0x1001801c01a01d01781301921471491ac5030e001c0320882448910484243,
    0x1001801c01a01d01781301921491469ad1030e001c0320882444910488243,
    0x1001801c01a01d01781301921491469ae1030e001c0320882444910488243,
    0x1001801c01a01d01781301921491471ac9030e001c0320882444910488243,
    0x1001801c01a01d01781301921491ac9471030e001c0320884442910488245,
    0x1001801c01a01d01781301921491ad1469030e001c0320884442910488245,
    0x1001801c01a01d01781301921491ae1469030e001c0320884442910488245,
    0x1001801c01a01d017813019214b1461ac5030e001c0320882444910488243,
    0x1001801c01a01d017813019214b1ac1465030e001c0320884442910488245,
    0x1001801c01a01d01781301d61021499ac9030e001c0320882450910484243,
    0x1001801c01a01d01781301d610214a9ac9030e001c0320882450910484243,
    0x1001801c01a01d01781301d61031489ac5030e001c0320882450910484243,
    0x1001801c01a01d01781301d61481039ac9030e001c0320882450910488243,
    0x1001801c01a01d01781301d614812598a9030e001c0320882450910488245,
    0x1001801c01a01d01781301d614812698a9030e001c0320882450910488245,
    0x1001801c01a01d01781301d614818a9259030e001c0320884450910488243,
    0x1001801c01a01d01781301d614818a9269030e001c0320884450910488243,
    0x1001801c01a01d01781301d61481ac9039030e001c0320884450910488245,
    0x1001801c01a01d01781301d61491029ac5030e001c0320882450910488243,
    0x1001801c01a01d01781301d614912498a5030e001c0320882450910488245
  ],
  #[
    0x1001801c01a01d01781301d614918a124d030e001c0320884450910488243,
    0x1001801c01a01d01781301d61491ac102d030e001c0320884450910488245,
    0x1001801c01a01d01781301d614a1029ac5030e001c0320882450910488243,
    0x1001801c01a01d01781301d614a12498a5030e001c0320882450910488245,
    0x1001801c01a01d01781301d614a18a124d030e001c0320884450910488243,
    0x1001801c01a01d01781301d614a1ac102d030e001c0320884450910488245,
    0x1001801c01a01d01781301d618a1489255030e001c0320888450910484243,
    0x1001801c01a01d01781301d618a1489265030e001c0320888450910484243,
    0x1001801c01a01d01781301d618a149124d030e001c0320888450910484243,
    0x1001801c01a01d01781301d618a14a124d030e001c0320888450910484243,
    0x1001801c01a01d01781441021911789ad1030e001c0304882460908484243,
    0x1001801c01a01d01781441021911789ae1030e001c0304882460908484243,
    0x1001801c01a01d01781441021911791ac9030e001c0304882460908484243,
    0x1001801c01a01d017814410219117a1ac9030e001c0304882460908484243,
    0x1001801c01a01d01781441021931781ac5030e001c0304882460908484243,
    0x1001801c01a01d01781441321901499ac9030e001c0310882460908484243,
    0x1001801c01a01d017814413219014a9ac9030e001c0310882460908484243,
    0x1001801c01a01d01781441321911489ac5030e001c0310882460908484243,
    0x1001801c01a01d01781441321921489ac5030e001c0310882460908484243,
    0x1001801c01a01d017814418a1901789259030e001c0304890460908484243,
    0x1001801c01a01d017814418a1901789269030e001c0304890460908484243,
    0x1001801c01a01d017814418a191178124d030e001c0304890460908484243,
    0x1001801c01a01d017814418a192178124d030e001c0304890460908484243,
    0x1001801c01a01d01781441921031789ad1030e001c0304882460910484243,
    0x1001801c01a01d01781441921031789ae1030e001c0304882460910484243,
    0x1001801c01a01d01781441921031791ac9030e001c0304882460910484243,
    0x1001801c01a01d017814419210317a1ac9030e001c0304882460910484243,
    0x1001801c01a01d01781441921321499ad1030e001c0308882460910484243,
    0x1001801c01a01d01781441921321499ae1030e001c0308882460910484243,
    0x1001801c01a01d017814419213214b1ac9030e001c0308882460910484243,
    0x1001801c01a01d01781441921331491ac5030e001c0308882460910484243,
    0x1001801c01a01d01781441921491329ad1030e001c0304882460910488243
  ],
  #[
    0x1001801c01a01d01781441921491329ae1030e001c0304882460910488243,
    0x1001801c01a01d01781441921491331ac9030e001c0304882460910488243,
    0x1001801c01a01d01781441921491ac9331030e001c0302884460910488245,
    0x1001801c01a01d01781441921491ad1329030e001c0302884460910488245,
    0x1001801c01a01d01781441921491ae1329030e001c0302884460910488245,
    0x1001801c01a01d017814419214b1321ac5030e001c0304882460910488243,
    0x1001801c01a01d017814419214b1ac1325030e001c0302884460910488245,
    0x1001801c01a01d01781441921781039ad1030e001c0308882460910488243,
    0x1001801c01a01d01781441921781039ae1030e001c0308882460910488243,
    0x1001801c01a01d017814419217812598b1030e001c0308882460910488245,
    0x1001801c01a01d017814419217812718a9030e001c0308882460910488245,
    0x1001801c01a01d017814419217818a9271030e001c0308884460910488243,
    0x1001801c01a01d017814419217818b1259030e001c0308884460910488243,
    0x1001801c01a01d01781441921781ad1039030e001c0308884460910488245,
    0x1001801c01a01d01781441921781ae1039030e001c0308884460910488245,
    0x1001801c01a01d01781441921791031ac5030e001c0308882460910488243,
    0x1001801c01a01d017814419217912518a5030e001c0308882460910488245,
    0x1001801c01a01d017814419217918a1255030e001c0308884460910488243,
    0x1001801c01a01d01781441921791ac1035030e001c0308884460910488245,
    0x1001801c01a01d017814419217a1031ac5030e001c0308882460910488243,
    0x1001801c01a01d017814419217a12518a5030e001c0308882460910488245,
    0x1001801c01a01d017814419217a18a1255030e001c0308884460910488243,
    0x1001801c01a01d017814419217a1ac1035030e001c0308884460910488245,
    0x1001801c01a01d017814419218a1789271030e001c0304888460910484243,
    0x1001801c01a01d017814419218a1791259030e001c0304888460910484243,
    0x1001801c01a01d017814419218a17a1259030e001c0304888460910484243,
    0x1001801c01a01d017814419218b1781255030e001c0304888460910484243,
    0x1001801c01a01d01781881021d41789271030e001c03048a0448908484243,
    0x1001801c01a01d01781881021d41791259030e001c03048a0448908484243,
    0x1001801c01a01d01781881021d417a1259030e001c03048a0448908484243,
    0x1001801c01a01d01781881021d51781255030e001c03048a0448908484243,
    0x1001801c01a01d01781881021d61781255030e001c03048a0448908484243
  ],
  #[
    0x1001801c01a01d01781881321d41489255030e001c03108a0448908484243,
    0x1001801c01a01d01781881321d41489265030e001c03108a0448908484243,
    0x1001801c01a01d01781881321d4149124d030e001c03108a0448908484243,
    0x1001801c01a01d01781881321d414a124d030e001c03108a0448908484243,
    0x1001801c01a01d01781881461901789259030e001c03048a0450908484243,
    0x1001801c01a01d01781881461901789269030e001c03048a0450908484243,
    0x1001801c01a01d0178188146191178124d030e001c03048a0450908484243,
    0x1001801c01a01d0178188146192178124d030e001c03048a0450908484243,
    0x1001801c01a01d01781881921461789271030e001c03048a0448910484243,
    0x1001801c01a01d01781881921461791259030e001c03048a0448910484243,
    0x1001801c01a01d017818819214617a1259030e001c03048a0448910484243,
    0x1001801c01a01d01781881921471781255030e001c03048a0448910484243,
    0x1001801c01a01d01781881921781259471030e001c03088a0442910488245,
    0x1001801c01a01d01781881921781271469030e001c03088a0442910488245,
    0x1001801c01a01d01781881921781469271030e001c03088a0444910488243,
    0x1001801c01a01d01781881921781471259030e001c03088a0444910488243,
    0x1001801c01a01d01781881921791251465030e001c03088a0442910488245,
    0x1001801c01a01d01781881921791461255030e001c03088a0444910488243,
    0x1001801c01a01d017818819217a1251465030e001c03088a0442910488245,
    0x1001801c01a01d017818819217a1461255030e001c03088a0444910488243,
    0x1001801c01a01d01781881d61021789259030e001c03048a0450910484243,
    0x1001801c01a01d01781881d61021789269030e001c03048a0450910484243,
    0x1001801c01a01d01781881d6103178124d030e001c03048a0450910484243,
    0x1001801c01a01d01781881d61321489255030e001c03088a0450910484243,
    0x1001801c01a01d01781881d61321489265030e001c03088a0450910484243,
    0x1001801c01a01d01781881d6132149124d030e001c03088a0450910484243,
    0x1001801c01a01d01781881d613214a124d030e001c03088a0450910484243,
    0x1001801c01a01d01781881d61481259329030e001c03028a0450910488245,
    0x1001801c01a01d01781881d61481269329030e001c03028a0450910488245,
    0x1001801c01a01d01781881d61481329259030e001c03048a0450910488243,
    0x1001801c01a01d01781881d61481329269030e001c03048a0450910488243,
    0x1001801c01a01d01781881d61491249325030e001c03028a0450910488245
  ],
  #[
    0x1001801c01a01d01781881d6149132124d030e001c03048a0450910488243,
    0x1001801c01a01d01781881d614a1249325030e001c03028a0450910488245,
    0x1001801c01a01d01781881d614a132124d030e001c03048a0450910488243,
    0x1001801c01a01d01781881d61781029255030e001c03088a0450910488243,
    0x1001801c01a01d01781881d61781029265030e001c03088a0450910488243,
    0x1001801c01a01d01781881d6178103124d030e001c03088a0450910488243,
    0x1001801c01a01d01781881d61781249035030e001c03088a0450910488245,
    0x1001801c01a01d01781881d6178125102d030e001c03088a0450910488245,
    0x1001801c01a01d01781881d6178126102d030e001c03088a0450910488245,
    0x1001801c01a01d01781901021451789ad1030e001c0304882448920484243,
    0x1001801c01a01d01781901021451789ae1030e001c0304882448920484243,
    0x1001801c01a01d01781901021451791ac9030e001c0304882448920484243,
    0x1001801c01a01d017819010214517a1ac9030e001c0304882448920484243,
    0x1001801c01a01d01781901021471781ac5030e001c0304882448920484243,
    0x1001801c01a01d01781901021781459ad1030e001c0308882444920488243,
    0x1001801c01a01d01781901021781459ae1030e001c0308882444920488243,
    0x1001801c01a01d01781901021781471ac9030e001c0308882444920488243,
    0x1001801c01a01d01781901021781ac9471030e001c0308884442920488245,
    0x1001801c01a01d01781901021781ad1459030e001c0308884442920488245,
    0x1001801c01a01d01781901021781ae1459030e001c0308884442920488245,
    0x1001801c01a01d01781901021791451ac5030e001c0308882444920488243,
    0x1001801c01a01d01781901021791ac1455030e001c0308884442920488245,
    0x1001801c01a01d017819010217a1451ac5030e001c0308882444920488243,
    0x1001801c01a01d017819010217a1ac1455030e001c0308884442920488245,
    0x1001801c01a01d017819013214514a9ad1030e001c0310882448920484243,
    0x1001801c01a01d017819013214514a9ae1030e001c0310882448920484243,
    0x1001801c01a01d017819013214514b1ac9030e001c0310882448920484243,
    0x1001801c01a01d017819013214714a1ac5030e001c0310882448920484243,
    0x1001801c01a01d017819013214a1459ad1030e001c0310882444920488243,
    0x1001801c01a01d017819013214a1459ae1030e001c0310882444920488243,
    0x1001801c01a01d017819013214a1471ac9030e001c0310882444920488243,
    0x1001801c01a01d017819013214a1ac9471030e001c0310884442920488245
  ],
  #[
    0x1001801c01a01d017819013214a1ad1459030e001c0310884442920488245,
    0x1001801c01a01d017819013214a1ae1459030e001c0310884442920488245,
    0x1001801c01a01d017819013214b1451ac5030e001c0310882444920488243,
    0x1001801c01a01d017819013214b1ac1455030e001c0310884442920488245,
    0x1001801c01a01d01781901461031789ad1030e001c0304882450920484243,
    0x1001801c01a01d01781901461031789ae1030e001c0304882450920484243,
    0x1001801c01a01d01781901461031791ac9030e001c0304882450920484243,
    0x1001801c01a01d017819014610317a1ac9030e001c0304882450920484243,
    0x1001801c01a01d017819014613114a9ad1030e001c0308882450920484243,
    0x1001801c01a01d017819014613114a9ae1030e001c0308882450920484243,
    0x1001801c01a01d017819014613114b1ac9030e001c0308882450920484243,
    0x1001801c01a01d017819014613314a1ac5030e001c0308882450920484243,
    0x1001801c01a01d017819014614a1319ad1030e001c0304882450920488243,
    0x1001801c01a01d017819014614a1319ae1030e001c0304882450920488243,
    0x1001801c01a01d017819014614a1331ac9030e001c0304882450920488243,
    0x1001801c01a01d017819014614a1ac9331030e001c0302884450920488245,
    0x1001801c01a01d017819014614a1ad1319030e001c0302884450920488245,
    0x1001801c01a01d017819014614a1ae1319030e001c0302884450920488245,
    0x1001801c01a01d017819014614b1311ac5030e001c0304882450920488243,
    0x1001801c01a01d017819014614b1ac1315030e001c0302884450920488245,
    0x1001801c01a01d01781901461781039ad1030e001c0308882450920488243,
    0x1001801c01a01d01781901461781039ae1030e001c0308882450920488243,
    0x1001801c01a01d017819014617812698b1030e001c0308882450920488245,
    0x1001801c01a01d01781901461781271899030e001c0308882450920488245,
    0x1001801c01a01d01781901461781899271030e001c0308884450920488243,
    0x1001801c01a01d017819014617818b1269030e001c0308884450920488243,
    0x1001801c01a01d01781901461781ad1039030e001c0308884450920488245,
    0x1001801c01a01d01781901461781ae1039030e001c0308884450920488245,
    0x1001801c01a01d01781901461791031ac5030e001c0308882450920488243,
    0x1001801c01a01d01781901461791261895030e001c0308882450920488245,
    0x1001801c01a01d01781901461791891265030e001c0308884450920488243,
    0x1001801c01a01d01781901461791ac1035030e001c0308884450920488245
  ],
  #[
    0x1001801c01a01d017819014617a1031ac5030e001c0308882450920488243,
    0x1001801c01a01d017819014617a1261895030e001c0308882450920488245,
    0x1001801c01a01d017819014617a1891265030e001c0308884450920488243,
    0x1001801c01a01d017819014617a1ac1035030e001c0308884450920488245,
    0x1001801c01a01d01781901461891789271030e001c0304888450920484243,
    0x1001801c01a01d01781901461891791269030e001c0304888450920484243,
    0x1001801c01a01d017819014618917a1269030e001c0304888450920484243,
    0x1001801c01a01d017819014618b1781265030e001c0304888450920484243,
    0x1001801c01a01d017819014a1301459ac9030e001c0308882444920490243,
    0x1001801c01a01d017819014a1301469ac9030e001c0308882444920490243,
    0x1001801c01a01d017819014a1301ac9459030e001c0308884442920490245,
    0x1001801c01a01d017819014a1301ac9469030e001c0308884442920490245,
    0x1001801c01a01d017819014a1311449ac5030e001c0308882444920490243,
    0x1001801c01a01d017819014a1311ac144d030e001c0308884442920490245,
    0x1001801c01a01d017819014a1321449ac5030e001c0308882444920490243,
    0x1001801c01a01d017819014a1321ac144d030e001c0308884442920490245,
    0x1001801c01a01d017819014a1441319ac9030e001c0304882448920490243,
    0x1001801c01a01d017819014a1441329ac9030e001c0304882448920490243,
    0x1001801c01a01d017819014a1441ac9319030e001c0302884448920490245,
    0x1001801c01a01d017819014a1441ac9329030e001c0302884448920490245,
    0x1001801c01a01d017819014a1451309ac5030e001c0304882448920490243,
    0x1001801c01a01d017819014a1451ac130d030e001c0302884448920490245,
    0x1001801c01a01d017819014a1461309ac5030e001c0304882448920490243,
    0x1001801c01a01d017819014a1461ac130d030e001c0302884448920490245,
    0x1001801c01a01d017819014a1ac1309455030e001c0304888442920490249,
    0x1001801c01a01d017819014a1ac1309465030e001c0304888442920490249,
    0x1001801c01a01d017819014a1ac131144d030e001c0304888442920490249,
    0x1001801c01a01d017819014a1ac132144d030e001c0304888442920490249,
    0x1001801c01a01d017819014a1ac1449315030e001c0302888444920490249,
    0x1001801c01a01d017819014a1ac1449325030e001c0302888444920490249,
    0x1001801c01a01d017819014a1ac145130d030e001c0302888444920490249,
    0x1001801c01a01d017819014a1ac146130d030e001c0302888444920490249
  ],
  #[
    0x1001801c01a01d017819017a1021459ac9030e001c0310882444920490243,
    0x1001801c01a01d017819017a1021469ac9030e001c0310882444920490243,
    0x1001801c01a01d017819017a1021ac9459030e001c0310884442920490245,
    0x1001801c01a01d017819017a1021ac9469030e001c0310884442920490245,
    0x1001801c01a01d017819017a1031449ac5030e001c0310882444920490243,
    0x1001801c01a01d017819017a1031ac144d030e001c0310884442920490245,
    0x1001801c01a01d017819017a1261449895030e001c0310882444920490249,
    0x1001801c01a01d017819017a12614498a5030e001c0310882444920490249,
    0x1001801c01a01d017819017a126145188d030e001c0310882444920490249,
    0x1001801c01a01d017819017a126146188d030e001c0310882444920490249,
    0x1001801c01a01d017819017a1261889455030e001c0310884442920490249,
    0x1001801c01a01d017819017a1261889465030e001c0310884442920490249,
    0x1001801c01a01d017819017a126189144d030e001c0310884442920490249,
    0x1001801c01a01d017819017a12618a144d030e001c0310884442920490249,
    0x1001801c01a01d017819017a1441039ac9030e001c0310882448920490243,
    0x1001801c01a01d017819017a1441269899030e001c0310882448920490245,
    0x1001801c01a01d017819017a14412698a9030e001c0310882448920490245,
    0x1001801c01a01d017819017a1441899269030e001c0310884448920490243,
    0x1001801c01a01d017819017a14418a9269030e001c0310884448920490243,
    0x1001801c01a01d017819017a1441ac9039030e001c0310884448920490245,
    0x1001801c01a01d017819017a1451029ac5030e001c0310882448920490243,
    0x1001801c01a01d017819017a145126188d030e001c0310882448920490245,
    0x1001801c01a01d017819017a1451889265030e001c0310884448920490243,
    0x1001801c01a01d017819017a1451ac102d030e001c0310884448920490245,
    0x1001801c01a01d017819017a1461029ac5030e001c0310882448920490243,
    0x1001801c01a01d017819017a146126188d030e001c0310882448920490245,
    0x1001801c01a01d017819017a1461889265030e001c0310884448920490243,
    0x1001801c01a01d017819017a1461ac102d030e001c0310884448920490245,
    0x1001801c01a01d017819017a1881269459030e001c0310888442920490245,
    0x1001801c01a01d017819017a1881269469030e001c0310888442920490245,
    0x1001801c01a01d017819017a1881459269030e001c0310888444920490243,
    0x1001801c01a01d017819017a1881469269030e001c0310888444920490243
  ],
  #[
    0x1001801c01a01d017819017a189126144d030e001c0310888442920490245,
    0x1001801c01a01d017819017a1891449265030e001c0310888444920490243,
    0x1001801c01a01d017819017a18a126144d030e001c0310888442920490245,
    0x1001801c01a01d017819017a18a1449265030e001c0310888444920490243,
    0x1001801c01a01d017819017a1ac1029455030e001c0310888442920490249,
    0x1001801c01a01d017819017a1ac1029465030e001c0310888442920490249,
    0x1001801c01a01d017819017a1ac103144d030e001c0310888442920490249,
    0x1001801c01a01d017819017a1ac1449035030e001c0310888444920490249,
    0x1001801c01a01d017819017a1ac145102d030e001c0310888444920490249,
    0x1001801c01a01d017819017a1ac146102d030e001c0310888444920490249,
    0x1001801c01a01d017819018a1451789271030e001c0304890448920484243,
    0x1001801c01a01d017819018a1451791269030e001c0304890448920484243,
    0x1001801c01a01d017819018a14517a1269030e001c0304890448920484243,
    0x1001801c01a01d017819018a1471781265030e001c0304890448920484243,
    0x1001801c01a01d017819018a1781269471030e001c0308890442920488245,
    0x1001801c01a01d017819018a1781271459030e001c0308890442920488245,
    0x1001801c01a01d017819018a1781459271030e001c0308890444920488243,
    0x1001801c01a01d017819018a1781471269030e001c0308890444920488243,
    0x1001801c01a01d017819018a1791261455030e001c0308890442920488245,
    0x1001801c01a01d017819018a1791451265030e001c0308890444920488243,
    0x1001801c01a01d017819018a17a1261455030e001c0308890442920488245,
    0x1001801c01a01d017819018a17a1451265030e001c0308890444920488243,
    0x1001801c01a01d01781d41021311499ad1030e001c0308882460920484243,
    0x1001801c01a01d01781d41021311499ae1030e001c0308882460920484243,
    0x1001801c01a01d01781d410213114b1ac9030e001c0308882460920484243,
    0x1001801c01a01d01781d41021331491ac5030e001c0308882460920484243,
    0x1001801c01a01d01781d41021491319ad1030e001c0304882460920488243,
    0x1001801c01a01d01781d41021491319ae1030e001c0304882460920488243,
    0x1001801c01a01d01781d41021491331ac9030e001c0304882460920488243,
    0x1001801c01a01d01781d41021491ac9331030e001c0302884460920488245,
    0x1001801c01a01d01781d41021491ad1319030e001c0302884460920488245,
    0x1001801c01a01d01781d41021491ae1319030e001c0302884460920488245
  ],
  #[
    0x1001801c01a01d01781d410214b1311ac5030e001c0304882460920488243,
    0x1001801c01a01d01781d410214b1ac1315030e001c0302884460920488245,
    0x1001801c01a01d01781d410217812598b1030e001c0308882460920488245,
    0x1001801c01a01d01781d41021781271899030e001c0308882460920488245,
    0x1001801c01a01d01781d41021781899271030e001c0308884460920488243,
    0x1001801c01a01d01781d410217818b1259030e001c0308884460920488243,
    0x1001801c01a01d01781d41021791251895030e001c0308882460920488245,
    0x1001801c01a01d01781d41021791891255030e001c0308884460920488243,
    0x1001801c01a01d01781d410217a1251895030e001c0308882460920488245,
    0x1001801c01a01d01781d410217a1891255030e001c0308884460920488243,
    0x1001801c01a01d01781d41021891789271030e001c0304888460920484243,
    0x1001801c01a01d01781d41021891791259030e001c0304888460920484243,
    0x1001801c01a01d01781d410218917a1259030e001c0304888460920484243,
    0x1001801c01a01d01781d410218b1781255030e001c0304888460920484243,
    0x1001801c01a01d01781d41321011499ac9030e001c0310882460920484243,
    0x1001801c01a01d01781d413210114a9ac9030e001c0310882460920484243,
    0x1001801c01a01d01781d41321031489ac5030e001c0310882460920484243,
    0x1001801c01a01d01781d41321481039ac9030e001c0310882460920488243,
    0x1001801c01a01d01781d41321481259899030e001c0310882460920488245,
    0x1001801c01a01d01781d41321481269899030e001c0310882460920488245,
    0x1001801c01a01d01781d41321481899259030e001c0310884460920488243,
    0x1001801c01a01d01781d41321481899269030e001c0310884460920488243,
    0x1001801c01a01d01781d41321481ac9039030e001c0310884460920488245,
    0x1001801c01a01d01781d41321491019ac5030e001c0310882460920488243,
    0x1001801c01a01d01781d41321491249895030e001c0310882460920488245,
    0x1001801c01a01d01781d4132149189124d030e001c0310884460920488243,
    0x1001801c01a01d01781d41321491ac101d030e001c0310884460920488245,
    0x1001801c01a01d01781d413214a1019ac5030e001c0310882460920488243,
    0x1001801c01a01d01781d413214a1249895030e001c0310882460920488245,
    0x1001801c01a01d01781d413214a189124d030e001c0310884460920488243,
    0x1001801c01a01d01781d413214a1ac101d030e001c0310884460920488245,
    0x1001801c01a01d01781d41321891489255030e001c0310888460920484243
  ],
  #[
    0x1001801c01a01d01781d41321891489265030e001c0310888460920484243,
    0x1001801c01a01d01781d4132189149124d030e001c0310888460920484243,
    0x1001801c01a01d01781d413218914a124d030e001c0310888460920484243,
    0x1001801c01a01d01781d414a1011319ac9030e001c0304882460920490243,
    0x1001801c01a01d01781d414a1011329ac9030e001c0304882460920490243,
    0x1001801c01a01d01781d414a1011ac9319030e001c0302884460920490245,
    0x1001801c01a01d01781d414a1011ac9329030e001c0302884460920490245,
    0x1001801c01a01d01781d414a1031309ac5030e001c0304882460920490243,
    0x1001801c01a01d01781d414a1031ac130d030e001c0302884460920490245,
    0x1001801c01a01d01781d414a1251309895030e001c0304882460920490249,
    0x1001801c01a01d01781d414a12513098a5030e001c0304882460920490249,
    0x1001801c01a01d01781d414a125131188d030e001c0304882460920490249,
    0x1001801c01a01d01781d414a125132188d030e001c0304882460920490249,
    0x1001801c01a01d01781d414a1251889315030e001c0302884460920490249,
    0x1001801c01a01d01781d414a1251889325030e001c0302884460920490249,
    0x1001801c01a01d01781d414a125189130d030e001c0302884460920490249,
    0x1001801c01a01d01781d414a12518a130d030e001c0302884460920490249,
    0x1001801c01a01d01781d414a1301039ac9030e001c0308882460920490243,
    0x1001801c01a01d01781d414a1301259899030e001c0308882460920490245,
    0x1001801c01a01d01781d414a13012598a9030e001c0308882460920490245,
    0x1001801c01a01d01781d414a1301899259030e001c0308884460920490243,
    0x1001801c01a01d01781d414a13018a9259030e001c0308884460920490243,
    0x1001801c01a01d01781d414a1301ac9039030e001c0308884460920490245,
    0x1001801c01a01d01781d414a1311019ac5030e001c0308882460920490243,
    0x1001801c01a01d01781d414a131125188d030e001c0308882460920490245,
    0x1001801c01a01d01781d414a1311889255030e001c0308884460920490243,
    0x1001801c01a01d01781d414a1311ac101d030e001c0308884460920490245,
    0x1001801c01a01d01781d414a1321019ac5030e001c0308882460920490243,
    0x1001801c01a01d01781d414a132125188d030e001c0308882460920490245,
    0x1001801c01a01d01781d414a1321889255030e001c0308884460920490243,
    0x1001801c01a01d01781d414a1321ac101d030e001c0308884460920490245,
    0x1001801c01a01d01781d414a1881259319030e001c0302888460920490245
  ],
  #[
    0x1001801c01a01d01781d414a1881259329030e001c0302888460920490245,
    0x1001801c01a01d01781d414a1881319259030e001c0304888460920490243,
    0x1001801c01a01d01781d414a1881329259030e001c0304888460920490243,
    0x1001801c01a01d01781d414a189125130d030e001c0302888460920490245,
    0x1001801c01a01d01781d414a1891309255030e001c0304888460920490243,
    0x1001801c01a01d01781d414a18a125130d030e001c0302888460920490245,
    0x1001801c01a01d01781d414a18a1309255030e001c0304888460920490243,
    0x1001801c01a01d01781d414a1ac1019315030e001c0302888460920490249,
    0x1001801c01a01d01781d414a1ac1019325030e001c0302888460920490249,
    0x1001801c01a01d01781d414a1ac103130d030e001c0302888460920490249,
    0x1001801c01a01d01781d414a1ac1309035030e001c0304888460920490249,
    0x1001801c01a01d01781d414a1ac131101d030e001c0304888460920490249,
    0x1001801c01a01d01781d414a1ac132101d030e001c0304888460920490249,
    0x1001801c01a01d01781d417a101124988d030e001c0310882460920490245,
    0x1001801c01a01d01781d417a101188924d030e001c0310884460920490243,
    0x1001801c01a01d01781d417a102124988d030e001c0310882460920490245,
    0x1001801c01a01d01781d417a102188924d030e001c0310884460920490243,
    0x1001801c01a01d01781d417a124101988d030e001c0310882460920490249,
    0x1001801c01a01d01781d417a124102988d030e001c0310882460920490249,
    0x1001801c01a01d01781d417a124188901d030e001c0310884460920490249,
    0x1001801c01a01d01781d417a124188902d030e001c0310884460920490249,
    0x1001801c01a01d01781d417a188101924d030e001c0310888460920490243,
    0x1001801c01a01d01781d417a188102924d030e001c0310888460920490243,
    0x1001801c01a01d01781d417a188124901d030e001c0310888460920490245,
    0x1001801c01a01d01781d417a188124902d030e001c0310888460920490245,
    0x1001801c01a01d01781d418a1011789259030e001c0304890460920484243,
    0x1001801c01a01d01781d418a1011789269030e001c0304890460920484243,
    0x1001801c01a01d01781d418a103178124d030e001c0304890460920484243,
    0x1001801c01a01d01781d418a1311489255030e001c0308890460920484243,
    0x1001801c01a01d01781d418a1311489265030e001c0308890460920484243,
    0x1001801c01a01d01781d418a131149124d030e001c0308890460920484243,
    0x1001801c01a01d01781d418a13114a124d030e001c0308890460920484243
  ],
  #[
    0x1001801c01a01d01781d418a1481259319030e001c0302890460920488245,
    0x1001801c01a01d01781d418a1481269319030e001c0302890460920488245,
    0x1001801c01a01d01781d418a1481319259030e001c0304890460920488243,
    0x1001801c01a01d01781d418a1481319269030e001c0304890460920488243,
    0x1001801c01a01d01781d418a1491249315030e001c0302890460920488245,
    0x1001801c01a01d01781d418a149131124d030e001c0304890460920488243,
    0x1001801c01a01d01781d418a14a1249315030e001c0302890460920488245,
    0x1001801c01a01d01781d418a14a131124d030e001c0304890460920488243,
    0x1001801c01a01d01781d418a1781019255030e001c0308890460920488243,
    0x1001801c01a01d01781d418a1781019265030e001c0308890460920488243,
    0x1001801c01a01d01781d418a178103124d030e001c0308890460920488243,
    0x1001801c01a01d01781d418a1781249035030e001c0308890460920488245,
    0x1001801c01a01d01781d418a178125101d030e001c0308890460920488245,
    0x1001801c01a01d01781d418a178126101d030e001c0308890460920488245,
    0x1001801c01c01701b81001021b81cc9751030e001c0502288844908484243,
    0x1001801c01c01701b81001021b81cc9761030e001c0502288844908484243,
    0x1001801c01c01701b81001021b81cd1749030e001c0502288844908484243,
    0x1001801c01c01701b81001021b81ce1749030e001c0502288844908484243,
    0x1001801c01c01701b81001021b91cc1745030e001c0502288844908484243,
    0x1001801c01c01701b81001021ba1cc1745030e001c0502288844908484243,
    0x1001801c01c01701b810012a1921cc9751030e001c0502290844908484243,
    0x1001801c01c01701b810012a1921cc9761030e001c0502290844908484243,
    0x1001801c01c01701b810012a1921cd1749030e001c0502290844908484243,
    0x1001801c01c01701b810012a1921ce1749030e001c0502290844908484243,
    0x1001801c01c01701b810012a1931cc1745030e001c0502290844908484243,
    0x1001801c01c01701b81001521b81cc9271030e001c0510288844908484243,
    0x1001801c01c01701b81001521b81cd1269030e001c0510288844908484243,
    0x1001801c01c01701b81001521b81ce1269030e001c0510288844908484243,
    0x1001801c01c01701b81001521b91cc1265030e001c0510288844908484243,
    0x1001801c01c01701b81001521ba1cc1265030e001c0510288844908484243,
    0x1001801c01c01701b81001861b814a9751030e001c0502288850908484243,
    0x1001801c01c01701b81001861b814a9761030e001c0502288850908484243
  ],
  #[
    0x1001801c01c01701b81001861b814b1749030e001c0502288850908484243,
    0x1001801c01c01701b81001861b914a1745030e001c0502288850908484243,
    0x1001801c01c01701b81001861ba14a1745030e001c0502288850908484243,
    0x1001801c01c01701b810019212a1cc9751030e001c0502288844910484243,
    0x1001801c01c01701b810019212a1cc9761030e001c0502288844910484243,
    0x1001801c01c01701b810019212a1cd1749030e001c0502288844910484243,
    0x1001801c01c01701b810019212a1ce1749030e001c0502288844910484243,
    0x1001801c01c01701b810019212b1cc1745030e001c0502288844910484243,
    0x1001801c01c01701b81001921cc12a9751030e001c0502284848910488243,
    0x1001801c01c01701b81001921cc12a9761030e001c0502284848910488243,
    0x1001801c01c01701b81001921cc12b1749030e001c0502284848910488243,
    0x1001801c01c01701b81001921cc17492b1030e001c0504282848910488245,
    0x1001801c01c01701b81001921cc17512a9030e001c0504282848910488245,
    0x1001801c01c01701b81001921cc17612a9030e001c0504282848910488245,
    0x1001801c01c01701b81001921cd12a1745030e001c0502284848910488243,
    0x1001801c01c01701b81001921cd17412a5030e001c0504282848910488245,
    0x1001801c01c01701b81001921ce12a1745030e001c0502284848910488243,
    0x1001801c01c01701b81001921ce17412a5030e001c0504282848910488245,
    0x1001801c01c01701b81001ba14a1749871030e001c0504290842910488245,
    0x1001801c01c01701b81001ba14a1751869030e001c0504290842910488245,
    0x1001801c01c01701b81001ba14a1761869030e001c0504290842910488245,
    0x1001801c01c01701b81001ba14a1869751030e001c0502290844910488243,
    0x1001801c01c01701b81001ba14a1869761030e001c0502290844910488243,
    0x1001801c01c01701b81001ba14a1871749030e001c0502290844910488243,
    0x1001801c01c01701b81001ba14b1741865030e001c0504290842910488245,
    0x1001801c01c01701b81001ba14b1861745030e001c0502290844910488243,
    0x1001801c01c01701b81001ba1521cc9271030e001c0508290844910484243,
    0x1001801c01c01701b81001ba1521cd1269030e001c0508290844910484243,
    0x1001801c01c01701b81001ba1521ce1269030e001c0508290844910484243,
    0x1001801c01c01701b81001ba1531cc1265030e001c0508290844910484243,
    0x1001801c01c01701b81001ba18614a9751030e001c0502290848910484243,
    0x1001801c01c01701b81001ba18614a9761030e001c0502290848910484243
  ],
  #[
    0x1001801c01c01701b81001ba18614b1749030e001c0502290848910484243,
    0x1001801c01c01701b81001ba18714a1745030e001c0502290848910484243,
    0x1001801c01c01701b81001ba1cc1269531030e001c0502290848910488245,
    0x1001801c01c01701b81001ba1cc1271529030e001c0502290848910488245,
    0x1001801c01c01701b81001ba1cc1529271030e001c0504290848910488243,
    0x1001801c01c01701b81001ba1cc1531269030e001c0504290848910488243,
    0x1001801c01c01701b81001ba1cd1261525030e001c0502290848910488245,
    0x1001801c01c01701b81001ba1cd1521265030e001c0504290848910488243,
    0x1001801c01c01701b81001ba1ce1261525030e001c0502290848910488245,
    0x1001801c01c01701b81001ba1ce1521265030e001c0504290848910488243,
    0x1001801c01c01701b81281021911cc9751030e001c05022a0844908484243,
    0x1001801c01c01701b81281021911cc9761030e001c05022a0844908484243,
    0x1001801c01c01701b81281021911cd1749030e001c05022a0844908484243,
    0x1001801c01c01701b81281021911ce1749030e001c05022a0844908484243,
    0x1001801c01c01701b81281021931cc1745030e001c05022a0844908484243,
    0x1001801c01c01701b81281521901cc9259030e001c05102a0844908484243,
    0x1001801c01c01701b81281521901cc9269030e001c05102a0844908484243,
    0x1001801c01c01701b81281521911cc124d030e001c05102a0844908484243,
    0x1001801c01c01701b81281521921cc124d030e001c05102a0844908484243,
    0x1001801c01c01701b81281861901499749030e001c05022a0850908484243,
    0x1001801c01c01701b812818619014a9749030e001c05022a0850908484243,
    0x1001801c01c01701b81281861911489745030e001c05022a0850908484243,
    0x1001801c01c01701b81281861921489745030e001c05022a0850908484243,
    0x1001801c01c01701b81281921031cc9751030e001c05022a0844910484243,
    0x1001801c01c01701b81281921031cc9761030e001c05022a0844910484243,
    0x1001801c01c01701b81281921031cd1749030e001c05022a0844910484243,
    0x1001801c01c01701b81281921031ce1749030e001c05022a0844910484243,
    0x1001801c01c01701b81281921491749871030e001c05042a0842910488245,
    0x1001801c01c01701b81281921491751869030e001c05042a0842910488245,
    0x1001801c01c01701b81281921491761869030e001c05042a0842910488245,
    0x1001801c01c01701b81281921491869751030e001c05022a0844910488243,
    0x1001801c01c01701b81281921491869761030e001c05022a0844910488243
  ],
  #[
    0x1001801c01c01701b81281921491871749030e001c05022a0844910488243,
    0x1001801c01c01701b812819214b1741865030e001c05042a0842910488245,
    0x1001801c01c01701b812819214b1861745030e001c05022a0844910488243,
    0x1001801c01c01701b81281921521cc9271030e001c05082a0844910484243,
    0x1001801c01c01701b81281921521cd1259030e001c05082a0844910484243,
    0x1001801c01c01701b81281921521ce1259030e001c05082a0844910484243,
    0x1001801c01c01701b81281921531cc1255030e001c05082a0844910484243,
    0x1001801c01c01701b81281921861499751030e001c05022a0848910484243,
    0x1001801c01c01701b81281921861499761030e001c05022a0848910484243,
    0x1001801c01c01701b812819218614b1749030e001c05022a0848910484243,
    0x1001801c01c01701b81281921871491745030e001c05022a0848910484243,
    0x1001801c01c01701b81281921cc1039751030e001c05022a0848910488243,
    0x1001801c01c01701b81281921cc1039761030e001c05022a0848910488243,
    0x1001801c01c01701b81281921cc1259531030e001c05022a0848910488245,
    0x1001801c01c01701b81281921cc1271529030e001c05022a0848910488245,
    0x1001801c01c01701b81281921cc1529271030e001c05042a0848910488243,
    0x1001801c01c01701b81281921cc1531259030e001c05042a0848910488243,
    0x1001801c01c01701b81281921cc1751039030e001c05042a0848910488245,
    0x1001801c01c01701b81281921cc1761039030e001c05042a0848910488245,
    0x1001801c01c01701b81281921cd1031745030e001c05022a0848910488243,
    0x1001801c01c01701b81281921cd1251525030e001c05022a0848910488245,
    0x1001801c01c01701b81281921cd1521255030e001c05042a0848910488243,
    0x1001801c01c01701b81281921cd1741035030e001c05042a0848910488245,
    0x1001801c01c01701b81281921ce1031745030e001c05022a0848910488243,
    0x1001801c01c01701b81281921ce1251525030e001c05022a0848910488245,
    0x1001801c01c01701b81281921ce1521255030e001c05042a0848910488243,
    0x1001801c01c01701b81281921ce1741035030e001c05042a0848910488245,
    0x1001801c01c01701b81501021b81cc9271030e001c0520288844908484243,
    0x1001801c01c01701b81501021b81cd1259030e001c0520288844908484243,
    0x1001801c01c01701b81501021b81ce1259030e001c0520288844908484243,
    0x1001801c01c01701b81501021b91cc1255030e001c0520288844908484243,
    0x1001801c01c01701b81501021ba1cc1255030e001c0520288844908484243
  ],
  #[
    0x1001801c01c01701b815012a1901cc9259030e001c0520290844908484243,
    0x1001801c01c01701b815012a1901cc9269030e001c0520290844908484243,
    0x1001801c01c01701b815012a1911cc124d030e001c0520290844908484243,
    0x1001801c01c01701b815012a1921cc124d030e001c0520290844908484243,
    0x1001801c01c01701b81501861b81489255030e001c0520288850908484243,
    0x1001801c01c01701b81501861b81489265030e001c0520288850908484243,
    0x1001801c01c01701b81501861b8149124d030e001c0520288850908484243,
    0x1001801c01c01701b81501861b814a124d030e001c0520288850908484243,
    0x1001801c01c01701b815019212a1cc9271030e001c0520288844910484243,
    0x1001801c01c01701b815019212a1cd1259030e001c0520288844910484243,
    0x1001801c01c01701b815019212a1ce1259030e001c0520288844910484243,
    0x1001801c01c01701b815019212b1cc1255030e001c0520288844910484243,
    0x1001801c01c01701b81501921cc12592b1030e001c0520282848910488245,
    0x1001801c01c01701b81501921cc12712a9030e001c0520282848910488245,
    0x1001801c01c01701b81501921cc12a9271030e001c0520284848910488243,
    0x1001801c01c01701b81501921cc12b1259030e001c0520284848910488243,
    0x1001801c01c01701b81501921cd12512a5030e001c0520282848910488245,
    0x1001801c01c01701b81501921cd12a1255030e001c0520284848910488243,
    0x1001801c01c01701b81501921ce12512a5030e001c0520282848910488245,
    0x1001801c01c01701b81501921ce12a1255030e001c0520284848910488243,
    0x1001801c01c01701b81501ba1021cc9259030e001c0520290844910484243,
    0x1001801c01c01701b81501ba1021cc9269030e001c0520290844910484243,
    0x1001801c01c01701b81501ba1031cc124d030e001c0520290844910484243,
    0x1001801c01c01701b81501ba1481259869030e001c0520290842910488245,
    0x1001801c01c01701b81501ba1481269869030e001c0520290842910488245,
    0x1001801c01c01701b81501ba1481869259030e001c0520290844910488243,
    0x1001801c01c01701b81501ba1481869269030e001c0520290844910488243,
    0x1001801c01c01701b81501ba1491249865030e001c0520290842910488245,
    0x1001801c01c01701b81501ba149186124d030e001c0520290844910488243,
    0x1001801c01c01701b81501ba14a1249865030e001c0520290842910488245,
    0x1001801c01c01701b81501ba14a186124d030e001c0520290844910488243,
    0x1001801c01c01701b81501ba1861489255030e001c0520290848910484243
  ],
  #[
    0x1001801c01c01701b81501ba1861489265030e001c0520290848910484243,
    0x1001801c01c01701b81501ba186149124d030e001c0520290848910484243,
    0x1001801c01c01701b81501ba18614a124d030e001c0520290848910484243,
    0x1001801c01c01701b81501ba1cc1029255030e001c0520290848910488243,
    0x1001801c01c01701b81501ba1cc1029265030e001c0520290848910488243,
    0x1001801c01c01701b81501ba1cc103124d030e001c0520290848910488243,
    0x1001801c01c01701b81501ba1cc1249035030e001c0520290848910488245,
    0x1001801c01c01701b81501ba1cc125102d030e001c0520290848910488245,
    0x1001801c01c01701b81501ba1cc126102d030e001c0520290848910488245,
    0x1001801c01c01701b81841021b81499751030e001c0502288860908484243,
    0x1001801c01c01701b81841021b81499761030e001c0502288860908484243,
    0x1001801c01c01701b81841021b814b1749030e001c0502288860908484243,
    0x1001801c01c01701b81841021b91491745030e001c0502288860908484243,
    0x1001801c01c01701b81841021ba1491745030e001c0502288860908484243,
    0x1001801c01c01701b818412a1901499749030e001c0502290860908484243,
    0x1001801c01c01701b818412a19014a9749030e001c0502290860908484243,
    0x1001801c01c01701b818412a1911489745030e001c0502290860908484243,
    0x1001801c01c01701b818412a1921489745030e001c0502290860908484243,
    0x1001801c01c01701b81841521b81489255030e001c0510288860908484243,
    0x1001801c01c01701b81841521b81489265030e001c0510288860908484243,
    0x1001801c01c01701b81841521b8149124d030e001c0510288860908484243,
    0x1001801c01c01701b81841521b814a124d030e001c0510288860908484243,
    0x1001801c01c01701b818419212a1499751030e001c0502288860910484243,
    0x1001801c01c01701b818419212a1499761030e001c0502288860910484243,
    0x1001801c01c01701b818419212a14b1749030e001c0502288860910484243,
    0x1001801c01c01701b818419212b1491745030e001c0502288860910484243,
    0x1001801c01c01701b818419214912a9751030e001c0502284860910488243,
    0x1001801c01c01701b818419214912a9761030e001c0502284860910488243,
    0x1001801c01c01701b818419214912b1749030e001c0502284860910488243,
    0x1001801c01c01701b818419214917492b1030e001c0504282860910488245,
    0x1001801c01c01701b818419214917512a9030e001c0504282860910488245,
    0x1001801c01c01701b818419214917612a9030e001c0504282860910488245
  ],
  #[
    0x1001801c01c01701b818419214b12a1745030e001c0502284860910488243,
    0x1001801c01c01701b818419214b17412a5030e001c0504282860910488245,
    0x1001801c01c01701b81841ba1021499749030e001c0502290860910484243,
    0x1001801c01c01701b81841ba10214a9749030e001c0502290860910484243,
    0x1001801c01c01701b81841ba1031489745030e001c0502290860910484243,
    0x1001801c01c01701b81841ba1481039749030e001c0502290860910488243,
    0x1001801c01c01701b81841ba1481259529030e001c0502290860910488245,
    0x1001801c01c01701b81841ba1481269529030e001c0502290860910488245,
    0x1001801c01c01701b81841ba1481529259030e001c0504290860910488243,
    0x1001801c01c01701b81841ba1481529269030e001c0504290860910488243,
    0x1001801c01c01701b81841ba1481749039030e001c0504290860910488245,
    0x1001801c01c01701b81841ba1491029745030e001c0502290860910488243,
    0x1001801c01c01701b81841ba1491249525030e001c0502290860910488245,
    0x1001801c01c01701b81841ba149152124d030e001c0504290860910488243,
    0x1001801c01c01701b81841ba149174102d030e001c0504290860910488245,
    0x1001801c01c01701b81841ba14a1029745030e001c0502290860910488243,
    0x1001801c01c01701b81841ba14a1249525030e001c0502290860910488245,
    0x1001801c01c01701b81841ba14a152124d030e001c0504290860910488243,
    0x1001801c01c01701b81841ba14a174102d030e001c0504290860910488245,
    0x1001801c01c01701b81841ba1521489255030e001c0508290860910484243,
    0x1001801c01c01701b81841ba1521489265030e001c0508290860910484243,
    0x1001801c01c01701b81841ba152149124d030e001c0508290860910484243,
    0x1001801c01c01701b81841ba15214a124d030e001c0508290860910484243,
    0x1001801c01c01701b81901021291cc9751030e001c0502288844920484243,
    0x1001801c01c01701b81901021291cc9761030e001c0502288844920484243,
    0x1001801c01c01701b81901021291cd1749030e001c0502288844920484243,
    0x1001801c01c01701b81901021291ce1749030e001c0502288844920484243,
    0x1001801c01c01701b819010212b1cc1745030e001c0502288844920484243,
    0x1001801c01c01701b81901021cc1299751030e001c0502284848920488243,
    0x1001801c01c01701b81901021cc1299761030e001c0502284848920488243,
    0x1001801c01c01701b81901021cc12b1749030e001c0502284848920488243,
    0x1001801c01c01701b81901021cc17492b1030e001c0504282848920488245
  ],
  #[
    0x1001801c01c01701b81901021cc1751299030e001c0504282848920488245,
    0x1001801c01c01701b81901021cc1761299030e001c0504282848920488245,
    0x1001801c01c01701b81901021cd1291745030e001c0502284848920488243,
    0x1001801c01c01701b81901021cd1741295030e001c0504282848920488245,
    0x1001801c01c01701b81901021ce1291745030e001c0502284848920488243,
    0x1001801c01c01701b81901021ce1741295030e001c0504282848920488245,
    0x1001801c01c01701b819012a1031cc9751030e001c0502290844920484243,
    0x1001801c01c01701b819012a1031cc9761030e001c0502290844920484243,
    0x1001801c01c01701b819012a1031cd1749030e001c0502290844920484243,
    0x1001801c01c01701b819012a1031ce1749030e001c0502290844920484243,
    0x1001801c01c01701b819012a14a1749871030e001c0504290842920488245,
    0x1001801c01c01701b819012a14a1751859030e001c0504290842920488245,
    0x1001801c01c01701b819012a14a1761859030e001c0504290842920488245,
    0x1001801c01c01701b819012a14a1859751030e001c0502290844920488243,
    0x1001801c01c01701b819012a14a1859761030e001c0502290844920488243,
    0x1001801c01c01701b819012a14a1871749030e001c0502290844920488243,
    0x1001801c01c01701b819012a14b1741855030e001c0504290842920488245,
    0x1001801c01c01701b819012a14b1851745030e001c0502290844920488243,
    0x1001801c01c01701b819012a1511cc9271030e001c0508290844920484243,
    0x1001801c01c01701b819012a1511cd1269030e001c0508290844920484243,
    0x1001801c01c01701b819012a1511ce1269030e001c0508290844920484243,
    0x1001801c01c01701b819012a1531cc1265030e001c0508290844920484243,
    0x1001801c01c01701b819012a18514a9751030e001c0502290848920484243,
    0x1001801c01c01701b819012a18514a9761030e001c0502290848920484243,
    0x1001801c01c01701b819012a18514b1749030e001c0502290848920484243,
    0x1001801c01c01701b819012a18714a1745030e001c0502290848920484243,
    0x1001801c01c01701b819012a1cc1039751030e001c0502290848920488243,
    0x1001801c01c01701b819012a1cc1039761030e001c0502290848920488243,
    0x1001801c01c01701b819012a1cc1269531030e001c0502290848920488245,
    0x1001801c01c01701b819012a1cc1271519030e001c0502290848920488245,
    0x1001801c01c01701b819012a1cc1519271030e001c0504290848920488243,
    0x1001801c01c01701b819012a1cc1531269030e001c0504290848920488243
  ],
  #[
    0x1001801c01c01701b819012a1cc1751039030e001c0504290848920488245,
    0x1001801c01c01701b819012a1cc1761039030e001c0504290848920488245,
    0x1001801c01c01701b819012a1cd1031745030e001c0502290848920488243,
    0x1001801c01c01701b819012a1cd1261515030e001c0502290848920488245,
    0x1001801c01c01701b819012a1cd1511265030e001c0504290848920488243,
    0x1001801c01c01701b819012a1cd1741035030e001c0504290848920488245,
    0x1001801c01c01701b819012a1ce1031745030e001c0502290848920488243,
    0x1001801c01c01701b819012a1ce1261515030e001c0502290848920488245,
    0x1001801c01c01701b819012a1ce1511265030e001c0504290848920488243,
    0x1001801c01c01701b819012a1ce1741035030e001c0504290848920488245,
    0x1001801c01c01701b819014a1281749859030e001c0504288842920490245,
    0x1001801c01c01701b819014a1281749869030e001c0504288842920490245,
    0x1001801c01c01701b819014a1281859749030e001c0502288844920490243,
    0x1001801c01c01701b819014a1281869749030e001c0502288844920490243,
    0x1001801c01c01701b819014a129174184d030e001c0504288842920490245,
    0x1001801c01c01701b819014a1291849745030e001c0502288844920490243,
    0x1001801c01c01701b819014a12a174184d030e001c0504288842920490245,
    0x1001801c01c01701b819014a12a1849745030e001c0502288844920490243,
    0x1001801c01c01701b819014a1741289855030e001c0508284842920490249,
    0x1001801c01c01701b819014a1741289865030e001c0508284842920490249,
    0x1001801c01c01701b819014a174129184d030e001c0508284842920490249,
    0x1001801c01c01701b819014a17412a184d030e001c0508284842920490249,
    0x1001801c01c01701b819014a1741849295030e001c0508282844920490249,
    0x1001801c01c01701b819014a17418492a5030e001c0508282844920490249,
    0x1001801c01c01701b819014a174185128d030e001c0508282844920490249,
    0x1001801c01c01701b819014a174186128d030e001c0508282844920490249,
    0x1001801c01c01701b819014a1841299749030e001c0502284848920490243,
    0x1001801c01c01701b819014a18412a9749030e001c0502284848920490243,
    0x1001801c01c01701b819014a1841749299030e001c0504282848920490245,
    0x1001801c01c01701b819014a18417492a9030e001c0504282848920490245,
    0x1001801c01c01701b819014a1851289745030e001c0502284848920490243,
    0x1001801c01c01701b819014a185174128d030e001c0504282848920490245
  ],
  #[
    0x1001801c01c01701b819014a1861289745030e001c0502284848920490243,
    0x1001801c01c01701b819014a186174128d030e001c0504282848920490245,
    0x1001801c01c01701b81901521291cc9271030e001c0510288844920484243,
    0x1001801c01c01701b81901521291cd1269030e001c0510288844920484243,
    0x1001801c01c01701b81901521291ce1269030e001c0510288844920484243,
    0x1001801c01c01701b819015212b1cc1265030e001c0510288844920484243,
    0x1001801c01c01701b81901521cc12692b1030e001c0510282848920488245,
    0x1001801c01c01701b81901521cc1271299030e001c0510282848920488245,
    0x1001801c01c01701b81901521cc1299271030e001c0510284848920488243,
    0x1001801c01c01701b81901521cc12b1269030e001c0510284848920488243,
    0x1001801c01c01701b81901521cd1261295030e001c0510282848920488245,
    0x1001801c01c01701b81901521cd1291265030e001c0510284848920488243,
    0x1001801c01c01701b81901521ce1261295030e001c0510282848920488245,
    0x1001801c01c01701b81901521ce1291265030e001c0510284848920488243,
    0x1001801c01c01701b819018612914a9751030e001c0502288850920484243,
    0x1001801c01c01701b819018612914a9761030e001c0502288850920484243,
    0x1001801c01c01701b819018612914b1749030e001c0502288850920484243,
    0x1001801c01c01701b819018612b14a1745030e001c0502288850920484243,
    0x1001801c01c01701b819018614a1299751030e001c0502284850920488243,
    0x1001801c01c01701b819018614a1299761030e001c0502284850920488243,
    0x1001801c01c01701b819018614a12b1749030e001c0502284850920488243,
    0x1001801c01c01701b819018614a17492b1030e001c0504282850920488245,
    0x1001801c01c01701b819018614a1751299030e001c0504282850920488245,
    0x1001801c01c01701b819018614a1761299030e001c0504282850920488245,
    0x1001801c01c01701b819018614b1291745030e001c0502284850920488243,
    0x1001801c01c01701b819018614b1741295030e001c0504282850920488245,
    0x1001801c01c01701b81901ce1021299749030e001c0502284850920490243,
    0x1001801c01c01701b81901ce10212a9749030e001c0502284850920490243,
    0x1001801c01c01701b81901ce1021749299030e001c0504282850920490245,
    0x1001801c01c01701b81901ce10217492a9030e001c0504282850920490245,
    0x1001801c01c01701b81901ce1031289745030e001c0502284850920490243,
    0x1001801c01c01701b81901ce103174128d030e001c0504282850920490245
  ],
  #[
    0x1001801c01c01701b81901ce1261289515030e001c0502284850920490249,
    0x1001801c01c01701b81901ce1261289525030e001c0502284850920490249,
    0x1001801c01c01701b81901ce126129150d030e001c0502284850920490249,
    0x1001801c01c01701b81901ce12612a150d030e001c0502284850920490249,
    0x1001801c01c01701b81901ce1261509295030e001c0504282850920490249,
    0x1001801c01c01701b81901ce12615092a5030e001c0504282850920490249,
    0x1001801c01c01701b81901ce126151128d030e001c0504282850920490249,
    0x1001801c01c01701b81901ce126152128d030e001c0504282850920490249,
    0x1001801c01c01701b81901ce1281039749030e001c0502288850920490243,
    0x1001801c01c01701b81901ce1281269519030e001c0502288850920490245,
    0x1001801c01c01701b81901ce1281269529030e001c0502288850920490245,
    0x1001801c01c01701b81901ce1281519269030e001c0504288850920490243,
    0x1001801c01c01701b81901ce1281529269030e001c0504288850920490243,
    0x1001801c01c01701b81901ce1281749039030e001c0504288850920490245,
    0x1001801c01c01701b81901ce1291029745030e001c0502288850920490243,
    0x1001801c01c01701b81901ce129126150d030e001c0502288850920490245,
    0x1001801c01c01701b81901ce1291509265030e001c0504288850920490243,
    0x1001801c01c01701b81901ce129174102d030e001c0504288850920490245,
    0x1001801c01c01701b81901ce12a1029745030e001c0502288850920490243,
    0x1001801c01c01701b81901ce12a126150d030e001c0502288850920490245,
    0x1001801c01c01701b81901ce12a1509265030e001c0504288850920490243,
    0x1001801c01c01701b81901ce12a174102d030e001c0504288850920490245,
    0x1001801c01c01701b81901ce1501269299030e001c0508282850920490245,
    0x1001801c01c01701b81901ce15012692a9030e001c0508282850920490245,
    0x1001801c01c01701b81901ce1501299269030e001c0508284850920490243,
    0x1001801c01c01701b81901ce15012a9269030e001c0508284850920490243,
    0x1001801c01c01701b81901ce151126128d030e001c0508282850920490245,
    0x1001801c01c01701b81901ce1511289265030e001c0508284850920490243,
    0x1001801c01c01701b81901ce152126128d030e001c0508282850920490245,
    0x1001801c01c01701b81901ce1521289265030e001c0508284850920490243,
    0x1001801c01c01701b81901ce1741029295030e001c0508282850920490249,
    0x1001801c01c01701b81901ce17410292a5030e001c0508282850920490249
  ],
  #[
    0x1001801c01c01701b81901ce174103128d030e001c0508282850920490249,
    0x1001801c01c01701b81901ce1741289035030e001c0508284850920490249,
    0x1001801c01c01701b81901ce174129102d030e001c0508284850920490249,
    0x1001801c01c01701b81901ce17412a102d030e001c0508284850920490249,
    0x1001801c01c01701b81b81021491749871030e001c05042a0842920488245,
    0x1001801c01c01701b81b81021491751859030e001c05042a0842920488245,
    0x1001801c01c01701b81b81021491761859030e001c05042a0842920488245,
    0x1001801c01c01701b81b81021491859751030e001c05022a0844920488243,
    0x1001801c01c01701b81b81021491859761030e001c05022a0844920488243,
    0x1001801c01c01701b81b81021491871749030e001c05022a0844920488243,
    0x1001801c01c01701b81b810214b1741855030e001c05042a0842920488245,
    0x1001801c01c01701b81b810214b1851745030e001c05022a0844920488243,
    0x1001801c01c01701b81b81021511cc9271030e001c05082a0844920484243,
    0x1001801c01c01701b81b81021511cd1259030e001c05082a0844920484243,
    0x1001801c01c01701b81b81021511ce1259030e001c05082a0844920484243,
    0x1001801c01c01701b81b81021531cc1255030e001c05082a0844920484243,
    0x1001801c01c01701b81b81021851499751030e001c05022a0848920484243,
    0x1001801c01c01701b81b81021851499761030e001c05022a0848920484243,
    0x1001801c01c01701b81b810218514b1749030e001c05022a0848920484243,
    0x1001801c01c01701b81b81021871491745030e001c05022a0848920484243,
    0x1001801c01c01701b81b81021cc1259531030e001c05022a0848920488245,
    0x1001801c01c01701b81b81021cc1271519030e001c05022a0848920488245,
    0x1001801c01c01701b81b81021cc1519271030e001c05042a0848920488243,
    0x1001801c01c01701b81b81021cc1531259030e001c05042a0848920488243,
    0x1001801c01c01701b81b81021cd1251515030e001c05022a0848920488245,
    0x1001801c01c01701b81b81021cd1511255030e001c05042a0848920488243,
    0x1001801c01c01701b81b81021ce1251515030e001c05022a0848920488245,
    0x1001801c01c01701b81b81021ce1511255030e001c05042a0848920488243,
    0x1001801c01c01701b81b814a1011749859030e001c05042a0842920490245,
    0x1001801c01c01701b81b814a1011749869030e001c05042a0842920490245,
    0x1001801c01c01701b81b814a1011859749030e001c05022a0844920490243,
    0x1001801c01c01701b81b814a1011869749030e001c05022a0844920490243
  ],
  #[
    0x1001801c01c01701b81b814a103174184d030e001c05042a0842920490245,
    0x1001801c01c01701b81b814a1031849745030e001c05022a0844920490243,
    0x1001801c01c01701b81b814a1251509855030e001c05042a0842920490249,
    0x1001801c01c01701b81b814a1251509865030e001c05042a0842920490249,
    0x1001801c01c01701b81b814a125151184d030e001c05042a0842920490249,
    0x1001801c01c01701b81b814a125152184d030e001c05042a0842920490249,
    0x1001801c01c01701b81b814a1251849515030e001c05022a0844920490249,
    0x1001801c01c01701b81b814a1251849525030e001c05022a0844920490249,
    0x1001801c01c01701b81b814a125185150d030e001c05022a0844920490249,
    0x1001801c01c01701b81b814a125186150d030e001c05022a0844920490249,
    0x1001801c01c01701b81b814a1501259859030e001c05082a0842920490245,
    0x1001801c01c01701b81b814a1501259869030e001c05082a0842920490245,
    0x1001801c01c01701b81b814a1501859259030e001c05082a0844920490243,
    0x1001801c01c01701b81b814a1501869259030e001c05082a0844920490243,
    0x1001801c01c01701b81b814a151125184d030e001c05082a0842920490245,
    0x1001801c01c01701b81b814a1511849255030e001c05082a0844920490243,
    0x1001801c01c01701b81b814a152125184d030e001c05082a0842920490245,
    0x1001801c01c01701b81b814a1521849255030e001c05082a0844920490243,
    0x1001801c01c01701b81b814a1741019855030e001c05082a0842920490249,
    0x1001801c01c01701b81b814a1741019865030e001c05082a0842920490249,
    0x1001801c01c01701b81b814a174103184d030e001c05082a0842920490249,
    0x1001801c01c01701b81b814a1741849035030e001c05082a0844920490249,
    0x1001801c01c01701b81b814a174185101d030e001c05082a0844920490249,
    0x1001801c01c01701b81b814a174186101d030e001c05082a0844920490249,
    0x1001801c01c01701b81b814a1841039749030e001c05022a0848920490243,
    0x1001801c01c01701b81b814a1841259519030e001c05022a0848920490245,
    0x1001801c01c01701b81b814a1841259529030e001c05022a0848920490245,
    0x1001801c01c01701b81b814a1841519259030e001c05042a0848920490243,
    0x1001801c01c01701b81b814a1841529259030e001c05042a0848920490243,
    0x1001801c01c01701b81b814a1841749039030e001c05042a0848920490245,
    0x1001801c01c01701b81b814a1851019745030e001c05022a0848920490243,
    0x1001801c01c01701b81b814a185125150d030e001c05022a0848920490245
  ],
  #[
    0x1001801c01c01701b81b814a1851509255030e001c05042a0848920490243,
    0x1001801c01c01701b81b814a185174101d030e001c05042a0848920490245,
    0x1001801c01c01701b81b814a1861019745030e001c05022a0848920490243,
    0x1001801c01c01701b81b814a186125150d030e001c05022a0848920490245,
    0x1001801c01c01701b81b814a1861509255030e001c05042a0848920490243,
    0x1001801c01c01701b81b814a186174101d030e001c05042a0848920490245,
    0x1001801c01c01701b81b81521011cc9259030e001c05102a0844920484243,
    0x1001801c01c01701b81b81521011cc9269030e001c05102a0844920484243,
    0x1001801c01c01701b81b81521031cc124d030e001c05102a0844920484243,
    0x1001801c01c01701b81b81521481259859030e001c05102a0842920488245,
    0x1001801c01c01701b81b81521481269859030e001c05102a0842920488245,
    0x1001801c01c01701b81b81521481859259030e001c05102a0844920488243,
    0x1001801c01c01701b81b81521481859269030e001c05102a0844920488243,
    0x1001801c01c01701b81b81521491249855030e001c05102a0842920488245,
    0x1001801c01c01701b81b8152149185124d030e001c05102a0844920488243,
    0x1001801c01c01701b81b815214a1249855030e001c05102a0842920488245,
    0x1001801c01c01701b81b815214a185124d030e001c05102a0844920488243,
    0x1001801c01c01701b81b81521851489255030e001c05102a0848920484243,
    0x1001801c01c01701b81b81521851489265030e001c05102a0848920484243,
    0x1001801c01c01701b81b8152185149124d030e001c05102a0848920484243,
    0x1001801c01c01701b81b815218514a124d030e001c05102a0848920484243,
    0x1001801c01c01701b81b81521cc1019255030e001c05102a0848920488243,
    0x1001801c01c01701b81b81521cc1019265030e001c05102a0848920488243,
    0x1001801c01c01701b81b81521cc103124d030e001c05102a0848920488243,
    0x1001801c01c01701b81b81521cc1249035030e001c05102a0848920488245,
    0x1001801c01c01701b81b81521cc125101d030e001c05102a0848920488245,
    0x1001801c01c01701b81b81521cc126101d030e001c05102a0848920488245,
    0x1001801c01c01701b81b81861011499749030e001c05022a0850920484243,
    0x1001801c01c01701b81b818610114a9749030e001c05022a0850920484243,
    0x1001801c01c01701b81b81861031489745030e001c05022a0850920484243,
    0x1001801c01c01701b81b81861481039749030e001c05022a0850920488243,
    0x1001801c01c01701b81b81861481259519030e001c05022a0850920488245
  ],
  #[
    0x1001801c01c01701b81b81861481269519030e001c05022a0850920488245,
    0x1001801c01c01701b81b81861481519259030e001c05042a0850920488243,
    0x1001801c01c01701b81b81861481519269030e001c05042a0850920488243,
    0x1001801c01c01701b81b81861481749039030e001c05042a0850920488245,
    0x1001801c01c01701b81b81861491019745030e001c05022a0850920488243,
    0x1001801c01c01701b81b81861491249515030e001c05022a0850920488245,
    0x1001801c01c01701b81b8186149151124d030e001c05042a0850920488243,
    0x1001801c01c01701b81b8186149174101d030e001c05042a0850920488245,
    0x1001801c01c01701b81b818614a1019745030e001c05022a0850920488243,
    0x1001801c01c01701b81b818614a1249515030e001c05022a0850920488245,
    0x1001801c01c01701b81b818614a151124d030e001c05042a0850920488243,
    0x1001801c01c01701b81b818614a174101d030e001c05042a0850920488245,
    0x1001801c01c01701b81b81861511489255030e001c05082a0850920484243,
    0x1001801c01c01701b81b81861511489265030e001c05082a0850920484243,
    0x1001801c01c01701b81b8186151149124d030e001c05082a0850920484243,
    0x1001801c01c01701b81b818615114a124d030e001c05082a0850920484243,
    0x1001801c01c01701b81b81ce101124950d030e001c05022a0850920490245,
    0x1001801c01c01701b81b81ce101150924d030e001c05042a0850920490243,
    0x1001801c01c01701b81b81ce102124950d030e001c05022a0850920490245,
    0x1001801c01c01701b81b81ce102150924d030e001c05042a0850920490243,
    0x1001801c01c01701b81b81ce124101950d030e001c05022a0850920490249,
    0x1001801c01c01701b81b81ce124102950d030e001c05022a0850920490249,
    0x1001801c01c01701b81b81ce124150901d030e001c05042a0850920490249,
    0x1001801c01c01701b81b81ce124150902d030e001c05042a0850920490249,
    0x1001801c01c01701b81b81ce150101924d030e001c05082a0850920490243,
    0x1001801c01c01701b81b81ce150102924d030e001c05082a0850920490243,
    0x1001801c01c01701b81b81ce150124901d030e001c05082a0850920490245,
    0x1001801c01c01701b81b81ce150124902d030e001c05082a0850920490245
  ]
]

private def stateWord (i : Nat) : Nat :=
  getElem! (getElem! packedStates (i / 32)) (i % 32)

private def witnessWords : Array (Array (Nat × Nat)) := #[
  #[
    (72, 0x300300100110010010020021000000000000000000000000001000310101030300000000),
    (72, 0x2002100110000000000000010013003100000301103030101000000000000000000000),
    (58, 0x33001001100000010010011002002100000020020000000000000000),
    (58, 0x20020011100200200000010010033100100100000000000000000000),
    (58, 0x0),
    (58, 0x0),
    (42, 0x2222302023110022220011111111200200010000),
    (68, 0x222022230202221111010011110400000202020200101111111120030200020000),
    (24, 0x2022332111002200100101),
    (37, 0x1000000000000111000020000100000),
    (35, 0x10000000020000011100002000020000000),
    (42, 0x1110011110000000200331111100110010000),
    (68, 0x11110011110200000003000204323311111111100111100111001000000000),
    (37, 0x1100110000011111111001100220022000000),
    (35, 0x11001101000001111111100111111002300),
    (24, 0x233211111100001000000),
    (30, 0x332000222111111300210020010110),
    (29, 0x33020200222211110011001100000),
    (30, 0x320202200022222211111100110011),
    (29, 0x302020022210022210010010),
    (30, 0x302020022210010111100100100000),
    (42, 0x1110011110000000200331111100110010000),
    (68, 0x11110011110200000003000204323311111111100111100111001000000000),
    (37, 0x1100110000011111111110000220022000000),
    (35, 0x11001101000001111111111110011002300),
    (24, 0x233211111100001000000),
    (42, 0x2222302023110022220011111111200200010000),
    (68, 0x222022230202221111010011110400000202020200101111111120030200020000),
    (24, 0x2022332111002200100101),
    (30, 0x222332111111300210020010110),
    (29, 0x222233020211111001100100000),
    (30, 0x222222320202211111110011001)
  ],
  #[
    (37, 0x1000000000000111000020000100000),
    (29, 0x302020022210022210010010),
    (35, 0x10000000020000011100002000020000000),
    (30, 0x302020022210010111100100100000),
    (0, 0x0),
    (0, 0x0),
    (12, 0x1111200200),
    (12, 0x100111000),
    (0, 0x0),
    (0, 0x0),
    (12, 0x1111200200),
    (14, 0x33000011000011),
    (8, 0x2000100),
    (0, 0x0),
    (12, 0x100111000),
    (20, 0x33022200002211000011),
    (14, 0x2233202211),
    (20, 0x2233022211110000),
    (14, 0x2233202211),
    (20, 0x2233022211110000),
    (8, 0x20020010),
    (8, 0x20020010),
    (0, 0x0),
    (0, 0x0),
    (14, 0x3311110000),
    (8, 0x2000100),
    (0, 0x0),
    (20, 0x2233022211110000),
    (68, 0x11100222022230202221001011110004000202020200101111200311110200020000),
    (42, 0x110022223020230022220011112002111100010000),
    (24, 0x111002022323001010100220),
    (35, 0x10000000020000010020011000020000000)
  ],
  #[
    (37, 0x1000000000000100200110000100000),
    (51, 0x110002020200222020200202221011101021100000003110000),
    (41, 0x1111000203340023402034300202431101110110),
    (41, 0x10100101040040000003021030001001000400400),
    (51, 0x1011100000003010100101101001011030001001000100100),
    (41, 0x10011011030101111000100300004004001040040),
    (30, 0x100103010111100010001001010010),
    (31, 0x10100000110000000000000100010),
    (33, 0x120000002200010000000000000020200),
    (28, 0x1111100010101102111111110000),
    (28, 0x1100020202201111111100000000),
    (26, 0x1001001110110011112002222),
    (26, 0x1001001101011020010010000),
    (28, 0x1100020202201111111100000000),
    (28, 0x1111100010101102111111110000),
    (26, 0x1001001110120022221001111),
    (23, 0x1001001110101004200000),
    (8, 0x11111111),
    (12, 0x111111111111),
    (26, 0x1001001101011010020010000),
    (0, 0x0),
    (66, 0x111010222220020202002002222021101000101101110111100101111111110060),
    (31, 0x1110102002020322203010001101001),
    (19, 0x1110000011100030110),
    (19, 0x1122022030322002222),
    (18, 0x111011333033111011),
    (12, 0x112022221011),
    (24, 0x110111330333002200002022),
    (12, 0x110222221011),
    (16, 0x1103032022222011),
    (66, 0x111002220202002222601111111110001011110001010001110001101000011000),
    (34, 0x110010001100011010010000430200420)
  ],
  #[
    (45, 0x101100000110100000202220000200222002111001100),
    (18, 0x111010000111111111),
    (31, 0x1111110001110001101000033000020),
    (0, 0x0),
    (37, 0x1010102202031000000100000000000020202),
    (0, 0x0),
    (24, 0x110111110111000000000000),
    (12, 0x11100000000),
    (45, 0x11000001100011000100110000002000002000201100),
    (37, 0x1010120001000000010000000000000002220),
    (68, 0x11110011110200000003111100020432331111100111100111000100000000),
    (42, 0x1110011110000000211003311100110010000),
    (35, 0x11001101000001111110023001100111111),
    (37, 0x1100110000011111100220022110011000000),
    (24, 0x111000232311100100000000),
    (41, 0x1111000203340023402034300022431100111011),
    (51, 0x110002020200222020200022221020111011111000000030000),
    (51, 0x1011000000103010100101101001011001003001000100100),
    (41, 0x10100101040040000003021001003001000400400),
    (41, 0x11011000202340323400000243032431110000002),
    (30, 0x110002020222200000202022221111),
    (31, 0x1100011000000000000030011000110),
    (33, 0x10002022001000000000000000002002),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11011101000220300010001000),
    (26, 0x11011101000220300010000010),
    (0, 0x0),
    (0, 0x0),
    (11, 0x11000000200),
    (11, 0x10100101000),
    (0, 0x0)
  ],
  #[
    (0, 0x0),
    (11, 0x11002000000),
    (0, 0x0),
    (39, 0x202022220310111010022001000000010100000),
    (0, 0x0),
    (11, 0x10001101000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (39, 0x22202202011101001000000000100000000202),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (0, 0x0),
    (39, 0x10111020222022001000000000000010000202),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (39, 0x101110120222022030022001000000000000101),
    (0, 0x0),
    (30, 0x111323000222111130020001100210),
    (30, 0x111320202200022222211100110011),
    (29, 0x11330202002222110011001100000),
    (30, 0x130202002220001111100100100000),
    (29, 0x130202002220022210010010)
  ],
  #[
    (30, 0x100101011103100010001001010010),
    (41, 0x10011011010111031000100300004004001040040),
    (33, 0x200100000022010202000000000000000),
    (31, 0x10110000010100010000000000000),
    (30, 0x110020020222200000202022221111),
    (41, 0x11011002002340323400000243032431110000002),
    (33, 0x201022001000200200000000000000),
    (31, 0x1100011011000110000000000000300),
    (23, 0x10001001110101000000024),
    (12, 0x111111111111),
    (8, 0x11111111),
    (0, 0x0),
    (23, 0x10101110022234001111111),
    (0, 0x0),
    (23, 0x10101110011111002223411),
    (0, 0x0),
    (8, 0x20202),
    (12, 0x101010000),
    (12, 0x101010000),
    (8, 0x20202),
    (46, 0x1110122002002202000222222020211101001101001101),
    (24, 0x111012220300022020311101),
    (23, 0x11100222021001001001010),
    (0, 0x0),
    (0, 0x0),
    (6, 0x10301),
    (2, 0x0),
    (34, 0x1101011000220224030022224101110111),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (18, 0x222000022)
  ],
  #[
    (6, 0x2002),
    (12, 0x1110000),
    (2, 0x2),
    (46, 0x1110010101011011011010110101101100101000011000),
    (24, 0x100101010110110000033000),
    (23, 0x11110110101101011001010),
    (16, 0x1003002220000111),
    (18, 0x100022202021000011),
    (0, 0x0),
    (68, 0x11110011110200000003111100020432331111100111100111000100000000),
    (42, 0x1110011110000000211003311100110010000),
    (35, 0x11001101000001111110023001111110011),
    (37, 0x1100110000011111100220022111100000000),
    (24, 0x111000232311100100000000),
    (68, 0x11100222022230202221001011110004000202020200101111200311110200020000),
    (42, 0x110022223020230022220011112002111100010000),
    (24, 0x111002022323001010100220),
    (30, 0x111000222323111130020001100210),
    (30, 0x111000222222320202211110011001),
    (29, 0x11002222330202111001100100000),
    (35, 0x10000000020000010020011000020000000),
    (30, 0x130202002220001111100100100000),
    (37, 0x1000000000000100200110000100000),
    (29, 0x130202002220022210010010),
    (28, 0x1100020202201111111100000000),
    (28, 0x1111100010101102111111110000),
    (26, 0x1001001110120022221001111),
    (26, 0x1001001101011010020010000),
    (28, 0x1111100010101102111111110000),
    (28, 0x1100020202201111111100000000),
    (26, 0x1001001110110011112002222),
    (23, 0x1001001110101002400000)
  ],
  #[
    (12, 0x111111111111),
    (8, 0x11111111),
    (26, 0x1001001101011020010010000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11011101000220300010001000),
    (26, 0x11011101000220300010000010),
    (0, 0x0),
    (0, 0x0),
    (11, 0x11000000200),
    (11, 0x101101000),
    (0, 0x0),
    (0, 0x0),
    (11, 0x11002000000),
    (0, 0x0),
    (0, 0x0),
    (39, 0x101110120202222030022001000000010100000),
    (11, 0x10110001000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (0, 0x0),
    (39, 0x20222022010111001000000000000010000202),
    (0, 0x0)
  ],
  #[
    (26, 0x11110011100011100000330020),
    (39, 0x11101022202202001000000000100000000202),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (39, 0x202220220310111010022001000000000000101),
    (0, 0x0),
    (0, 0x0),
    (51, 0x110002020200222020200202221011101021100000003110000),
    (41, 0x1111000203340023402034300202431101110110),
    (30, 0x110000020202222002002022221111),
    (41, 0x10111000002034324300200203342341110020000),
    (41, 0x10100101040040000003021030001001000400400),
    (33, 0x20001022010020020000000000000000),
    (51, 0x1011100000003010100101101001011030001001000100100),
    (31, 0x1001011011010010003000000000000),
    (41, 0x10111024303000224300023403002341100111011),
    (51, 0x110202000222200020202002221020111011111003000000000),
    (41, 0x11011000202340323400000243032431110000002),
    (30, 0x110002020222200000202022221111),
    (51, 0x100011000000103010110001100011010101000300100011000),
    (31, 0x1100011000000000000030011000110),
    (41, 0x10110001003000200440000101000300100044000),
    (33, 0x10020022001000000000000000020002),
    (30, 0x100101011103100010001001010010),
    (41, 0x10011011010111031000100300004004001040040),
    (33, 0x200100000022010202000000000000000),
    (31, 0x10110000010100010000000000000),
    (41, 0x10101101300101110010100440000003010004400),
    (30, 0x101030010111001010001010001100),
    (31, 0x1000100000110000000000000100010),
    (33, 0x102000002200001000000000000002002)
  ],
  #[
    (66, 0x111010222220020202002002222021101000101101110111100101111111110060),
    (31, 0x1110102002020322203010001101001),
    (46, 0x1110100022222202022200200220211101010110010110),
    (24, 0x111010002202032220311101),
    (19, 0x1110000011100030110),
    (23, 0x11100222021001001001010),
    (24, 0x110111110111000000000000),
    (12, 0x11100000000),
    (45, 0x11000001100011000100110000002000002000201100),
    (37, 0x1010102001000000000001000000000020022),
    (0, 0x0),
    (0, 0x0),
    (6, 0x103010),
    (2, 0x0),
    (19, 0x1122022030322002222),
    (24, 0x110111330333002200002022),
    (12, 0x110222221011),
    (18, 0x111011333033111011),
    (12, 0x112022221011),
    (16, 0x1103032022222011),
    (66, 0x111002220202002222601111111110001011110001010001110001101000011000),
    (45, 0x101100000110100000202220000200222002111001100),
    (34, 0x110010001100011010010000430200420),
    (18, 0x111010000111111111),
    (31, 0x1111110001110001101000033000020),
    (37, 0x1010120202031000000000010000000002202),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (34, 0x1011101020222400202022034101101111),
    (0, 0x0)
  ],
  #[
    (6, 0x2002),
    (18, 0x22000000000222),
    (2, 0x2),
    (12, 0x1110000),
    (46, 0x1110010110010110111110101101001010010100100100),
    (24, 0x100101100110101000300300),
    (23, 0x11110110101101011001010),
    (16, 0x1000302221000011),
    (18, 0x100220202020000111),
    (0, 0x0),
    (23, 0x10001001110101000000042),
    (8, 0x11111111),
    (12, 0x111111111111),
    (0, 0x0),
    (23, 0x10101110011111002223411),
    (0, 0x0),
    (23, 0x10101110022234001111111),
    (0, 0x0),
    (12, 0x101010000),
    (8, 0x20202),
    (8, 0x20202),
    (12, 0x101010000),
    (0, 0x0),
    (0, 0x0),
    (12, 0x110011200200),
    (12, 0x110001001000),
    (0, 0x0),
    (0, 0x0),
    (12, 0x110011200200),
    (14, 0x11330000000011),
    (0, 0x0),
    (8, 0x2000100)
  ],
  #[
    (12, 0x110001001000),
    (20, 0x11330222000022000011),
    (14, 0x11000022332022),
    (20, 0x11000022330222110000),
    (14, 0x11000022332022),
    (20, 0x11000022330222110000),
    (0, 0x0),
    (0, 0x0),
    (8, 0x20020010),
    (8, 0x20020010),
    (14, 0x11000033110000),
    (0, 0x0),
    (8, 0x2000100),
    (20, 0x11000022330222110000),
    (31, 0x1110102002020322203010001101001),
    (66, 0x111010222220020202002002222021101000101101110111100101111111110060),
    (19, 0x1110000011100030110),
    (19, 0x1122022030322002222),
    (12, 0x112022221011),
    (18, 0x111011333033111011),
    (12, 0x110222221011),
    (24, 0x110111330333002200002022),
    (16, 0x1103032022222011),
    (31, 0x1111110001110001101000033000020),
    (0, 0x0),
    (37, 0x110103022020100000202020000100000000),
    (0, 0x0),
    (66, 0x111002220202002222601111111110001011110001010001110001101000011000),
    (34, 0x110010001100011001010000204300240),
    (45, 0x101100000110100001110011000202220000200222002),
    (18, 0x111010000111111111),
    (12, 0x11100000000)
  ],
  #[
    (24, 0x110111110111000000000000),
    (37, 0x110102000100000002220000001000000000),
    (45, 0x11000001100010011000110000001100020000020002),
    (31, 0x1110102002020322203010001101001),
    (66, 0x111010222220020202002002222021101000101101110111100101111111110060),
    (24, 0x111010002202032220311101),
    (46, 0x1110100022222202022200200220211101010110010110),
    (19, 0x1110000011100030101),
    (23, 0x11102222001000101010010),
    (12, 0x11100000000),
    (24, 0x11111011111000000000000),
    (37, 0x101100020010000020022000000000000001),
    (45, 0x100001100100010010011001000010100002020002000),
    (0, 0x0),
    (0, 0x0),
    (2, 0x0),
    (6, 0x10301),
    (19, 0x1122022030322002222),
    (12, 0x110222221011),
    (24, 0x11111033333000020220022),
    (12, 0x112022221011),
    (18, 0x101111303333101111),
    (16, 0x1103032022222011),
    (31, 0x1111110001110001101000033000020),
    (37, 0x101103022020010000022020000000000001),
    (0, 0x0),
    (0, 0x0),
    (66, 0x111002220202002222601111111110001011110001010001110001101000011000),
    (45, 0x110000110001100001110101000020222020002222000),
    (34, 0x1010001001100011001001002400020304),
    (18, 0x111010000111111111),
    (0, 0x0)
  ],
  #[
    (0, 0x0),
    (0, 0x0),
    (34, 0x1101011101110100022022403002222411),
    (2, 0x2),
    (12, 0x1110000),
    (6, 0x2002),
    (18, 0x222000022),
    (24, 0x100101100110101000300300),
    (46, 0x1110010110010110111110101101001010010100100100),
    (23, 0x11110101001010111001110),
    (16, 0x1000302221000011),
    (0, 0x0),
    (18, 0x100220202020000111),
    (16, 0x2202000211001100),
    (16, 0x2202000211001100),
    (16, 0x2202000211001100),
    (16, 0x2202000211001100),
    (16, 0x1101000011110100),
    (16, 0x1101000011110100),
    (0, 0x0),
    (0, 0x0),
    (16, 0x1101000011110100),
    (16, 0x1101000011110100),
    (0, 0x0),
    (0, 0x0),
    (24, 0x111012220300022020311101),
    (46, 0x1110122002002202000222222020211101001101001101),
    (23, 0x11120002221001010001001),
    (0, 0x0),
    (0, 0x0),
    (2, 0x0),
    (6, 0x10301)
  ],
  #[
    (0, 0x0),
    (34, 0x1101011101110100022022403002222411),
    (0, 0x0),
    (0, 0x0),
    (12, 0x1110000),
    (2, 0x2),
    (18, 0x222000022),
    (6, 0x2002),
    (24, 0x100101010110110000033000),
    (46, 0x1110010101011011011010110101101100101000011000),
    (23, 0x11110110010100110101101),
    (16, 0x1003002220000111),
    (0, 0x0),
    (18, 0x100022202021000011),
    (72, 0x3300100110000110020021000000000000000000000000001000310101030300000000),
    (72, 0x2002001110000000000000010010033100000301103030101000000000000000000000),
    (58, 0x3003001001100000010011001002002100000020020000000000000000),
    (58, 0x20021001100200200000010013003100100100000000000000000000),
    (58, 0x0),
    (58, 0x0),
    (42, 0x100111000001110000000200331111100110010000),
    (68, 0x10011100000011110020000003000204323311111111100111100111001000000000),
    (37, 0x11110011111111110020020022000000),
    (35, 0x1000001111001111111111110011200300),
    (24, 0x233211111100001000000),
    (30, 0x222332111111300210020010110),
    (29, 0x222233020211111001100100000),
    (30, 0x222222320202211111110011001),
    (29, 0x302020022210022210010010),
    (30, 0x302020022210010111100100100000),
    (42, 0x302023002222110022220011111111200200010000),
    (68, 0x30202220022202221111001011110004000202020200101111111120030200020000)
  ],
  #[
    (24, 0x332002022111000220010101),
    (37, 0x1000000000000110010020000100000),
    (35, 0x10000000020000011001002000020000000),
    (42, 0x100111000001110000000200331111100110010000),
    (68, 0x10011100000011110020000003000204323311111111100111100111001000000000),
    (37, 0x11110011111111001120020022000000),
    (35, 0x1000001111001111111100111111200300),
    (24, 0x233211111100001000000),
    (42, 0x2222302023110022221100111111002200000100),
    (68, 0x222022230202221111010011110400000202020211001011111100230020000200),
    (24, 0x2022332111000220100101),
    (30, 0x222332111111002310020100110),
    (29, 0x222233020211111001100100000),
    (30, 0x222222320202211111110011001),
    (37, 0x10000000110012000010000000),
    (29, 0x2223020210022211001000),
    (35, 0x100200000011001200002000000000),
    (30, 0x2223020210100111110010000000),
    (14, 0x3311110000),
    (8, 0x2000100),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (12, 0x1111200200),
    (20, 0x2233022211110000),
    (12, 0x100111000),
    (14, 0x3311110000),
    (8, 0x2000100),
    (0, 0x0),
    (20, 0x2233022211110000),
    (0, 0x0),
    (0, 0x0)
  ],
  #[
    (12, 0x1111200200),
    (12, 0x100111000),
    (14, 0x2233202211),
    (20, 0x2233022211110000),
    (14, 0x2233202211),
    (20, 0x2233022211110000),
    (8, 0x20020010),
    (8, 0x20020010),
    (0, 0x0),
    (0, 0x0),
    (68, 0x10011100000011110020000003111100020432331111100111100111000100000000),
    (42, 0x100111000001110000000211003311100110010000),
    (35, 0x1000001111001111112003001111110011),
    (37, 0x11110011111120020022111100000000),
    (24, 0x111000232311100100000000),
    (41, 0x10111000002034324300020203342341110020000),
    (30, 0x110000020202222000202022221111),
    (31, 0x1001011000300000000000011010010),
    (33, 0x10020022010000000000000000200020),
    (41, 0x10111024303000224300023403002341100111011),
    (51, 0x110202000222200020202002221020111011111003000000000),
    (51, 0x100011000000103010110001100011010101000300100011000),
    (41, 0x10110001003000200440000101000300100044000),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11011101000220300010001000),
    (26, 0x11011101000220300010000010),
    (0, 0x0),
    (39, 0x202222020311101010022001000101000000000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0)
  ],
  #[
    (11, 0x11000000200),
    (0, 0x0),
    (11, 0x101101000),
    (0, 0x0),
    (0, 0x0),
    (39, 0x111010122202202030022001000000001010000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (11, 0x11002000000),
    (11, 0x10110001000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (39, 0x20222022010111001000000000000010000202),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (0, 0x0),
    (39, 0x11101022202202001000000000100000000202),
    (0, 0x0),
    (30, 0x111000222323111130020001100210),
    (30, 0x111000222222320202211110011001),
    (29, 0x11002222330202111001100100000),
    (30, 0x130202002220001111100100100000),
    (29, 0x130202002220022210010010)
  ],
  #[
    (30, 0x110000020202222002002022221111),
    (41, 0x10111000002034324300200203342341110020000),
    (33, 0x2001022010020002000000000000000),
    (31, 0x1001011011010010003000000000000),
    (30, 0x101001011130001010001010001100),
    (41, 0x10101101010111300010100440000003010004400),
    (33, 0x20100000022001020020000000000000),
    (31, 0x1000110000010100010000000000000),
    (23, 0x1001001110101002400000),
    (12, 0x111111111111),
    (8, 0x11111111),
    (0, 0x0),
    (23, 0x1110110202243010111111),
    (0, 0x0),
    (23, 0x1110110101111020224311),
    (0, 0x0),
    (8, 0x20202),
    (12, 0x101010000),
    (12, 0x101010000),
    (8, 0x20202),
    (46, 0x1110100022222202022200200220211101010110010110),
    (24, 0x111010002202032220311101),
    (23, 0x11100222021001001001010),
    (34, 0x1011101020222400202022034101101111),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (18, 0x22000000000222),
    (6, 0x2002),
    (12, 0x1110000),
    (2, 0x2),
    (0, 0x0)
  ],
  #[
    (0, 0x0),
    (6, 0x103010),
    (2, 0x0),
    (46, 0x1110010110010110111110101101001010010100100100),
    (24, 0x100101100110101000300300),
    (23, 0x11110110101101011001010),
    (16, 0x1000302221000011),
    (18, 0x100220202020000111),
    (0, 0x0),
    (68, 0x11130202220022202221000111110000040202020200101111200311110200020000),
    (42, 0x113020230022220022220011112002111100010000),
    (24, 0x111323002022000110100022),
    (35, 0x10000000020000010020010010020000000),
    (37, 0x1000000000000100200100100100000),
    (51, 0x110202002022200020202002221011101021100300000110000),
    (41, 0x10111024303002024300023403002341101110110),
    (41, 0x10110001003000200440000103001000100044000),
    (51, 0x100011100000003010110001100011010103001000100011000),
    (41, 0x10101101300101110010100440000003010004400),
    (30, 0x101030010111001010001010001100),
    (31, 0x1000100000110000000000000100010),
    (33, 0x102000002200001000000000000002002),
    (28, 0x1111100010101102111111110000),
    (28, 0x1100020202201111111100000000),
    (26, 0x10001001101101011110202222),
    (26, 0x10001001101010102001010000),
    (28, 0x1100020202201111111100000000),
    (28, 0x1111100010101102111111110000),
    (26, 0x10001001101102022220101111),
    (23, 0x10001001110101000000042),
    (8, 0x11111111),
    (12, 0x111111111111)
  ],
  #[
    (26, 0x10001001101010101002010000),
    (0, 0x0),
    (66, 0x111010020022220202222200202021101000110110101111100101111111110060),
    (31, 0x1110122203020020203010001011001),
    (19, 0x1110000011100030101),
    (19, 0x1122022030322002222),
    (18, 0x101111303333101111),
    (12, 0x112022221011),
    (24, 0x11111033333000020220022),
    (12, 0x110222221011),
    (16, 0x1103032022222011),
    (66, 0x111002220202002222601111111001100111001100110010011010100100100100),
    (34, 0x1010001001100011001010004200030420),
    (45, 0x110000110001100000020222020002222000111010100),
    (18, 0x111010000111111111),
    (31, 0x1111110010011010100100300300002),
    (0, 0x0),
    (37, 0x110102022030100000000010000000020202),
    (0, 0x0),
    (24, 0x11111011111000000000000),
    (12, 0x11100000000),
    (45, 0x100001100100010011000101000000202000200010100),
    (37, 0x110102000100000000000100000000002220),
    (68, 0x10011100000011110020000003111100020432331111100111100111000100000000),
    (42, 0x100111000001110000000211003311100110010000),
    (35, 0x1000001111001111112003001100111111),
    (37, 0x11110011111120020022110011000000),
    (24, 0x111000232311100100000000),
    (68, 0x11100222022230202221001011110004000202020211001011002311110020000200),
    (42, 0x110022223020230022221100110022111100000100),
    (24, 0x111002022323001010100022),
    (30, 0x111000222323111100230010100210)
  ],
  #[
    (30, 0x111000222222320202211110011001),
    (29, 0x11002222330202111001100100000),
    (35, 0x100200000012000010012000000000),
    (30, 0x100222302020010111110010000000),
    (37, 0x10000000120000100110000000),
    (29, 0x100222302020022211001000),
    (0, 0x0),
    (0, 0x0),
    (26, 0x11011101000220300010001000),
    (26, 0x11011101000220300010000010),
    (0, 0x0),
    (0, 0x0),
    (39, 0x111010120222202030022001000101000000000),
    (0, 0x0),
    (0, 0x0),
    (11, 0x11000000200),
    (0, 0x0),
    (11, 0x10100101000),
    (0, 0x0),
    (39, 0x222022020311101010022001000000001010000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (11, 0x11002000000),
    (11, 0x10001101000),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0)
  ],
  #[
    (0, 0x0),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (0, 0x0),
    (39, 0x22202202011101001000000000100000000202),
    (0, 0x0),
    (26, 0x11110011100011100000330020),
    (39, 0x10111020222022001000000000000010000202),
    (0, 0x0),
    (0, 0x0),
    (41, 0x10111000002034324300020203342341110020000),
    (30, 0x110000020202222000202022221111),
    (41, 0x1111000203340023402034300022431100111011),
    (51, 0x110002020200222020200022221020111011111000000030000),
    (31, 0x1001011000300000000000011010010),
    (51, 0x1011000000103010100101101001011001003001000100100),
    (33, 0x10200022010000000000000000200200),
    (41, 0x10100101040040000003021001003001000400400),
    (41, 0x10011011030101111000100300004004001040040),
    (30, 0x100103010111100010001001010010),
    (31, 0x10100000110000000000000100010),
    (33, 0x120000002200010000000000000020200),
    (30, 0x101001011130001010001010001100),
    (41, 0x10101101010111300010100440000003010004400),
    (33, 0x20100000022001020020000000000000),
    (31, 0x1000110000010100010000000000000),
    (51, 0x110202002022200020202002221011101021100300000110000),
    (41, 0x10111024303002024300023403002341101110110),
    (30, 0x110020020222200000202022221111),
    (41, 0x11011002002340323400000243032431110000002),
    (41, 0x10110001003000200440000103001000100044000),
    (33, 0x2001022001002000200000000000000)
  ],
  #[
    (51, 0x100011100000003010110001100011010103001000100011000),
    (31, 0x1100011011000110000000000000300),
    (23, 0x1001001110101004200000),
    (8, 0x11111111),
    (12, 0x111111111111),
    (0, 0x0),
    (23, 0x1110110101111020224311),
    (0, 0x0),
    (23, 0x1110110202243010111111),
    (0, 0x0),
    (12, 0x101010000),
    (8, 0x20202),
    (8, 0x20202),
    (12, 0x101010000),
    (28, 0x1100020202201111111100000000),
    (28, 0x1111100010101102111111110000),
    (26, 0x10001001101102022220101111),
    (26, 0x10001001101010101002010000),
    (28, 0x1111100010101102111111110000),
    (28, 0x1100020202201111111100000000),
    (26, 0x10001001101101011110202222),
    (23, 0x10001001110101000000024),
    (12, 0x111111111111),
    (8, 0x11111111),
    (26, 0x10001001101010102001010000),
    (0, 0x0),
    (66, 0x111010222220020202002002222021101000101101110111111100101111110006),
    (31, 0x1110102002020322203010001101001),
    (46, 0x1110100022222202022200200220211101010110010110),
    (24, 0x111010002202032220311101),
    (19, 0x1100001110100300101),
    (23, 0x11122020021010010000101)
  ],
  #[
    (24, 0x11111011111000000000000),
    (12, 0x11100000000),
    (45, 0x100001100100010011000101000000202000200010100),
    (37, 0x110100200100000000000000010000020022),
    (0, 0x0),
    (0, 0x0),
    (6, 0x10301),
    (2, 0x0),
    (19, 0x1120222003322002222),
    (24, 0x11111033333000020220022),
    (12, 0x110222221011),
    (18, 0x101111303333101111),
    (12, 0x112022221011),
    (16, 0x1100330222222110),
    (66, 0x111002022202002222061111111110001011110001010001110001101000011000),
    (45, 0x110000110001100000020222020002222000111010100),
    (34, 0x1010001001100011001010004200030420),
    (18, 0x111111010000111111),
    (31, 0x1111110001110001101000033000020),
    (37, 0x110102202030100000000000001000002202),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (34, 0x1101011000220224030022224101110111),
    (0, 0x0),
    (6, 0x2002),
    (18, 0x222000022),
    (2, 0x2),
    (12, 0x1110000),
    (46, 0x1110010110010110111110101101001010010100100100),
    (24, 0x100101100110101000300300)
  ],
  #[
    (23, 0x11110111001110010100101),
    (16, 0x1003002220000111),
    (18, 0x100022202021000011),
    (0, 0x0),
    (14, 0x11000033110000),
    (0, 0x0),
    (8, 0x2000100),
    (0, 0x0),
    (0, 0x0),
    (12, 0x110011200200),
    (20, 0x11000022330222110000),
    (12, 0x110001001000),
    (14, 0x11000033110000),
    (0, 0x0),
    (8, 0x2000100),
    (20, 0x11000022330222110000),
    (0, 0x0),
    (0, 0x0),
    (12, 0x110011200200),
    (12, 0x110001001000),
    (14, 0x11000022332022),
    (20, 0x11000022330222110000),
    (14, 0x11000022332022),
    (20, 0x11000022330222110000),
    (0, 0x0),
    (0, 0x0),
    (8, 0x20020010),
    (8, 0x20020010),
    (24, 0x111012220300022020311101),
    (46, 0x1110122002002202000222222020211101001101001101),
    (31, 0x1110122203020020203010001011001),
    (66, 0x111010020022220202222200202021101000110110101111100101111111110060)
  ],
  #[
    (23, 0x11120002221001010001001),
    (19, 0x1110000011100030110),
    (0, 0x0),
    (0, 0x0),
    (2, 0x0),
    (6, 0x103010),
    (12, 0x11100000000),
    (24, 0x110111110111000000000000),
    (37, 0x110100200100000020022000000000100000),
    (45, 0x11000001100010011000110000001100020000020002),
    (0, 0x0),
    (0, 0x0),
    (0, 0x0),
    (34, 0x1011101101101102022240020202203411),
    (2, 0x2),
    (12, 0x1110000),
    (6, 0x2002),
    (18, 0x22000000000222),
    (24, 0x100101010110110000033000),
    (46, 0x1110010101011011011010110101101100101000011000),
    (23, 0x11110110010100110101101),
    (16, 0x1000302221000011),
    (0, 0x0),
    (18, 0x100220202020000111),
    (19, 0x1122022030322002222),
    (12, 0x110222221011),
    (24, 0x110111330333002200002022),
    (12, 0x112022221011),
    (18, 0x111011333033111011),
    (16, 0x1103032022222011),
    (31, 0x1111110010011010100100300300002),
    (37, 0x110103202020100000022020000000010000)
  ],
  #[
    (0, 0x0),
    (0, 0x0),
    (66, 0x111002220202002222601111111001100111001100110010011010100100100100),
    (45, 0x101100000110100001110011000202220000200222002),
    (34, 0x110010001100011001010000204300240),
    (18, 0x111010000111111111),
    (24, 0x111010002202032220311101),
    (46, 0x1110100022222202022200200220211101010110010110),
    (23, 0x11120002221001010001001),
    (0, 0x0),
    (34, 0x1011101101101102022240020202203411),
    (0, 0x0),
    (0, 0x0),
    (12, 0x1110000),
    (2, 0x2),
    (18, 0x22000000000222),
    (6, 0x2002),
    (0, 0x0),
    (0, 0x0),
    (2, 0x0),
    (6, 0x103010),
    (24, 0x100101100110101000300300),
    (46, 0x1110010110010110111110101101001010010100100100),
    (23, 0x11110110010100110101101),
    (16, 0x1000302221000011),
    (0, 0x0),
    (18, 0x100220202020000111),
    (31, 0x1110122203020020203010001011001),
    (66, 0x111010020022220202222200202021101000110110101111100101111111110060),
    (19, 0x1110000011100030101),
    (19, 0x1122022030322002222),
    (12, 0x112022221011)
  ],
  #[
    (18, 0x101111303333101111),
    (12, 0x110222221011),
    (24, 0x11111033333000020220022),
    (16, 0x1103032022222011),
    (31, 0x1111110010011010100100300300002),
    (0, 0x0),
    (37, 0x101103020220010000202020000000010000),
    (0, 0x0),
    (66, 0x111002220202002222601111111001100111001100110010011010100100100100),
    (34, 0x1010001001100011001001002400020304),
    (45, 0x110000110001100001110101000020222020002222000),
    (18, 0x111010000111111111),
    (12, 0x11100000000),
    (24, 0x11111011111000000000000),
    (37, 0x101100200010000002220000000000010000),
    (45, 0x100001100100010010011001000010100002020002000),
    (16, 0x200022211010100),
    (16, 0x200022211010100),
    (16, 0x2202000211001100),
    (16, 0x2202000211001100),
    (16, 0x1010100101101010),
    (16, 0x1101000011110100),
    (0, 0x0),
    (0, 0x0),
    (16, 0x1010100101101010),
    (16, 0x1101000011110100),
    (0, 0x0),
    (0, 0x0)
  ]
]

private def witnessWord (i : Nat) : (Nat × Nat) :=
  getElem! (getElem! witnessWords (i / 32)) (i % 32)


private def checkWord (i : Nat) : Bool :=
  let forms := admissible (unpack (stateWord i))
  let (count, word) := (witnessWord i)
  checkSuffixes forms count word

private theorem checked_word_color {i : Nat} {xs : Array Nat}
    (h : checkWord i = true) (hm : xs ∈ admissible (unpack (stateWord i))) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_suffix_color h hm

private def checkWordWindow (start count : Nat) : Bool :=
  (List.range' start count).all checkWord

private theorem appendWindows {start a b : Nat}
    (ha : checkWordWindow start a = true) (hb : checkWordWindow (start + a) b = true) :
    checkWordWindow start (a + b) = true := by
  unfold checkWordWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

private theorem word_for_index {start count j : Nat}
    (h : checkWordWindow start count = true)
    (hj : j ∈ List.range' start count) : checkWord j = true :=
  List.all_eq_true.mp h j hj

private def modeStateIndices : List Nat := List.range' 0 924

private def modeGenerated : List State := (rawOutside true).filterMap (mkState true)

private def searchPacked (word : Nat) : Nat → Nat → Nat
  | 0, base => base
  | n + 1, base =>
    let next := base + (1 <<< n)
    if next < 924 && (stateWord next) ≤ word then searchPacked word n next
    else searchPacked word n base

private def packedMatches (state : State) : Bool :=
  let needle := packState state
  let i := searchPacked needle 10 0
  (decide (i < 924) && (stateWord i) == needle) && decide (unpack needle = state)

private def modeSeeds : List SlotChoice := ordinarySlots

private def modeRawAt (seed : SlotChoice) : List Raw :=
  let (a, ea) := seed
  ordinarySlots.flatMap fun (b, eb) =>
    shifts.flatMap fun shift =>
      (permutations3 b).flatMap fun vs =>
        W34.flatMap fun r =>
          W012.map fun u =>
            (associate a 0 ++ associate vs shift ++ [[5, 6, 7], [8, 9, 10], Tx],
              ea ++ eb ++ [[u, r], W012.erase u])

private def seedHasTable (seed : SlotChoice) : Bool :=
  ((modeRawAt seed).filterMap (mkState true)).all packedMatches

private def checkSeedWindow (start count : Nat) : Bool :=
  (List.range' start count).all fun i => seedHasTable (getElem! modeSeeds (i))

private theorem appendSeedWindows {start a b : Nat}
    (ha : checkSeedWindow start a = true) (hb : checkSeedWindow (start + a) b = true) :
    checkSeedWindow start (a + b) = true := by
  unfold checkSeedWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk15 :
    (checkWordWindow 0 4 = true) ∧
    (checkWordWindow 4 4 = true) ∧
    (checkWordWindow 8 4 = true) ∧
    (checkWordWindow 12 4 = true) ∧
    (checkWordWindow 16 4 = true) ∧
    (checkWordWindow 20 4 = true) ∧
    (checkWordWindow 24 4 = true) ∧
    (checkWordWindow 28 4 = true) ∧
    (checkWordWindow 32 4 = true) ∧
    (checkWordWindow 36 4 = true) ∧
    (checkWordWindow 40 4 = true) ∧
    (checkWordWindow 44 4 = true) ∧
    (checkWordWindow 48 4 = true) ∧
    (checkWordWindow 52 4 = true) ∧
    (checkWordWindow 56 4 = true) ∧
    (checkWordWindow 60 4 = true) ∧
    (checkWordWindow 64 4 = true) ∧
    (checkWordWindow 68 4 = true) ∧
    (checkWordWindow 72 4 = true) ∧
    (checkWordWindow 76 4 = true) ∧
    (checkWordWindow 80 4 = true) ∧
    (checkWordWindow 84 4 = true) ∧
    (checkWordWindow 88 4 = true) ∧
    (checkWordWindow 92 4 = true) ∧
    (checkWordWindow 96 4 = true) ∧
    (checkWordWindow 100 4 = true) ∧
    (checkWordWindow 104 4 = true) ∧
    (checkWordWindow 108 4 = true) ∧
    (checkWordWindow 112 4 = true) ∧
    (checkWordWindow 116 4 = true) ∧
    (checkWordWindow 120 4 = true) ∧
    (checkWordWindow 124 4 = true) ∧
    (checkWordWindow 128 4 = true) ∧
    (checkWordWindow 132 4 = true) ∧
    (checkWordWindow 136 4 = true) ∧
    (checkWordWindow 140 4 = true) ∧
    (checkWordWindow 144 4 = true) ∧
    (checkWordWindow 148 4 = true) ∧
    (checkWordWindow 152 4 = true) ∧
    (checkWordWindow 156 4 = true) ∧
    (checkWordWindow 160 4 = true) ∧
    (checkWordWindow 164 4 = true) ∧
    (checkWordWindow 168 4 = true) ∧
    (checkWordWindow 172 4 = true) ∧
    (checkWordWindow 176 4 = true) ∧
    (checkWordWindow 180 4 = true) ∧
    (checkWordWindow 184 4 = true) ∧
    (checkWordWindow 188 4 = true) ∧
    (checkWordWindow 192 4 = true) ∧
    (checkWordWindow 196 4 = true) ∧
    (checkWordWindow 200 4 = true) ∧
    (checkWordWindow 204 4 = true) ∧
    (checkWordWindow 208 4 = true) ∧
    (checkWordWindow 212 4 = true) ∧
    (checkWordWindow 216 4 = true) ∧
    (checkWordWindow 220 4 = true) ∧
    (checkWordWindow 224 4 = true) ∧
    (checkWordWindow 228 4 = true) ∧
    (checkWordWindow 232 4 = true) ∧
    (checkWordWindow 236 4 = true) ∧
    (checkWordWindow 240 4 = true) ∧
    (checkWordWindow 244 4 = true) ∧
    (checkWordWindow 248 4 = true) ∧
    (checkWordWindow 252 4 = true) ∧
    (checkWordWindow 256 4 = true) ∧
    (checkWordWindow 260 4 = true) ∧
    (checkWordWindow 264 4 = true) ∧
    (checkWordWindow 268 4 = true) ∧
    (checkWordWindow 272 4 = true) ∧
    (checkWordWindow 276 4 = true) ∧
    (checkWordWindow 280 4 = true) ∧
    (checkWordWindow 284 4 = true) ∧
    (checkWordWindow 288 4 = true) ∧
    (checkWordWindow 292 4 = true) ∧
    (checkWordWindow 296 4 = true) ∧
    (checkWordWindow 300 4 = true) ∧
    (checkWordWindow 304 4 = true) ∧
    (checkWordWindow 308 4 = true) ∧
    (checkWordWindow 312 4 = true) ∧
    (checkWordWindow 316 4 = true) ∧
    (checkWordWindow 320 4 = true) ∧
    (checkWordWindow 324 4 = true) ∧
    (checkWordWindow 328 4 = true) ∧
    (checkWordWindow 332 4 = true) ∧
    (checkWordWindow 336 4 = true) ∧
    (checkWordWindow 340 4 = true) ∧
    (checkWordWindow 344 4 = true) ∧
    (checkWordWindow 348 4 = true) ∧
    (checkWordWindow 352 4 = true) ∧
    (checkWordWindow 356 4 = true) ∧
    (checkWordWindow 360 4 = true) ∧
    (checkWordWindow 364 4 = true) ∧
    (checkWordWindow 368 4 = true) ∧
    (checkWordWindow 372 4 = true) ∧
    (checkWordWindow 376 4 = true) ∧
    (checkWordWindow 380 4 = true) ∧
    (checkWordWindow 384 4 = true) ∧
    (checkWordWindow 388 4 = true) ∧
    (checkWordWindow 392 4 = true) ∧
    (checkWordWindow 396 4 = true) ∧
    (checkWordWindow 400 4 = true) ∧
    (checkWordWindow 404 4 = true) ∧
    (checkWordWindow 408 4 = true) ∧
    (checkWordWindow 412 4 = true) ∧
    (checkWordWindow 416 4 = true) ∧
    (checkWordWindow 420 4 = true) ∧
    (checkWordWindow 424 4 = true) ∧
    (checkWordWindow 428 4 = true) ∧
    (checkWordWindow 432 4 = true) ∧
    (checkWordWindow 436 4 = true) ∧
    (checkWordWindow 440 4 = true) ∧
    (checkWordWindow 444 4 = true) ∧
    (checkWordWindow 448 4 = true) ∧
    (checkWordWindow 452 4 = true) ∧
    (checkWordWindow 456 4 = true) ∧
    (checkWordWindow 460 4 = true) ∧
    (checkWordWindow 464 4 = true) ∧
    (checkWordWindow 468 4 = true) ∧
    (checkWordWindow 472 4 = true) ∧
    (checkWordWindow 476 4 = true) ∧
    (checkWordWindow 480 4 = true) := by
  have wordWindow_0_4 : checkWordWindow 0 4 = true := by
      decide +kernel
  have wordWindow_4_4 : checkWordWindow 4 4 = true := by
      decide +kernel
  have wordWindow_8_4 : checkWordWindow 8 4 = true := by
      decide +kernel
  have wordWindow_12_4 : checkWordWindow 12 4 = true := by
      decide +kernel
  have wordWindow_16_4 : checkWordWindow 16 4 = true := by
      decide +kernel
  have wordWindow_20_4 : checkWordWindow 20 4 = true := by
      decide +kernel
  have wordWindow_24_4 : checkWordWindow 24 4 = true := by
      decide +kernel
  have wordWindow_28_4 : checkWordWindow 28 4 = true := by
      decide +kernel
  have wordWindow_32_4 : checkWordWindow 32 4 = true := by
      decide +kernel
  have wordWindow_36_4 : checkWordWindow 36 4 = true := by
      decide +kernel
  have wordWindow_40_4 : checkWordWindow 40 4 = true := by
      decide +kernel
  have wordWindow_44_4 : checkWordWindow 44 4 = true := by
      decide +kernel
  have wordWindow_48_4 : checkWordWindow 48 4 = true := by
      decide +kernel
  have wordWindow_52_4 : checkWordWindow 52 4 = true := by
      decide +kernel
  have wordWindow_56_4 : checkWordWindow 56 4 = true := by
      decide +kernel
  have wordWindow_60_4 : checkWordWindow 60 4 = true := by
      decide +kernel
  have wordWindow_64_4 : checkWordWindow 64 4 = true := by
      decide +kernel
  have wordWindow_68_4 : checkWordWindow 68 4 = true := by
      decide +kernel
  have wordWindow_72_4 : checkWordWindow 72 4 = true := by
      decide +kernel
  have wordWindow_76_4 : checkWordWindow 76 4 = true := by
      decide +kernel
  have wordWindow_80_4 : checkWordWindow 80 4 = true := by
      decide +kernel
  have wordWindow_84_4 : checkWordWindow 84 4 = true := by
      decide +kernel
  have wordWindow_88_4 : checkWordWindow 88 4 = true := by
      decide +kernel
  have wordWindow_92_4 : checkWordWindow 92 4 = true := by
      decide +kernel
  have wordWindow_96_4 : checkWordWindow 96 4 = true := by
      decide +kernel
  have wordWindow_100_4 : checkWordWindow 100 4 = true := by
      decide +kernel
  have wordWindow_104_4 : checkWordWindow 104 4 = true := by
      decide +kernel
  have wordWindow_108_4 : checkWordWindow 108 4 = true := by
      decide +kernel
  have wordWindow_112_4 : checkWordWindow 112 4 = true := by
      decide +kernel
  have wordWindow_116_4 : checkWordWindow 116 4 = true := by
      decide +kernel
  have wordWindow_120_4 : checkWordWindow 120 4 = true := by
      decide +kernel
  have wordWindow_124_4 : checkWordWindow 124 4 = true := by
      decide +kernel
  have wordWindow_128_4 : checkWordWindow 128 4 = true := by
      decide +kernel
  have wordWindow_132_4 : checkWordWindow 132 4 = true := by
      decide +kernel
  have wordWindow_136_4 : checkWordWindow 136 4 = true := by
      decide +kernel
  have wordWindow_140_4 : checkWordWindow 140 4 = true := by
      decide +kernel
  have wordWindow_144_4 : checkWordWindow 144 4 = true := by
      decide +kernel
  have wordWindow_148_4 : checkWordWindow 148 4 = true := by
      decide +kernel
  have wordWindow_152_4 : checkWordWindow 152 4 = true := by
      decide +kernel
  have wordWindow_156_4 : checkWordWindow 156 4 = true := by
      decide +kernel
  have wordWindow_160_4 : checkWordWindow 160 4 = true := by
      decide +kernel
  have wordWindow_164_4 : checkWordWindow 164 4 = true := by
      decide +kernel
  have wordWindow_168_4 : checkWordWindow 168 4 = true := by
      decide +kernel
  have wordWindow_172_4 : checkWordWindow 172 4 = true := by
      decide +kernel
  have wordWindow_176_4 : checkWordWindow 176 4 = true := by
      decide +kernel
  have wordWindow_180_4 : checkWordWindow 180 4 = true := by
      decide +kernel
  have wordWindow_184_4 : checkWordWindow 184 4 = true := by
      decide +kernel
  have wordWindow_188_4 : checkWordWindow 188 4 = true := by
      decide +kernel
  have wordWindow_192_4 : checkWordWindow 192 4 = true := by
      decide +kernel
  have wordWindow_196_4 : checkWordWindow 196 4 = true := by
      decide +kernel
  have wordWindow_200_4 : checkWordWindow 200 4 = true := by
      decide +kernel
  have wordWindow_204_4 : checkWordWindow 204 4 = true := by
      decide +kernel
  have wordWindow_208_4 : checkWordWindow 208 4 = true := by
      decide +kernel
  have wordWindow_212_4 : checkWordWindow 212 4 = true := by
      decide +kernel
  have wordWindow_216_4 : checkWordWindow 216 4 = true := by
      decide +kernel
  have wordWindow_220_4 : checkWordWindow 220 4 = true := by
      decide +kernel
  have wordWindow_224_4 : checkWordWindow 224 4 = true := by
      decide +kernel
  have wordWindow_228_4 : checkWordWindow 228 4 = true := by
      decide +kernel
  have wordWindow_232_4 : checkWordWindow 232 4 = true := by
      decide +kernel
  have wordWindow_236_4 : checkWordWindow 236 4 = true := by
      decide +kernel
  have wordWindow_240_4 : checkWordWindow 240 4 = true := by
      decide +kernel
  have wordWindow_244_4 : checkWordWindow 244 4 = true := by
      decide +kernel
  have wordWindow_248_4 : checkWordWindow 248 4 = true := by
      decide +kernel
  have wordWindow_252_4 : checkWordWindow 252 4 = true := by
      decide +kernel
  have wordWindow_256_4 : checkWordWindow 256 4 = true := by
      decide +kernel
  have wordWindow_260_4 : checkWordWindow 260 4 = true := by
      decide +kernel
  have wordWindow_264_4 : checkWordWindow 264 4 = true := by
      decide +kernel
  have wordWindow_268_4 : checkWordWindow 268 4 = true := by
      decide +kernel
  have wordWindow_272_4 : checkWordWindow 272 4 = true := by
      decide +kernel
  have wordWindow_276_4 : checkWordWindow 276 4 = true := by
      decide +kernel
  have wordWindow_280_4 : checkWordWindow 280 4 = true := by
      decide +kernel
  have wordWindow_284_4 : checkWordWindow 284 4 = true := by
      decide +kernel
  have wordWindow_288_4 : checkWordWindow 288 4 = true := by
      decide +kernel
  have wordWindow_292_4 : checkWordWindow 292 4 = true := by
      decide +kernel
  have wordWindow_296_4 : checkWordWindow 296 4 = true := by
      decide +kernel
  have wordWindow_300_4 : checkWordWindow 300 4 = true := by
      decide +kernel
  have wordWindow_304_4 : checkWordWindow 304 4 = true := by
      decide +kernel
  have wordWindow_308_4 : checkWordWindow 308 4 = true := by
      decide +kernel
  have wordWindow_312_4 : checkWordWindow 312 4 = true := by
      decide +kernel
  have wordWindow_316_4 : checkWordWindow 316 4 = true := by
      decide +kernel
  have wordWindow_320_4 : checkWordWindow 320 4 = true := by
      decide +kernel
  have wordWindow_324_4 : checkWordWindow 324 4 = true := by
      decide +kernel
  have wordWindow_328_4 : checkWordWindow 328 4 = true := by
      decide +kernel
  have wordWindow_332_4 : checkWordWindow 332 4 = true := by
      decide +kernel
  have wordWindow_336_4 : checkWordWindow 336 4 = true := by
      decide +kernel
  have wordWindow_340_4 : checkWordWindow 340 4 = true := by
      decide +kernel
  have wordWindow_344_4 : checkWordWindow 344 4 = true := by
      decide +kernel
  have wordWindow_348_4 : checkWordWindow 348 4 = true := by
      decide +kernel
  have wordWindow_352_4 : checkWordWindow 352 4 = true := by
      decide +kernel
  have wordWindow_356_4 : checkWordWindow 356 4 = true := by
      decide +kernel
  have wordWindow_360_4 : checkWordWindow 360 4 = true := by
      decide +kernel
  have wordWindow_364_4 : checkWordWindow 364 4 = true := by
      decide +kernel
  have wordWindow_368_4 : checkWordWindow 368 4 = true := by
      decide +kernel
  have wordWindow_372_4 : checkWordWindow 372 4 = true := by
      decide +kernel
  have wordWindow_376_4 : checkWordWindow 376 4 = true := by
      decide +kernel
  have wordWindow_380_4 : checkWordWindow 380 4 = true := by
      decide +kernel
  have wordWindow_384_4 : checkWordWindow 384 4 = true := by
      decide +kernel
  have wordWindow_388_4 : checkWordWindow 388 4 = true := by
      decide +kernel
  have wordWindow_392_4 : checkWordWindow 392 4 = true := by
      decide +kernel
  have wordWindow_396_4 : checkWordWindow 396 4 = true := by
      decide +kernel
  have wordWindow_400_4 : checkWordWindow 400 4 = true := by
      decide +kernel
  have wordWindow_404_4 : checkWordWindow 404 4 = true := by
      decide +kernel
  have wordWindow_408_4 : checkWordWindow 408 4 = true := by
      decide +kernel
  have wordWindow_412_4 : checkWordWindow 412 4 = true := by
      decide +kernel
  have wordWindow_416_4 : checkWordWindow 416 4 = true := by
      decide +kernel
  have wordWindow_420_4 : checkWordWindow 420 4 = true := by
      decide +kernel
  have wordWindow_424_4 : checkWordWindow 424 4 = true := by
      decide +kernel
  have wordWindow_428_4 : checkWordWindow 428 4 = true := by
      decide +kernel
  have wordWindow_432_4 : checkWordWindow 432 4 = true := by
      decide +kernel
  have wordWindow_436_4 : checkWordWindow 436 4 = true := by
      decide +kernel
  have wordWindow_440_4 : checkWordWindow 440 4 = true := by
      decide +kernel
  have wordWindow_444_4 : checkWordWindow 444 4 = true := by
      decide +kernel
  have wordWindow_448_4 : checkWordWindow 448 4 = true := by
      decide +kernel
  have wordWindow_452_4 : checkWordWindow 452 4 = true := by
      decide +kernel
  have wordWindow_456_4 : checkWordWindow 456 4 = true := by
      decide +kernel
  have wordWindow_460_4 : checkWordWindow 460 4 = true := by
      decide +kernel
  have wordWindow_464_4 : checkWordWindow 464 4 = true := by
      decide +kernel
  have wordWindow_468_4 : checkWordWindow 468 4 = true := by
      decide +kernel
  have wordWindow_472_4 : checkWordWindow 472 4 = true := by
      decide +kernel
  have wordWindow_476_4 : checkWordWindow 476 4 = true := by
      decide +kernel
  have wordWindow_480_4 : checkWordWindow 480 4 = true := by
      decide +kernel
  exact ⟨wordWindow_0_4, wordWindow_4_4, wordWindow_8_4, wordWindow_12_4, wordWindow_16_4, wordWindow_20_4, wordWindow_24_4, wordWindow_28_4, wordWindow_32_4, wordWindow_36_4, wordWindow_40_4, wordWindow_44_4, wordWindow_48_4, wordWindow_52_4, wordWindow_56_4, wordWindow_60_4, wordWindow_64_4, wordWindow_68_4, wordWindow_72_4, wordWindow_76_4, wordWindow_80_4, wordWindow_84_4, wordWindow_88_4, wordWindow_92_4, wordWindow_96_4, wordWindow_100_4, wordWindow_104_4, wordWindow_108_4, wordWindow_112_4, wordWindow_116_4, wordWindow_120_4, wordWindow_124_4, wordWindow_128_4, wordWindow_132_4, wordWindow_136_4, wordWindow_140_4, wordWindow_144_4, wordWindow_148_4, wordWindow_152_4, wordWindow_156_4, wordWindow_160_4, wordWindow_164_4, wordWindow_168_4, wordWindow_172_4, wordWindow_176_4, wordWindow_180_4, wordWindow_184_4, wordWindow_188_4, wordWindow_192_4, wordWindow_196_4, wordWindow_200_4, wordWindow_204_4, wordWindow_208_4, wordWindow_212_4, wordWindow_216_4, wordWindow_220_4, wordWindow_224_4, wordWindow_228_4, wordWindow_232_4, wordWindow_236_4, wordWindow_240_4, wordWindow_244_4, wordWindow_248_4, wordWindow_252_4, wordWindow_256_4, wordWindow_260_4, wordWindow_264_4, wordWindow_268_4, wordWindow_272_4, wordWindow_276_4, wordWindow_280_4, wordWindow_284_4, wordWindow_288_4, wordWindow_292_4, wordWindow_296_4, wordWindow_300_4, wordWindow_304_4, wordWindow_308_4, wordWindow_312_4, wordWindow_316_4, wordWindow_320_4, wordWindow_324_4, wordWindow_328_4, wordWindow_332_4, wordWindow_336_4, wordWindow_340_4, wordWindow_344_4, wordWindow_348_4, wordWindow_352_4, wordWindow_356_4, wordWindow_360_4, wordWindow_364_4, wordWindow_368_4, wordWindow_372_4, wordWindow_376_4, wordWindow_380_4, wordWindow_384_4, wordWindow_388_4, wordWindow_392_4, wordWindow_396_4, wordWindow_400_4, wordWindow_404_4, wordWindow_408_4, wordWindow_412_4, wordWindow_416_4, wordWindow_420_4, wordWindow_424_4, wordWindow_428_4, wordWindow_432_4, wordWindow_436_4, wordWindow_440_4, wordWindow_444_4, wordWindow_448_4, wordWindow_452_4, wordWindow_456_4, wordWindow_460_4, wordWindow_464_4, wordWindow_468_4, wordWindow_472_4, wordWindow_476_4, wordWindow_480_4⟩

private theorem wordWindow_0_4 : checkWordWindow 0 4 = true := seqChk15.1
private theorem wordWindow_4_4 : checkWordWindow 4 4 = true := seqChk15.2.1
private theorem wordWindow_8_4 : checkWordWindow 8 4 = true := seqChk15.2.2.1
private theorem wordWindow_12_4 : checkWordWindow 12 4 = true := seqChk15.2.2.2.1
private theorem wordWindow_16_4 : checkWordWindow 16 4 = true := seqChk15.2.2.2.2.1
private theorem wordWindow_20_4 : checkWordWindow 20 4 = true := seqChk15.2.2.2.2.2.1
private theorem wordWindow_24_4 : checkWordWindow 24 4 = true := seqChk15.2.2.2.2.2.2.1
private theorem wordWindow_28_4 : checkWordWindow 28 4 = true := seqChk15.2.2.2.2.2.2.2.1
private theorem wordWindow_32_4 : checkWordWindow 32 4 = true := seqChk15.2.2.2.2.2.2.2.2.1
private theorem wordWindow_36_4 : checkWordWindow 36 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_40_4 : checkWordWindow 40 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_44_4 : checkWordWindow 44 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_48_4 : checkWordWindow 48 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_52_4 : checkWordWindow 52 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_56_4 : checkWordWindow 56 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_60_4 : checkWordWindow 60 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_64_4 : checkWordWindow 64 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_68_4 : checkWordWindow 68 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_72_4 : checkWordWindow 72 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_76_4 : checkWordWindow 76 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_80_4 : checkWordWindow 80 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_84_4 : checkWordWindow 84 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_88_4 : checkWordWindow 88 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_92_4 : checkWordWindow 92 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_96_4 : checkWordWindow 96 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_100_4 : checkWordWindow 100 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_104_4 : checkWordWindow 104 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_108_4 : checkWordWindow 108 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_112_4 : checkWordWindow 112 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_116_4 : checkWordWindow 116 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_120_4 : checkWordWindow 120 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_124_4 : checkWordWindow 124 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_128_4 : checkWordWindow 128 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_132_4 : checkWordWindow 132 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_136_4 : checkWordWindow 136 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_140_4 : checkWordWindow 140 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_144_4 : checkWordWindow 144 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_148_4 : checkWordWindow 148 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_152_4 : checkWordWindow 152 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_156_4 : checkWordWindow 156 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_160_4 : checkWordWindow 160 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_164_4 : checkWordWindow 164 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_168_4 : checkWordWindow 168 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_172_4 : checkWordWindow 172 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_176_4 : checkWordWindow 176 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_180_4 : checkWordWindow 180 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_184_4 : checkWordWindow 184 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_188_4 : checkWordWindow 188 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_192_4 : checkWordWindow 192 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_196_4 : checkWordWindow 196 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_200_4 : checkWordWindow 200 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_204_4 : checkWordWindow 204 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_208_4 : checkWordWindow 208 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_212_4 : checkWordWindow 212 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_216_4 : checkWordWindow 216 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_220_4 : checkWordWindow 220 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_224_4 : checkWordWindow 224 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_228_4 : checkWordWindow 228 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_232_4 : checkWordWindow 232 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_236_4 : checkWordWindow 236 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_240_4 : checkWordWindow 240 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_244_4 : checkWordWindow 244 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_248_4 : checkWordWindow 248 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_252_4 : checkWordWindow 252 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_256_4 : checkWordWindow 256 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_260_4 : checkWordWindow 260 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_264_4 : checkWordWindow 264 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_268_4 : checkWordWindow 268 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_272_4 : checkWordWindow 272 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_276_4 : checkWordWindow 276 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_280_4 : checkWordWindow 280 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_284_4 : checkWordWindow 284 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_288_4 : checkWordWindow 288 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_292_4 : checkWordWindow 292 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_296_4 : checkWordWindow 296 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_300_4 : checkWordWindow 300 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_304_4 : checkWordWindow 304 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_308_4 : checkWordWindow 308 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_312_4 : checkWordWindow 312 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_316_4 : checkWordWindow 316 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_320_4 : checkWordWindow 320 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_324_4 : checkWordWindow 324 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_328_4 : checkWordWindow 328 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_332_4 : checkWordWindow 332 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_336_4 : checkWordWindow 336 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_340_4 : checkWordWindow 340 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_344_4 : checkWordWindow 344 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_348_4 : checkWordWindow 348 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_352_4 : checkWordWindow 352 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_356_4 : checkWordWindow 356 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_360_4 : checkWordWindow 360 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_364_4 : checkWordWindow 364 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_368_4 : checkWordWindow 368 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_372_4 : checkWordWindow 372 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_376_4 : checkWordWindow 376 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_380_4 : checkWordWindow 380 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_384_4 : checkWordWindow 384 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_388_4 : checkWordWindow 388 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_392_4 : checkWordWindow 392 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_396_4 : checkWordWindow 396 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_400_4 : checkWordWindow 400 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_404_4 : checkWordWindow 404 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_408_4 : checkWordWindow 408 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_412_4 : checkWordWindow 412 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_416_4 : checkWordWindow 416 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_420_4 : checkWordWindow 420 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_424_4 : checkWordWindow 424 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_428_4 : checkWordWindow 428 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_432_4 : checkWordWindow 432 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_436_4 : checkWordWindow 436 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_440_4 : checkWordWindow 440 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_444_4 : checkWordWindow 444 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_448_4 : checkWordWindow 448 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_452_4 : checkWordWindow 452 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_456_4 : checkWordWindow 456 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_460_4 : checkWordWindow 460 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_464_4 : checkWordWindow 464 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_468_4 : checkWordWindow 468 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_472_4 : checkWordWindow 472 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_476_4 : checkWordWindow 476 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_480_4 : checkWordWindow 480 4 = true := seqChk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk16 :
    (checkWordWindow 484 4 = true) ∧
    (checkWordWindow 488 4 = true) ∧
    (checkWordWindow 492 4 = true) ∧
    (checkWordWindow 496 4 = true) ∧
    (checkWordWindow 500 4 = true) ∧
    (checkWordWindow 504 4 = true) ∧
    (checkWordWindow 508 4 = true) ∧
    (checkWordWindow 512 4 = true) ∧
    (checkWordWindow 516 4 = true) ∧
    (checkWordWindow 520 4 = true) ∧
    (checkWordWindow 524 4 = true) ∧
    (checkWordWindow 528 4 = true) ∧
    (checkWordWindow 532 4 = true) ∧
    (checkWordWindow 536 4 = true) ∧
    (checkWordWindow 540 4 = true) ∧
    (checkWordWindow 544 4 = true) ∧
    (checkWordWindow 548 4 = true) ∧
    (checkWordWindow 552 4 = true) ∧
    (checkWordWindow 556 4 = true) ∧
    (checkWordWindow 560 4 = true) ∧
    (checkWordWindow 564 4 = true) ∧
    (checkWordWindow 568 4 = true) ∧
    (checkWordWindow 572 4 = true) ∧
    (checkWordWindow 576 4 = true) ∧
    (checkWordWindow 580 4 = true) ∧
    (checkWordWindow 584 4 = true) ∧
    (checkWordWindow 588 4 = true) ∧
    (checkWordWindow 592 4 = true) ∧
    (checkWordWindow 596 4 = true) ∧
    (checkWordWindow 600 4 = true) ∧
    (checkWordWindow 604 4 = true) ∧
    (checkWordWindow 608 4 = true) ∧
    (checkWordWindow 612 4 = true) ∧
    (checkWordWindow 616 4 = true) ∧
    (checkWordWindow 620 4 = true) ∧
    (checkWordWindow 624 4 = true) ∧
    (checkWordWindow 628 4 = true) ∧
    (checkWordWindow 632 4 = true) ∧
    (checkWordWindow 636 4 = true) ∧
    (checkWordWindow 640 4 = true) ∧
    (checkWordWindow 644 4 = true) ∧
    (checkWordWindow 648 4 = true) ∧
    (checkWordWindow 652 4 = true) ∧
    (checkWordWindow 656 4 = true) ∧
    (checkWordWindow 660 4 = true) ∧
    (checkWordWindow 664 4 = true) ∧
    (checkWordWindow 668 4 = true) ∧
    (checkWordWindow 672 4 = true) ∧
    (checkWordWindow 676 4 = true) ∧
    (checkWordWindow 680 4 = true) ∧
    (checkWordWindow 684 4 = true) ∧
    (checkWordWindow 688 4 = true) ∧
    (checkWordWindow 692 4 = true) ∧
    (checkWordWindow 696 4 = true) ∧
    (checkWordWindow 700 4 = true) ∧
    (checkWordWindow 704 4 = true) ∧
    (checkWordWindow 708 4 = true) ∧
    (checkWordWindow 712 4 = true) ∧
    (checkWordWindow 716 4 = true) ∧
    (checkWordWindow 720 4 = true) ∧
    (checkWordWindow 724 4 = true) ∧
    (checkWordWindow 728 4 = true) ∧
    (checkWordWindow 732 4 = true) ∧
    (checkWordWindow 736 4 = true) ∧
    (checkWordWindow 740 4 = true) ∧
    (checkWordWindow 744 4 = true) ∧
    (checkWordWindow 748 4 = true) ∧
    (checkWordWindow 752 4 = true) ∧
    (checkWordWindow 756 4 = true) ∧
    (checkWordWindow 760 4 = true) ∧
    (checkWordWindow 764 4 = true) ∧
    (checkWordWindow 768 4 = true) ∧
    (checkWordWindow 772 4 = true) ∧
    (checkWordWindow 776 4 = true) ∧
    (checkWordWindow 780 4 = true) ∧
    (checkWordWindow 784 4 = true) ∧
    (checkWordWindow 788 4 = true) ∧
    (checkWordWindow 792 4 = true) ∧
    (checkWordWindow 796 4 = true) ∧
    (checkWordWindow 800 4 = true) ∧
    (checkWordWindow 804 4 = true) ∧
    (checkWordWindow 808 4 = true) ∧
    (checkWordWindow 812 4 = true) ∧
    (checkWordWindow 816 4 = true) ∧
    (checkWordWindow 820 4 = true) ∧
    (checkWordWindow 824 4 = true) ∧
    (checkWordWindow 828 4 = true) ∧
    (checkWordWindow 832 4 = true) ∧
    (checkWordWindow 836 4 = true) ∧
    (checkWordWindow 840 4 = true) ∧
    (checkWordWindow 844 4 = true) ∧
    (checkWordWindow 848 4 = true) ∧
    (checkWordWindow 852 4 = true) ∧
    (checkWordWindow 856 4 = true) ∧
    (checkWordWindow 860 4 = true) ∧
    (checkWordWindow 864 4 = true) ∧
    (checkWordWindow 868 4 = true) ∧
    (checkWordWindow 872 4 = true) ∧
    (checkWordWindow 876 4 = true) ∧
    (checkWordWindow 880 4 = true) ∧
    (checkWordWindow 884 4 = true) ∧
    (checkWordWindow 888 4 = true) ∧
    (checkWordWindow 892 4 = true) ∧
    (checkWordWindow 896 4 = true) ∧
    (checkWordWindow 900 4 = true) ∧
    (checkWordWindow 904 4 = true) ∧
    (checkWordWindow 908 4 = true) ∧
    (checkWordWindow 912 4 = true) ∧
    (checkWordWindow 916 4 = true) ∧
    (checkWordWindow 920 4 = true) ∧
    (modeSeeds.length = 10) ∧
    (checkSeedWindow 0 1 = true) ∧
    (checkSeedWindow 1 1 = true) ∧
    (checkSeedWindow 2 1 = true) ∧
    (checkSeedWindow 3 1 = true) ∧
    (checkSeedWindow 4 1 = true) ∧
    (checkSeedWindow 5 1 = true) ∧
    (checkSeedWindow 6 1 = true) ∧
    (checkSeedWindow 7 1 = true) ∧
    (checkSeedWindow 8 1 = true) ∧
    (checkSeedWindow 9 1 = true) := by
  have wordWindow_484_4 : checkWordWindow 484 4 = true := by
      decide +kernel
  have wordWindow_488_4 : checkWordWindow 488 4 = true := by
      decide +kernel
  have wordWindow_492_4 : checkWordWindow 492 4 = true := by
      decide +kernel
  have wordWindow_496_4 : checkWordWindow 496 4 = true := by
      decide +kernel
  have wordWindow_500_4 : checkWordWindow 500 4 = true := by
      decide +kernel
  have wordWindow_504_4 : checkWordWindow 504 4 = true := by
      decide +kernel
  have wordWindow_508_4 : checkWordWindow 508 4 = true := by
      decide +kernel
  have wordWindow_512_4 : checkWordWindow 512 4 = true := by
      decide +kernel
  have wordWindow_516_4 : checkWordWindow 516 4 = true := by
      decide +kernel
  have wordWindow_520_4 : checkWordWindow 520 4 = true := by
      decide +kernel
  have wordWindow_524_4 : checkWordWindow 524 4 = true := by
      decide +kernel
  have wordWindow_528_4 : checkWordWindow 528 4 = true := by
      decide +kernel
  have wordWindow_532_4 : checkWordWindow 532 4 = true := by
      decide +kernel
  have wordWindow_536_4 : checkWordWindow 536 4 = true := by
      decide +kernel
  have wordWindow_540_4 : checkWordWindow 540 4 = true := by
      decide +kernel
  have wordWindow_544_4 : checkWordWindow 544 4 = true := by
      decide +kernel
  have wordWindow_548_4 : checkWordWindow 548 4 = true := by
      decide +kernel
  have wordWindow_552_4 : checkWordWindow 552 4 = true := by
      decide +kernel
  have wordWindow_556_4 : checkWordWindow 556 4 = true := by
      decide +kernel
  have wordWindow_560_4 : checkWordWindow 560 4 = true := by
      decide +kernel
  have wordWindow_564_4 : checkWordWindow 564 4 = true := by
      decide +kernel
  have wordWindow_568_4 : checkWordWindow 568 4 = true := by
      decide +kernel
  have wordWindow_572_4 : checkWordWindow 572 4 = true := by
      decide +kernel
  have wordWindow_576_4 : checkWordWindow 576 4 = true := by
      decide +kernel
  have wordWindow_580_4 : checkWordWindow 580 4 = true := by
      decide +kernel
  have wordWindow_584_4 : checkWordWindow 584 4 = true := by
      decide +kernel
  have wordWindow_588_4 : checkWordWindow 588 4 = true := by
      decide +kernel
  have wordWindow_592_4 : checkWordWindow 592 4 = true := by
      decide +kernel
  have wordWindow_596_4 : checkWordWindow 596 4 = true := by
      decide +kernel
  have wordWindow_600_4 : checkWordWindow 600 4 = true := by
      decide +kernel
  have wordWindow_604_4 : checkWordWindow 604 4 = true := by
      decide +kernel
  have wordWindow_608_4 : checkWordWindow 608 4 = true := by
      decide +kernel
  have wordWindow_612_4 : checkWordWindow 612 4 = true := by
      decide +kernel
  have wordWindow_616_4 : checkWordWindow 616 4 = true := by
      decide +kernel
  have wordWindow_620_4 : checkWordWindow 620 4 = true := by
      decide +kernel
  have wordWindow_624_4 : checkWordWindow 624 4 = true := by
      decide +kernel
  have wordWindow_628_4 : checkWordWindow 628 4 = true := by
      decide +kernel
  have wordWindow_632_4 : checkWordWindow 632 4 = true := by
      decide +kernel
  have wordWindow_636_4 : checkWordWindow 636 4 = true := by
      decide +kernel
  have wordWindow_640_4 : checkWordWindow 640 4 = true := by
      decide +kernel
  have wordWindow_644_4 : checkWordWindow 644 4 = true := by
      decide +kernel
  have wordWindow_648_4 : checkWordWindow 648 4 = true := by
      decide +kernel
  have wordWindow_652_4 : checkWordWindow 652 4 = true := by
      decide +kernel
  have wordWindow_656_4 : checkWordWindow 656 4 = true := by
      decide +kernel
  have wordWindow_660_4 : checkWordWindow 660 4 = true := by
      decide +kernel
  have wordWindow_664_4 : checkWordWindow 664 4 = true := by
      decide +kernel
  have wordWindow_668_4 : checkWordWindow 668 4 = true := by
      decide +kernel
  have wordWindow_672_4 : checkWordWindow 672 4 = true := by
      decide +kernel
  have wordWindow_676_4 : checkWordWindow 676 4 = true := by
      decide +kernel
  have wordWindow_680_4 : checkWordWindow 680 4 = true := by
      decide +kernel
  have wordWindow_684_4 : checkWordWindow 684 4 = true := by
      decide +kernel
  have wordWindow_688_4 : checkWordWindow 688 4 = true := by
      decide +kernel
  have wordWindow_692_4 : checkWordWindow 692 4 = true := by
      decide +kernel
  have wordWindow_696_4 : checkWordWindow 696 4 = true := by
      decide +kernel
  have wordWindow_700_4 : checkWordWindow 700 4 = true := by
      decide +kernel
  have wordWindow_704_4 : checkWordWindow 704 4 = true := by
      decide +kernel
  have wordWindow_708_4 : checkWordWindow 708 4 = true := by
      decide +kernel
  have wordWindow_712_4 : checkWordWindow 712 4 = true := by
      decide +kernel
  have wordWindow_716_4 : checkWordWindow 716 4 = true := by
      decide +kernel
  have wordWindow_720_4 : checkWordWindow 720 4 = true := by
      decide +kernel
  have wordWindow_724_4 : checkWordWindow 724 4 = true := by
      decide +kernel
  have wordWindow_728_4 : checkWordWindow 728 4 = true := by
      decide +kernel
  have wordWindow_732_4 : checkWordWindow 732 4 = true := by
      decide +kernel
  have wordWindow_736_4 : checkWordWindow 736 4 = true := by
      decide +kernel
  have wordWindow_740_4 : checkWordWindow 740 4 = true := by
      decide +kernel
  have wordWindow_744_4 : checkWordWindow 744 4 = true := by
      decide +kernel
  have wordWindow_748_4 : checkWordWindow 748 4 = true := by
      decide +kernel
  have wordWindow_752_4 : checkWordWindow 752 4 = true := by
      decide +kernel
  have wordWindow_756_4 : checkWordWindow 756 4 = true := by
      decide +kernel
  have wordWindow_760_4 : checkWordWindow 760 4 = true := by
      decide +kernel
  have wordWindow_764_4 : checkWordWindow 764 4 = true := by
      decide +kernel
  have wordWindow_768_4 : checkWordWindow 768 4 = true := by
      decide +kernel
  have wordWindow_772_4 : checkWordWindow 772 4 = true := by
      decide +kernel
  have wordWindow_776_4 : checkWordWindow 776 4 = true := by
      decide +kernel
  have wordWindow_780_4 : checkWordWindow 780 4 = true := by
      decide +kernel
  have wordWindow_784_4 : checkWordWindow 784 4 = true := by
      decide +kernel
  have wordWindow_788_4 : checkWordWindow 788 4 = true := by
      decide +kernel
  have wordWindow_792_4 : checkWordWindow 792 4 = true := by
      decide +kernel
  have wordWindow_796_4 : checkWordWindow 796 4 = true := by
      decide +kernel
  have wordWindow_800_4 : checkWordWindow 800 4 = true := by
      decide +kernel
  have wordWindow_804_4 : checkWordWindow 804 4 = true := by
      decide +kernel
  have wordWindow_808_4 : checkWordWindow 808 4 = true := by
      decide +kernel
  have wordWindow_812_4 : checkWordWindow 812 4 = true := by
      decide +kernel
  have wordWindow_816_4 : checkWordWindow 816 4 = true := by
      decide +kernel
  have wordWindow_820_4 : checkWordWindow 820 4 = true := by
      decide +kernel
  have wordWindow_824_4 : checkWordWindow 824 4 = true := by
      decide +kernel
  have wordWindow_828_4 : checkWordWindow 828 4 = true := by
      decide +kernel
  have wordWindow_832_4 : checkWordWindow 832 4 = true := by
      decide +kernel
  have wordWindow_836_4 : checkWordWindow 836 4 = true := by
      decide +kernel
  have wordWindow_840_4 : checkWordWindow 840 4 = true := by
      decide +kernel
  have wordWindow_844_4 : checkWordWindow 844 4 = true := by
      decide +kernel
  have wordWindow_848_4 : checkWordWindow 848 4 = true := by
      decide +kernel
  have wordWindow_852_4 : checkWordWindow 852 4 = true := by
      decide +kernel
  have wordWindow_856_4 : checkWordWindow 856 4 = true := by
      decide +kernel
  have wordWindow_860_4 : checkWordWindow 860 4 = true := by
      decide +kernel
  have wordWindow_864_4 : checkWordWindow 864 4 = true := by
      decide +kernel
  have wordWindow_868_4 : checkWordWindow 868 4 = true := by
      decide +kernel
  have wordWindow_872_4 : checkWordWindow 872 4 = true := by
      decide +kernel
  have wordWindow_876_4 : checkWordWindow 876 4 = true := by
      decide +kernel
  have wordWindow_880_4 : checkWordWindow 880 4 = true := by
      decide +kernel
  have wordWindow_884_4 : checkWordWindow 884 4 = true := by
      decide +kernel
  have wordWindow_888_4 : checkWordWindow 888 4 = true := by
      decide +kernel
  have wordWindow_892_4 : checkWordWindow 892 4 = true := by
      decide +kernel
  have wordWindow_896_4 : checkWordWindow 896 4 = true := by
      decide +kernel
  have wordWindow_900_4 : checkWordWindow 900 4 = true := by
      decide +kernel
  have wordWindow_904_4 : checkWordWindow 904 4 = true := by
      decide +kernel
  have wordWindow_908_4 : checkWordWindow 908 4 = true := by
      decide +kernel
  have wordWindow_912_4 : checkWordWindow 912 4 = true := by
      decide +kernel
  have wordWindow_916_4 : checkWordWindow 916 4 = true := by
      decide +kernel
  have wordWindow_920_4 : checkWordWindow 920 4 = true := by
      decide +kernel
  have modeSeeds_length : modeSeeds.length = 10 := by decide +kernel
  have wordWindow_0_1 : checkSeedWindow 0 1 = true := by
      decide +kernel
  have wordWindow_1_1 : checkSeedWindow 1 1 = true := by
      decide +kernel
  have wordWindow_2_1 : checkSeedWindow 2 1 = true := by
      decide +kernel
  have wordWindow_3_1 : checkSeedWindow 3 1 = true := by
      decide +kernel
  have wordWindow_4_1 : checkSeedWindow 4 1 = true := by
      decide +kernel
  have wordWindow_5_1 : checkSeedWindow 5 1 = true := by
      decide +kernel
  have wordWindow_6_1 : checkSeedWindow 6 1 = true := by
      decide +kernel
  have wordWindow_7_1 : checkSeedWindow 7 1 = true := by
      decide +kernel
  have wordWindow_8_1 : checkSeedWindow 8 1 = true := by
      decide +kernel
  have wordWindow_9_1 : checkSeedWindow 9 1 = true := by
      decide +kernel
  exact ⟨wordWindow_484_4, wordWindow_488_4, wordWindow_492_4, wordWindow_496_4, wordWindow_500_4, wordWindow_504_4, wordWindow_508_4, wordWindow_512_4, wordWindow_516_4, wordWindow_520_4, wordWindow_524_4, wordWindow_528_4, wordWindow_532_4, wordWindow_536_4, wordWindow_540_4, wordWindow_544_4, wordWindow_548_4, wordWindow_552_4, wordWindow_556_4, wordWindow_560_4, wordWindow_564_4, wordWindow_568_4, wordWindow_572_4, wordWindow_576_4, wordWindow_580_4, wordWindow_584_4, wordWindow_588_4, wordWindow_592_4, wordWindow_596_4, wordWindow_600_4, wordWindow_604_4, wordWindow_608_4, wordWindow_612_4, wordWindow_616_4, wordWindow_620_4, wordWindow_624_4, wordWindow_628_4, wordWindow_632_4, wordWindow_636_4, wordWindow_640_4, wordWindow_644_4, wordWindow_648_4, wordWindow_652_4, wordWindow_656_4, wordWindow_660_4, wordWindow_664_4, wordWindow_668_4, wordWindow_672_4, wordWindow_676_4, wordWindow_680_4, wordWindow_684_4, wordWindow_688_4, wordWindow_692_4, wordWindow_696_4, wordWindow_700_4, wordWindow_704_4, wordWindow_708_4, wordWindow_712_4, wordWindow_716_4, wordWindow_720_4, wordWindow_724_4, wordWindow_728_4, wordWindow_732_4, wordWindow_736_4, wordWindow_740_4, wordWindow_744_4, wordWindow_748_4, wordWindow_752_4, wordWindow_756_4, wordWindow_760_4, wordWindow_764_4, wordWindow_768_4, wordWindow_772_4, wordWindow_776_4, wordWindow_780_4, wordWindow_784_4, wordWindow_788_4, wordWindow_792_4, wordWindow_796_4, wordWindow_800_4, wordWindow_804_4, wordWindow_808_4, wordWindow_812_4, wordWindow_816_4, wordWindow_820_4, wordWindow_824_4, wordWindow_828_4, wordWindow_832_4, wordWindow_836_4, wordWindow_840_4, wordWindow_844_4, wordWindow_848_4, wordWindow_852_4, wordWindow_856_4, wordWindow_860_4, wordWindow_864_4, wordWindow_868_4, wordWindow_872_4, wordWindow_876_4, wordWindow_880_4, wordWindow_884_4, wordWindow_888_4, wordWindow_892_4, wordWindow_896_4, wordWindow_900_4, wordWindow_904_4, wordWindow_908_4, wordWindow_912_4, wordWindow_916_4, wordWindow_920_4, modeSeeds_length, wordWindow_0_1, wordWindow_1_1, wordWindow_2_1, wordWindow_3_1, wordWindow_4_1, wordWindow_5_1, wordWindow_6_1, wordWindow_7_1, wordWindow_8_1, wordWindow_9_1⟩

private theorem wordWindow_484_4 : checkWordWindow 484 4 = true := seqChk16.1
private theorem wordWindow_488_4 : checkWordWindow 488 4 = true := seqChk16.2.1
private theorem wordWindow_492_4 : checkWordWindow 492 4 = true := seqChk16.2.2.1
private theorem wordWindow_496_4 : checkWordWindow 496 4 = true := seqChk16.2.2.2.1
private theorem wordWindow_500_4 : checkWordWindow 500 4 = true := seqChk16.2.2.2.2.1
private theorem wordWindow_504_4 : checkWordWindow 504 4 = true := seqChk16.2.2.2.2.2.1
private theorem wordWindow_508_4 : checkWordWindow 508 4 = true := seqChk16.2.2.2.2.2.2.1
private theorem wordWindow_512_4 : checkWordWindow 512 4 = true := seqChk16.2.2.2.2.2.2.2.1
private theorem wordWindow_516_4 : checkWordWindow 516 4 = true := seqChk16.2.2.2.2.2.2.2.2.1
private theorem wordWindow_520_4 : checkWordWindow 520 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_524_4 : checkWordWindow 524 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_528_4 : checkWordWindow 528 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_532_4 : checkWordWindow 532 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_536_4 : checkWordWindow 536 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_540_4 : checkWordWindow 540 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_544_4 : checkWordWindow 544 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_548_4 : checkWordWindow 548 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_552_4 : checkWordWindow 552 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_556_4 : checkWordWindow 556 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_560_4 : checkWordWindow 560 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_564_4 : checkWordWindow 564 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_568_4 : checkWordWindow 568 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_572_4 : checkWordWindow 572 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_576_4 : checkWordWindow 576 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_580_4 : checkWordWindow 580 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_584_4 : checkWordWindow 584 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_588_4 : checkWordWindow 588 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_592_4 : checkWordWindow 592 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_596_4 : checkWordWindow 596 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_600_4 : checkWordWindow 600 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_604_4 : checkWordWindow 604 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_608_4 : checkWordWindow 608 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_612_4 : checkWordWindow 612 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_616_4 : checkWordWindow 616 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_620_4 : checkWordWindow 620 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_624_4 : checkWordWindow 624 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_628_4 : checkWordWindow 628 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_632_4 : checkWordWindow 632 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_636_4 : checkWordWindow 636 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_640_4 : checkWordWindow 640 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_644_4 : checkWordWindow 644 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_648_4 : checkWordWindow 648 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_652_4 : checkWordWindow 652 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_656_4 : checkWordWindow 656 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_660_4 : checkWordWindow 660 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_664_4 : checkWordWindow 664 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_668_4 : checkWordWindow 668 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_672_4 : checkWordWindow 672 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_676_4 : checkWordWindow 676 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_680_4 : checkWordWindow 680 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_684_4 : checkWordWindow 684 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_688_4 : checkWordWindow 688 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_692_4 : checkWordWindow 692 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_696_4 : checkWordWindow 696 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_700_4 : checkWordWindow 700 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_704_4 : checkWordWindow 704 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_708_4 : checkWordWindow 708 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_712_4 : checkWordWindow 712 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_716_4 : checkWordWindow 716 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_720_4 : checkWordWindow 720 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_724_4 : checkWordWindow 724 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_728_4 : checkWordWindow 728 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_732_4 : checkWordWindow 732 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_736_4 : checkWordWindow 736 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_740_4 : checkWordWindow 740 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_744_4 : checkWordWindow 744 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_748_4 : checkWordWindow 748 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_752_4 : checkWordWindow 752 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_756_4 : checkWordWindow 756 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_760_4 : checkWordWindow 760 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_764_4 : checkWordWindow 764 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_768_4 : checkWordWindow 768 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_772_4 : checkWordWindow 772 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_776_4 : checkWordWindow 776 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_780_4 : checkWordWindow 780 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_784_4 : checkWordWindow 784 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_788_4 : checkWordWindow 788 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_792_4 : checkWordWindow 792 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_796_4 : checkWordWindow 796 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_800_4 : checkWordWindow 800 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_804_4 : checkWordWindow 804 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_808_4 : checkWordWindow 808 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_812_4 : checkWordWindow 812 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_816_4 : checkWordWindow 816 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_820_4 : checkWordWindow 820 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_824_4 : checkWordWindow 824 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_828_4 : checkWordWindow 828 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_832_4 : checkWordWindow 832 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_836_4 : checkWordWindow 836 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_840_4 : checkWordWindow 840 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_844_4 : checkWordWindow 844 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_848_4 : checkWordWindow 848 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_852_4 : checkWordWindow 852 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_856_4 : checkWordWindow 856 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_860_4 : checkWordWindow 860 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_864_4 : checkWordWindow 864 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_868_4 : checkWordWindow 868 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_872_4 : checkWordWindow 872 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_876_4 : checkWordWindow 876 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_880_4 : checkWordWindow 880 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_884_4 : checkWordWindow 884 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_888_4 : checkWordWindow 888 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_892_4 : checkWordWindow 892 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_896_4 : checkWordWindow 896 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_900_4 : checkWordWindow 900 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_904_4 : checkWordWindow 904 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_908_4 : checkWordWindow 908 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_912_4 : checkWordWindow 912 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_916_4 : checkWordWindow 916 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_920_4 : checkWordWindow 920 4 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem modeSeeds_length : modeSeeds.length = 10 := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_0_1 : checkSeedWindow 0 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_1_1 : checkSeedWindow 1 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_2_1 : checkSeedWindow 2 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_3_1 : checkSeedWindow 3 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_4_1 : checkSeedWindow 4 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_5_1 : checkSeedWindow 5 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_6_1 : checkSeedWindow 6 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_7_1 : checkSeedWindow 7 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_8_1 : checkSeedWindow 8 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem wordWindow_9_1 : checkSeedWindow 9 1 = true := seqChk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem wordWindow_0_8 : checkWordWindow 0 8 = true :=
  appendWindows (start := 0) (a := 4) (b := 4) wordWindow_0_4 wordWindow_4_4

private theorem wordWindow_8_8 : checkWordWindow 8 8 = true :=
  appendWindows (start := 8) (a := 4) (b := 4) wordWindow_8_4 wordWindow_12_4

private theorem wordWindow_0_16 : checkWordWindow 0 16 = true :=
  appendWindows (start := 0) (a := 8) (b := 8) wordWindow_0_8 wordWindow_8_8

private theorem wordWindow_16_8 : checkWordWindow 16 8 = true :=
  appendWindows (start := 16) (a := 4) (b := 4) wordWindow_16_4 wordWindow_20_4

private theorem wordWindow_24_8 : checkWordWindow 24 8 = true :=
  appendWindows (start := 24) (a := 4) (b := 4) wordWindow_24_4 wordWindow_28_4

private theorem wordWindow_16_16 : checkWordWindow 16 16 = true :=
  appendWindows (start := 16) (a := 8) (b := 8) wordWindow_16_8 wordWindow_24_8

private theorem wordWindow_0_32 : checkWordWindow 0 32 = true :=
  appendWindows (start := 0) (a := 16) (b := 16) wordWindow_0_16 wordWindow_16_16

private theorem wordWindow_32_8 : checkWordWindow 32 8 = true :=
  appendWindows (start := 32) (a := 4) (b := 4) wordWindow_32_4 wordWindow_36_4

private theorem wordWindow_40_8 : checkWordWindow 40 8 = true :=
  appendWindows (start := 40) (a := 4) (b := 4) wordWindow_40_4 wordWindow_44_4

private theorem wordWindow_32_16 : checkWordWindow 32 16 = true :=
  appendWindows (start := 32) (a := 8) (b := 8) wordWindow_32_8 wordWindow_40_8

private theorem wordWindow_48_8 : checkWordWindow 48 8 = true :=
  appendWindows (start := 48) (a := 4) (b := 4) wordWindow_48_4 wordWindow_52_4

private theorem wordWindow_48_12 : checkWordWindow 48 12 = true :=
  appendWindows (start := 48) (a := 8) (b := 4) wordWindow_48_8 wordWindow_56_4

private theorem wordWindow_32_28 : checkWordWindow 32 28 = true :=
  appendWindows (start := 32) (a := 16) (b := 12) wordWindow_32_16 wordWindow_48_12

private theorem wordWindow_0_60 : checkWordWindow 0 60 = true :=
  appendWindows (start := 0) (a := 32) (b := 28) wordWindow_0_32 wordWindow_32_28

private theorem wordWindow_60_8 : checkWordWindow 60 8 = true :=
  appendWindows (start := 60) (a := 4) (b := 4) wordWindow_60_4 wordWindow_64_4

private theorem wordWindow_68_8 : checkWordWindow 68 8 = true :=
  appendWindows (start := 68) (a := 4) (b := 4) wordWindow_68_4 wordWindow_72_4

private theorem wordWindow_60_16 : checkWordWindow 60 16 = true :=
  appendWindows (start := 60) (a := 8) (b := 8) wordWindow_60_8 wordWindow_68_8

private theorem wordWindow_76_8 : checkWordWindow 76 8 = true :=
  appendWindows (start := 76) (a := 4) (b := 4) wordWindow_76_4 wordWindow_80_4

private theorem wordWindow_76_12 : checkWordWindow 76 12 = true :=
  appendWindows (start := 76) (a := 8) (b := 4) wordWindow_76_8 wordWindow_84_4

private theorem wordWindow_60_28 : checkWordWindow 60 28 = true :=
  appendWindows (start := 60) (a := 16) (b := 12) wordWindow_60_16 wordWindow_76_12

private theorem wordWindow_88_8 : checkWordWindow 88 8 = true :=
  appendWindows (start := 88) (a := 4) (b := 4) wordWindow_88_4 wordWindow_92_4

private theorem wordWindow_96_8 : checkWordWindow 96 8 = true :=
  appendWindows (start := 96) (a := 4) (b := 4) wordWindow_96_4 wordWindow_100_4

private theorem wordWindow_88_16 : checkWordWindow 88 16 = true :=
  appendWindows (start := 88) (a := 8) (b := 8) wordWindow_88_8 wordWindow_96_8

private theorem wordWindow_104_8 : checkWordWindow 104 8 = true :=
  appendWindows (start := 104) (a := 4) (b := 4) wordWindow_104_4 wordWindow_108_4

private theorem wordWindow_104_12 : checkWordWindow 104 12 = true :=
  appendWindows (start := 104) (a := 8) (b := 4) wordWindow_104_8 wordWindow_112_4

private theorem wordWindow_88_28 : checkWordWindow 88 28 = true :=
  appendWindows (start := 88) (a := 16) (b := 12) wordWindow_88_16 wordWindow_104_12

private theorem wordWindow_60_56 : checkWordWindow 60 56 = true :=
  appendWindows (start := 60) (a := 28) (b := 28) wordWindow_60_28 wordWindow_88_28

private theorem wordWindow_0_116 : checkWordWindow 0 116 = true :=
  appendWindows (start := 0) (a := 60) (b := 56) wordWindow_0_60 wordWindow_60_56

private theorem wordWindow_116_8 : checkWordWindow 116 8 = true :=
  appendWindows (start := 116) (a := 4) (b := 4) wordWindow_116_4 wordWindow_120_4

private theorem wordWindow_124_8 : checkWordWindow 124 8 = true :=
  appendWindows (start := 124) (a := 4) (b := 4) wordWindow_124_4 wordWindow_128_4

private theorem wordWindow_116_16 : checkWordWindow 116 16 = true :=
  appendWindows (start := 116) (a := 8) (b := 8) wordWindow_116_8 wordWindow_124_8

private theorem wordWindow_132_8 : checkWordWindow 132 8 = true :=
  appendWindows (start := 132) (a := 4) (b := 4) wordWindow_132_4 wordWindow_136_4

private theorem wordWindow_140_8 : checkWordWindow 140 8 = true :=
  appendWindows (start := 140) (a := 4) (b := 4) wordWindow_140_4 wordWindow_144_4

private theorem wordWindow_132_16 : checkWordWindow 132 16 = true :=
  appendWindows (start := 132) (a := 8) (b := 8) wordWindow_132_8 wordWindow_140_8

private theorem wordWindow_116_32 : checkWordWindow 116 32 = true :=
  appendWindows (start := 116) (a := 16) (b := 16) wordWindow_116_16 wordWindow_132_16

private theorem wordWindow_148_8 : checkWordWindow 148 8 = true :=
  appendWindows (start := 148) (a := 4) (b := 4) wordWindow_148_4 wordWindow_152_4

private theorem wordWindow_156_8 : checkWordWindow 156 8 = true :=
  appendWindows (start := 156) (a := 4) (b := 4) wordWindow_156_4 wordWindow_160_4

private theorem wordWindow_148_16 : checkWordWindow 148 16 = true :=
  appendWindows (start := 148) (a := 8) (b := 8) wordWindow_148_8 wordWindow_156_8

private theorem wordWindow_164_8 : checkWordWindow 164 8 = true :=
  appendWindows (start := 164) (a := 4) (b := 4) wordWindow_164_4 wordWindow_168_4

private theorem wordWindow_164_12 : checkWordWindow 164 12 = true :=
  appendWindows (start := 164) (a := 8) (b := 4) wordWindow_164_8 wordWindow_172_4

private theorem wordWindow_148_28 : checkWordWindow 148 28 = true :=
  appendWindows (start := 148) (a := 16) (b := 12) wordWindow_148_16 wordWindow_164_12

private theorem wordWindow_116_60 : checkWordWindow 116 60 = true :=
  appendWindows (start := 116) (a := 32) (b := 28) wordWindow_116_32 wordWindow_148_28

private theorem wordWindow_176_8 : checkWordWindow 176 8 = true :=
  appendWindows (start := 176) (a := 4) (b := 4) wordWindow_176_4 wordWindow_180_4

private theorem wordWindow_184_8 : checkWordWindow 184 8 = true :=
  appendWindows (start := 184) (a := 4) (b := 4) wordWindow_184_4 wordWindow_188_4

private theorem wordWindow_176_16 : checkWordWindow 176 16 = true :=
  appendWindows (start := 176) (a := 8) (b := 8) wordWindow_176_8 wordWindow_184_8

private theorem wordWindow_192_8 : checkWordWindow 192 8 = true :=
  appendWindows (start := 192) (a := 4) (b := 4) wordWindow_192_4 wordWindow_196_4

private theorem wordWindow_192_12 : checkWordWindow 192 12 = true :=
  appendWindows (start := 192) (a := 8) (b := 4) wordWindow_192_8 wordWindow_200_4

private theorem wordWindow_176_28 : checkWordWindow 176 28 = true :=
  appendWindows (start := 176) (a := 16) (b := 12) wordWindow_176_16 wordWindow_192_12

private theorem wordWindow_204_8 : checkWordWindow 204 8 = true :=
  appendWindows (start := 204) (a := 4) (b := 4) wordWindow_204_4 wordWindow_208_4

private theorem wordWindow_212_8 : checkWordWindow 212 8 = true :=
  appendWindows (start := 212) (a := 4) (b := 4) wordWindow_212_4 wordWindow_216_4

private theorem wordWindow_204_16 : checkWordWindow 204 16 = true :=
  appendWindows (start := 204) (a := 8) (b := 8) wordWindow_204_8 wordWindow_212_8

private theorem wordWindow_220_8 : checkWordWindow 220 8 = true :=
  appendWindows (start := 220) (a := 4) (b := 4) wordWindow_220_4 wordWindow_224_4

private theorem wordWindow_220_12 : checkWordWindow 220 12 = true :=
  appendWindows (start := 220) (a := 8) (b := 4) wordWindow_220_8 wordWindow_228_4

private theorem wordWindow_204_28 : checkWordWindow 204 28 = true :=
  appendWindows (start := 204) (a := 16) (b := 12) wordWindow_204_16 wordWindow_220_12

private theorem wordWindow_176_56 : checkWordWindow 176 56 = true :=
  appendWindows (start := 176) (a := 28) (b := 28) wordWindow_176_28 wordWindow_204_28

private theorem wordWindow_116_116 : checkWordWindow 116 116 = true :=
  appendWindows (start := 116) (a := 60) (b := 56) wordWindow_116_60 wordWindow_176_56

private theorem wordWindow_0_232 : checkWordWindow 0 232 = true :=
  appendWindows (start := 0) (a := 116) (b := 116) wordWindow_0_116 wordWindow_116_116

private theorem wordWindow_232_8 : checkWordWindow 232 8 = true :=
  appendWindows (start := 232) (a := 4) (b := 4) wordWindow_232_4 wordWindow_236_4

private theorem wordWindow_240_8 : checkWordWindow 240 8 = true :=
  appendWindows (start := 240) (a := 4) (b := 4) wordWindow_240_4 wordWindow_244_4

private theorem wordWindow_232_16 : checkWordWindow 232 16 = true :=
  appendWindows (start := 232) (a := 8) (b := 8) wordWindow_232_8 wordWindow_240_8

private theorem wordWindow_248_8 : checkWordWindow 248 8 = true :=
  appendWindows (start := 248) (a := 4) (b := 4) wordWindow_248_4 wordWindow_252_4

private theorem wordWindow_256_8 : checkWordWindow 256 8 = true :=
  appendWindows (start := 256) (a := 4) (b := 4) wordWindow_256_4 wordWindow_260_4

private theorem wordWindow_248_16 : checkWordWindow 248 16 = true :=
  appendWindows (start := 248) (a := 8) (b := 8) wordWindow_248_8 wordWindow_256_8

private theorem wordWindow_232_32 : checkWordWindow 232 32 = true :=
  appendWindows (start := 232) (a := 16) (b := 16) wordWindow_232_16 wordWindow_248_16

private theorem wordWindow_264_8 : checkWordWindow 264 8 = true :=
  appendWindows (start := 264) (a := 4) (b := 4) wordWindow_264_4 wordWindow_268_4

private theorem wordWindow_272_8 : checkWordWindow 272 8 = true :=
  appendWindows (start := 272) (a := 4) (b := 4) wordWindow_272_4 wordWindow_276_4

private theorem wordWindow_264_16 : checkWordWindow 264 16 = true :=
  appendWindows (start := 264) (a := 8) (b := 8) wordWindow_264_8 wordWindow_272_8

private theorem wordWindow_280_8 : checkWordWindow 280 8 = true :=
  appendWindows (start := 280) (a := 4) (b := 4) wordWindow_280_4 wordWindow_284_4

private theorem wordWindow_280_12 : checkWordWindow 280 12 = true :=
  appendWindows (start := 280) (a := 8) (b := 4) wordWindow_280_8 wordWindow_288_4

private theorem wordWindow_264_28 : checkWordWindow 264 28 = true :=
  appendWindows (start := 264) (a := 16) (b := 12) wordWindow_264_16 wordWindow_280_12

private theorem wordWindow_232_60 : checkWordWindow 232 60 = true :=
  appendWindows (start := 232) (a := 32) (b := 28) wordWindow_232_32 wordWindow_264_28

private theorem wordWindow_292_8 : checkWordWindow 292 8 = true :=
  appendWindows (start := 292) (a := 4) (b := 4) wordWindow_292_4 wordWindow_296_4

private theorem wordWindow_300_8 : checkWordWindow 300 8 = true :=
  appendWindows (start := 300) (a := 4) (b := 4) wordWindow_300_4 wordWindow_304_4

private theorem wordWindow_292_16 : checkWordWindow 292 16 = true :=
  appendWindows (start := 292) (a := 8) (b := 8) wordWindow_292_8 wordWindow_300_8

private theorem wordWindow_308_8 : checkWordWindow 308 8 = true :=
  appendWindows (start := 308) (a := 4) (b := 4) wordWindow_308_4 wordWindow_312_4

private theorem wordWindow_308_12 : checkWordWindow 308 12 = true :=
  appendWindows (start := 308) (a := 8) (b := 4) wordWindow_308_8 wordWindow_316_4

private theorem wordWindow_292_28 : checkWordWindow 292 28 = true :=
  appendWindows (start := 292) (a := 16) (b := 12) wordWindow_292_16 wordWindow_308_12

private theorem wordWindow_320_8 : checkWordWindow 320 8 = true :=
  appendWindows (start := 320) (a := 4) (b := 4) wordWindow_320_4 wordWindow_324_4

private theorem wordWindow_328_8 : checkWordWindow 328 8 = true :=
  appendWindows (start := 328) (a := 4) (b := 4) wordWindow_328_4 wordWindow_332_4

private theorem wordWindow_320_16 : checkWordWindow 320 16 = true :=
  appendWindows (start := 320) (a := 8) (b := 8) wordWindow_320_8 wordWindow_328_8

private theorem wordWindow_336_8 : checkWordWindow 336 8 = true :=
  appendWindows (start := 336) (a := 4) (b := 4) wordWindow_336_4 wordWindow_340_4

private theorem wordWindow_336_12 : checkWordWindow 336 12 = true :=
  appendWindows (start := 336) (a := 8) (b := 4) wordWindow_336_8 wordWindow_344_4

private theorem wordWindow_320_28 : checkWordWindow 320 28 = true :=
  appendWindows (start := 320) (a := 16) (b := 12) wordWindow_320_16 wordWindow_336_12

private theorem wordWindow_292_56 : checkWordWindow 292 56 = true :=
  appendWindows (start := 292) (a := 28) (b := 28) wordWindow_292_28 wordWindow_320_28

private theorem wordWindow_232_116 : checkWordWindow 232 116 = true :=
  appendWindows (start := 232) (a := 60) (b := 56) wordWindow_232_60 wordWindow_292_56

private theorem wordWindow_348_8 : checkWordWindow 348 8 = true :=
  appendWindows (start := 348) (a := 4) (b := 4) wordWindow_348_4 wordWindow_352_4

private theorem wordWindow_356_8 : checkWordWindow 356 8 = true :=
  appendWindows (start := 356) (a := 4) (b := 4) wordWindow_356_4 wordWindow_360_4

private theorem wordWindow_348_16 : checkWordWindow 348 16 = true :=
  appendWindows (start := 348) (a := 8) (b := 8) wordWindow_348_8 wordWindow_356_8

private theorem wordWindow_364_8 : checkWordWindow 364 8 = true :=
  appendWindows (start := 364) (a := 4) (b := 4) wordWindow_364_4 wordWindow_368_4

private theorem wordWindow_372_8 : checkWordWindow 372 8 = true :=
  appendWindows (start := 372) (a := 4) (b := 4) wordWindow_372_4 wordWindow_376_4

private theorem wordWindow_364_16 : checkWordWindow 364 16 = true :=
  appendWindows (start := 364) (a := 8) (b := 8) wordWindow_364_8 wordWindow_372_8

private theorem wordWindow_348_32 : checkWordWindow 348 32 = true :=
  appendWindows (start := 348) (a := 16) (b := 16) wordWindow_348_16 wordWindow_364_16

private theorem wordWindow_380_8 : checkWordWindow 380 8 = true :=
  appendWindows (start := 380) (a := 4) (b := 4) wordWindow_380_4 wordWindow_384_4

private theorem wordWindow_388_8 : checkWordWindow 388 8 = true :=
  appendWindows (start := 388) (a := 4) (b := 4) wordWindow_388_4 wordWindow_392_4

private theorem wordWindow_380_16 : checkWordWindow 380 16 = true :=
  appendWindows (start := 380) (a := 8) (b := 8) wordWindow_380_8 wordWindow_388_8

private theorem wordWindow_396_8 : checkWordWindow 396 8 = true :=
  appendWindows (start := 396) (a := 4) (b := 4) wordWindow_396_4 wordWindow_400_4

private theorem wordWindow_396_12 : checkWordWindow 396 12 = true :=
  appendWindows (start := 396) (a := 8) (b := 4) wordWindow_396_8 wordWindow_404_4

private theorem wordWindow_380_28 : checkWordWindow 380 28 = true :=
  appendWindows (start := 380) (a := 16) (b := 12) wordWindow_380_16 wordWindow_396_12

private theorem wordWindow_348_60 : checkWordWindow 348 60 = true :=
  appendWindows (start := 348) (a := 32) (b := 28) wordWindow_348_32 wordWindow_380_28

private theorem wordWindow_408_8 : checkWordWindow 408 8 = true :=
  appendWindows (start := 408) (a := 4) (b := 4) wordWindow_408_4 wordWindow_412_4

private theorem wordWindow_416_8 : checkWordWindow 416 8 = true :=
  appendWindows (start := 416) (a := 4) (b := 4) wordWindow_416_4 wordWindow_420_4

private theorem wordWindow_408_16 : checkWordWindow 408 16 = true :=
  appendWindows (start := 408) (a := 8) (b := 8) wordWindow_408_8 wordWindow_416_8

private theorem wordWindow_424_8 : checkWordWindow 424 8 = true :=
  appendWindows (start := 424) (a := 4) (b := 4) wordWindow_424_4 wordWindow_428_4

private theorem wordWindow_424_12 : checkWordWindow 424 12 = true :=
  appendWindows (start := 424) (a := 8) (b := 4) wordWindow_424_8 wordWindow_432_4

private theorem wordWindow_408_28 : checkWordWindow 408 28 = true :=
  appendWindows (start := 408) (a := 16) (b := 12) wordWindow_408_16 wordWindow_424_12

private theorem wordWindow_436_8 : checkWordWindow 436 8 = true :=
  appendWindows (start := 436) (a := 4) (b := 4) wordWindow_436_4 wordWindow_440_4

private theorem wordWindow_444_8 : checkWordWindow 444 8 = true :=
  appendWindows (start := 444) (a := 4) (b := 4) wordWindow_444_4 wordWindow_448_4

private theorem wordWindow_436_16 : checkWordWindow 436 16 = true :=
  appendWindows (start := 436) (a := 8) (b := 8) wordWindow_436_8 wordWindow_444_8

private theorem wordWindow_452_8 : checkWordWindow 452 8 = true :=
  appendWindows (start := 452) (a := 4) (b := 4) wordWindow_452_4 wordWindow_456_4

private theorem wordWindow_452_12 : checkWordWindow 452 12 = true :=
  appendWindows (start := 452) (a := 8) (b := 4) wordWindow_452_8 wordWindow_460_4

private theorem wordWindow_436_28 : checkWordWindow 436 28 = true :=
  appendWindows (start := 436) (a := 16) (b := 12) wordWindow_436_16 wordWindow_452_12

private theorem wordWindow_408_56 : checkWordWindow 408 56 = true :=
  appendWindows (start := 408) (a := 28) (b := 28) wordWindow_408_28 wordWindow_436_28

private theorem wordWindow_348_116 : checkWordWindow 348 116 = true :=
  appendWindows (start := 348) (a := 60) (b := 56) wordWindow_348_60 wordWindow_408_56

private theorem wordWindow_232_232 : checkWordWindow 232 232 = true :=
  appendWindows (start := 232) (a := 116) (b := 116) wordWindow_232_116 wordWindow_348_116

private theorem wordWindow_0_464 : checkWordWindow 0 464 = true :=
  appendWindows (start := 0) (a := 232) (b := 232) wordWindow_0_232 wordWindow_232_232

private theorem wordWindow_464_8 : checkWordWindow 464 8 = true :=
  appendWindows (start := 464) (a := 4) (b := 4) wordWindow_464_4 wordWindow_468_4

private theorem wordWindow_472_8 : checkWordWindow 472 8 = true :=
  appendWindows (start := 472) (a := 4) (b := 4) wordWindow_472_4 wordWindow_476_4

private theorem wordWindow_464_16 : checkWordWindow 464 16 = true :=
  appendWindows (start := 464) (a := 8) (b := 8) wordWindow_464_8 wordWindow_472_8

private theorem wordWindow_480_8 : checkWordWindow 480 8 = true :=
  appendWindows (start := 480) (a := 4) (b := 4) wordWindow_480_4 wordWindow_484_4

private theorem wordWindow_488_8 : checkWordWindow 488 8 = true :=
  appendWindows (start := 488) (a := 4) (b := 4) wordWindow_488_4 wordWindow_492_4

private theorem wordWindow_480_16 : checkWordWindow 480 16 = true :=
  appendWindows (start := 480) (a := 8) (b := 8) wordWindow_480_8 wordWindow_488_8

private theorem wordWindow_464_32 : checkWordWindow 464 32 = true :=
  appendWindows (start := 464) (a := 16) (b := 16) wordWindow_464_16 wordWindow_480_16

private theorem wordWindow_496_8 : checkWordWindow 496 8 = true :=
  appendWindows (start := 496) (a := 4) (b := 4) wordWindow_496_4 wordWindow_500_4

private theorem wordWindow_504_8 : checkWordWindow 504 8 = true :=
  appendWindows (start := 504) (a := 4) (b := 4) wordWindow_504_4 wordWindow_508_4

private theorem wordWindow_496_16 : checkWordWindow 496 16 = true :=
  appendWindows (start := 496) (a := 8) (b := 8) wordWindow_496_8 wordWindow_504_8

private theorem wordWindow_512_8 : checkWordWindow 512 8 = true :=
  appendWindows (start := 512) (a := 4) (b := 4) wordWindow_512_4 wordWindow_516_4

private theorem wordWindow_512_12 : checkWordWindow 512 12 = true :=
  appendWindows (start := 512) (a := 8) (b := 4) wordWindow_512_8 wordWindow_520_4

private theorem wordWindow_496_28 : checkWordWindow 496 28 = true :=
  appendWindows (start := 496) (a := 16) (b := 12) wordWindow_496_16 wordWindow_512_12

private theorem wordWindow_464_60 : checkWordWindow 464 60 = true :=
  appendWindows (start := 464) (a := 32) (b := 28) wordWindow_464_32 wordWindow_496_28

private theorem wordWindow_524_8 : checkWordWindow 524 8 = true :=
  appendWindows (start := 524) (a := 4) (b := 4) wordWindow_524_4 wordWindow_528_4

private theorem wordWindow_532_8 : checkWordWindow 532 8 = true :=
  appendWindows (start := 532) (a := 4) (b := 4) wordWindow_532_4 wordWindow_536_4

private theorem wordWindow_524_16 : checkWordWindow 524 16 = true :=
  appendWindows (start := 524) (a := 8) (b := 8) wordWindow_524_8 wordWindow_532_8

private theorem wordWindow_540_8 : checkWordWindow 540 8 = true :=
  appendWindows (start := 540) (a := 4) (b := 4) wordWindow_540_4 wordWindow_544_4

private theorem wordWindow_540_12 : checkWordWindow 540 12 = true :=
  appendWindows (start := 540) (a := 8) (b := 4) wordWindow_540_8 wordWindow_548_4

private theorem wordWindow_524_28 : checkWordWindow 524 28 = true :=
  appendWindows (start := 524) (a := 16) (b := 12) wordWindow_524_16 wordWindow_540_12

private theorem wordWindow_552_8 : checkWordWindow 552 8 = true :=
  appendWindows (start := 552) (a := 4) (b := 4) wordWindow_552_4 wordWindow_556_4

private theorem wordWindow_560_8 : checkWordWindow 560 8 = true :=
  appendWindows (start := 560) (a := 4) (b := 4) wordWindow_560_4 wordWindow_564_4

private theorem wordWindow_552_16 : checkWordWindow 552 16 = true :=
  appendWindows (start := 552) (a := 8) (b := 8) wordWindow_552_8 wordWindow_560_8

private theorem wordWindow_568_8 : checkWordWindow 568 8 = true :=
  appendWindows (start := 568) (a := 4) (b := 4) wordWindow_568_4 wordWindow_572_4

private theorem wordWindow_568_12 : checkWordWindow 568 12 = true :=
  appendWindows (start := 568) (a := 8) (b := 4) wordWindow_568_8 wordWindow_576_4

private theorem wordWindow_552_28 : checkWordWindow 552 28 = true :=
  appendWindows (start := 552) (a := 16) (b := 12) wordWindow_552_16 wordWindow_568_12

private theorem wordWindow_524_56 : checkWordWindow 524 56 = true :=
  appendWindows (start := 524) (a := 28) (b := 28) wordWindow_524_28 wordWindow_552_28

private theorem wordWindow_464_116 : checkWordWindow 464 116 = true :=
  appendWindows (start := 464) (a := 60) (b := 56) wordWindow_464_60 wordWindow_524_56

private theorem wordWindow_580_8 : checkWordWindow 580 8 = true :=
  appendWindows (start := 580) (a := 4) (b := 4) wordWindow_580_4 wordWindow_584_4

private theorem wordWindow_588_8 : checkWordWindow 588 8 = true :=
  appendWindows (start := 588) (a := 4) (b := 4) wordWindow_588_4 wordWindow_592_4

private theorem wordWindow_580_16 : checkWordWindow 580 16 = true :=
  appendWindows (start := 580) (a := 8) (b := 8) wordWindow_580_8 wordWindow_588_8

private theorem wordWindow_596_8 : checkWordWindow 596 8 = true :=
  appendWindows (start := 596) (a := 4) (b := 4) wordWindow_596_4 wordWindow_600_4

private theorem wordWindow_604_8 : checkWordWindow 604 8 = true :=
  appendWindows (start := 604) (a := 4) (b := 4) wordWindow_604_4 wordWindow_608_4

private theorem wordWindow_596_16 : checkWordWindow 596 16 = true :=
  appendWindows (start := 596) (a := 8) (b := 8) wordWindow_596_8 wordWindow_604_8

private theorem wordWindow_580_32 : checkWordWindow 580 32 = true :=
  appendWindows (start := 580) (a := 16) (b := 16) wordWindow_580_16 wordWindow_596_16

private theorem wordWindow_612_8 : checkWordWindow 612 8 = true :=
  appendWindows (start := 612) (a := 4) (b := 4) wordWindow_612_4 wordWindow_616_4

private theorem wordWindow_620_8 : checkWordWindow 620 8 = true :=
  appendWindows (start := 620) (a := 4) (b := 4) wordWindow_620_4 wordWindow_624_4

private theorem wordWindow_612_16 : checkWordWindow 612 16 = true :=
  appendWindows (start := 612) (a := 8) (b := 8) wordWindow_612_8 wordWindow_620_8

private theorem wordWindow_628_8 : checkWordWindow 628 8 = true :=
  appendWindows (start := 628) (a := 4) (b := 4) wordWindow_628_4 wordWindow_632_4

private theorem wordWindow_628_12 : checkWordWindow 628 12 = true :=
  appendWindows (start := 628) (a := 8) (b := 4) wordWindow_628_8 wordWindow_636_4

private theorem wordWindow_612_28 : checkWordWindow 612 28 = true :=
  appendWindows (start := 612) (a := 16) (b := 12) wordWindow_612_16 wordWindow_628_12

private theorem wordWindow_580_60 : checkWordWindow 580 60 = true :=
  appendWindows (start := 580) (a := 32) (b := 28) wordWindow_580_32 wordWindow_612_28

private theorem wordWindow_640_8 : checkWordWindow 640 8 = true :=
  appendWindows (start := 640) (a := 4) (b := 4) wordWindow_640_4 wordWindow_644_4

private theorem wordWindow_648_8 : checkWordWindow 648 8 = true :=
  appendWindows (start := 648) (a := 4) (b := 4) wordWindow_648_4 wordWindow_652_4

private theorem wordWindow_640_16 : checkWordWindow 640 16 = true :=
  appendWindows (start := 640) (a := 8) (b := 8) wordWindow_640_8 wordWindow_648_8

private theorem wordWindow_656_8 : checkWordWindow 656 8 = true :=
  appendWindows (start := 656) (a := 4) (b := 4) wordWindow_656_4 wordWindow_660_4

private theorem wordWindow_656_12 : checkWordWindow 656 12 = true :=
  appendWindows (start := 656) (a := 8) (b := 4) wordWindow_656_8 wordWindow_664_4

private theorem wordWindow_640_28 : checkWordWindow 640 28 = true :=
  appendWindows (start := 640) (a := 16) (b := 12) wordWindow_640_16 wordWindow_656_12

private theorem wordWindow_668_8 : checkWordWindow 668 8 = true :=
  appendWindows (start := 668) (a := 4) (b := 4) wordWindow_668_4 wordWindow_672_4

private theorem wordWindow_676_8 : checkWordWindow 676 8 = true :=
  appendWindows (start := 676) (a := 4) (b := 4) wordWindow_676_4 wordWindow_680_4

private theorem wordWindow_668_16 : checkWordWindow 668 16 = true :=
  appendWindows (start := 668) (a := 8) (b := 8) wordWindow_668_8 wordWindow_676_8

private theorem wordWindow_684_8 : checkWordWindow 684 8 = true :=
  appendWindows (start := 684) (a := 4) (b := 4) wordWindow_684_4 wordWindow_688_4

private theorem wordWindow_684_12 : checkWordWindow 684 12 = true :=
  appendWindows (start := 684) (a := 8) (b := 4) wordWindow_684_8 wordWindow_692_4

private theorem wordWindow_668_28 : checkWordWindow 668 28 = true :=
  appendWindows (start := 668) (a := 16) (b := 12) wordWindow_668_16 wordWindow_684_12

private theorem wordWindow_640_56 : checkWordWindow 640 56 = true :=
  appendWindows (start := 640) (a := 28) (b := 28) wordWindow_640_28 wordWindow_668_28

private theorem wordWindow_580_116 : checkWordWindow 580 116 = true :=
  appendWindows (start := 580) (a := 60) (b := 56) wordWindow_580_60 wordWindow_640_56

private theorem wordWindow_464_232 : checkWordWindow 464 232 = true :=
  appendWindows (start := 464) (a := 116) (b := 116) wordWindow_464_116 wordWindow_580_116

private theorem wordWindow_696_8 : checkWordWindow 696 8 = true :=
  appendWindows (start := 696) (a := 4) (b := 4) wordWindow_696_4 wordWindow_700_4

private theorem wordWindow_704_8 : checkWordWindow 704 8 = true :=
  appendWindows (start := 704) (a := 4) (b := 4) wordWindow_704_4 wordWindow_708_4

private theorem wordWindow_696_16 : checkWordWindow 696 16 = true :=
  appendWindows (start := 696) (a := 8) (b := 8) wordWindow_696_8 wordWindow_704_8

private theorem wordWindow_712_8 : checkWordWindow 712 8 = true :=
  appendWindows (start := 712) (a := 4) (b := 4) wordWindow_712_4 wordWindow_716_4

private theorem wordWindow_720_8 : checkWordWindow 720 8 = true :=
  appendWindows (start := 720) (a := 4) (b := 4) wordWindow_720_4 wordWindow_724_4

private theorem wordWindow_712_16 : checkWordWindow 712 16 = true :=
  appendWindows (start := 712) (a := 8) (b := 8) wordWindow_712_8 wordWindow_720_8

private theorem wordWindow_696_32 : checkWordWindow 696 32 = true :=
  appendWindows (start := 696) (a := 16) (b := 16) wordWindow_696_16 wordWindow_712_16

private theorem wordWindow_728_8 : checkWordWindow 728 8 = true :=
  appendWindows (start := 728) (a := 4) (b := 4) wordWindow_728_4 wordWindow_732_4

private theorem wordWindow_736_8 : checkWordWindow 736 8 = true :=
  appendWindows (start := 736) (a := 4) (b := 4) wordWindow_736_4 wordWindow_740_4

private theorem wordWindow_728_16 : checkWordWindow 728 16 = true :=
  appendWindows (start := 728) (a := 8) (b := 8) wordWindow_728_8 wordWindow_736_8

private theorem wordWindow_744_8 : checkWordWindow 744 8 = true :=
  appendWindows (start := 744) (a := 4) (b := 4) wordWindow_744_4 wordWindow_748_4

private theorem wordWindow_744_12 : checkWordWindow 744 12 = true :=
  appendWindows (start := 744) (a := 8) (b := 4) wordWindow_744_8 wordWindow_752_4

private theorem wordWindow_728_28 : checkWordWindow 728 28 = true :=
  appendWindows (start := 728) (a := 16) (b := 12) wordWindow_728_16 wordWindow_744_12

private theorem wordWindow_696_60 : checkWordWindow 696 60 = true :=
  appendWindows (start := 696) (a := 32) (b := 28) wordWindow_696_32 wordWindow_728_28

private theorem wordWindow_756_8 : checkWordWindow 756 8 = true :=
  appendWindows (start := 756) (a := 4) (b := 4) wordWindow_756_4 wordWindow_760_4

private theorem wordWindow_764_8 : checkWordWindow 764 8 = true :=
  appendWindows (start := 764) (a := 4) (b := 4) wordWindow_764_4 wordWindow_768_4

private theorem wordWindow_756_16 : checkWordWindow 756 16 = true :=
  appendWindows (start := 756) (a := 8) (b := 8) wordWindow_756_8 wordWindow_764_8

private theorem wordWindow_772_8 : checkWordWindow 772 8 = true :=
  appendWindows (start := 772) (a := 4) (b := 4) wordWindow_772_4 wordWindow_776_4

private theorem wordWindow_772_12 : checkWordWindow 772 12 = true :=
  appendWindows (start := 772) (a := 8) (b := 4) wordWindow_772_8 wordWindow_780_4

private theorem wordWindow_756_28 : checkWordWindow 756 28 = true :=
  appendWindows (start := 756) (a := 16) (b := 12) wordWindow_756_16 wordWindow_772_12

private theorem wordWindow_784_8 : checkWordWindow 784 8 = true :=
  appendWindows (start := 784) (a := 4) (b := 4) wordWindow_784_4 wordWindow_788_4

private theorem wordWindow_792_8 : checkWordWindow 792 8 = true :=
  appendWindows (start := 792) (a := 4) (b := 4) wordWindow_792_4 wordWindow_796_4

private theorem wordWindow_784_16 : checkWordWindow 784 16 = true :=
  appendWindows (start := 784) (a := 8) (b := 8) wordWindow_784_8 wordWindow_792_8

private theorem wordWindow_800_8 : checkWordWindow 800 8 = true :=
  appendWindows (start := 800) (a := 4) (b := 4) wordWindow_800_4 wordWindow_804_4

private theorem wordWindow_800_12 : checkWordWindow 800 12 = true :=
  appendWindows (start := 800) (a := 8) (b := 4) wordWindow_800_8 wordWindow_808_4

private theorem wordWindow_784_28 : checkWordWindow 784 28 = true :=
  appendWindows (start := 784) (a := 16) (b := 12) wordWindow_784_16 wordWindow_800_12

private theorem wordWindow_756_56 : checkWordWindow 756 56 = true :=
  appendWindows (start := 756) (a := 28) (b := 28) wordWindow_756_28 wordWindow_784_28

private theorem wordWindow_696_116 : checkWordWindow 696 116 = true :=
  appendWindows (start := 696) (a := 60) (b := 56) wordWindow_696_60 wordWindow_756_56

private theorem wordWindow_812_8 : checkWordWindow 812 8 = true :=
  appendWindows (start := 812) (a := 4) (b := 4) wordWindow_812_4 wordWindow_816_4

private theorem wordWindow_820_8 : checkWordWindow 820 8 = true :=
  appendWindows (start := 820) (a := 4) (b := 4) wordWindow_820_4 wordWindow_824_4

private theorem wordWindow_812_16 : checkWordWindow 812 16 = true :=
  appendWindows (start := 812) (a := 8) (b := 8) wordWindow_812_8 wordWindow_820_8

private theorem wordWindow_828_8 : checkWordWindow 828 8 = true :=
  appendWindows (start := 828) (a := 4) (b := 4) wordWindow_828_4 wordWindow_832_4

private theorem wordWindow_828_12 : checkWordWindow 828 12 = true :=
  appendWindows (start := 828) (a := 8) (b := 4) wordWindow_828_8 wordWindow_836_4

private theorem wordWindow_812_28 : checkWordWindow 812 28 = true :=
  appendWindows (start := 812) (a := 16) (b := 12) wordWindow_812_16 wordWindow_828_12

private theorem wordWindow_840_8 : checkWordWindow 840 8 = true :=
  appendWindows (start := 840) (a := 4) (b := 4) wordWindow_840_4 wordWindow_844_4

private theorem wordWindow_848_8 : checkWordWindow 848 8 = true :=
  appendWindows (start := 848) (a := 4) (b := 4) wordWindow_848_4 wordWindow_852_4

private theorem wordWindow_840_16 : checkWordWindow 840 16 = true :=
  appendWindows (start := 840) (a := 8) (b := 8) wordWindow_840_8 wordWindow_848_8

private theorem wordWindow_856_8 : checkWordWindow 856 8 = true :=
  appendWindows (start := 856) (a := 4) (b := 4) wordWindow_856_4 wordWindow_860_4

private theorem wordWindow_856_12 : checkWordWindow 856 12 = true :=
  appendWindows (start := 856) (a := 8) (b := 4) wordWindow_856_8 wordWindow_864_4

private theorem wordWindow_840_28 : checkWordWindow 840 28 = true :=
  appendWindows (start := 840) (a := 16) (b := 12) wordWindow_840_16 wordWindow_856_12

private theorem wordWindow_812_56 : checkWordWindow 812 56 = true :=
  appendWindows (start := 812) (a := 28) (b := 28) wordWindow_812_28 wordWindow_840_28

private theorem wordWindow_868_8 : checkWordWindow 868 8 = true :=
  appendWindows (start := 868) (a := 4) (b := 4) wordWindow_868_4 wordWindow_872_4

private theorem wordWindow_876_8 : checkWordWindow 876 8 = true :=
  appendWindows (start := 876) (a := 4) (b := 4) wordWindow_876_4 wordWindow_880_4

private theorem wordWindow_868_16 : checkWordWindow 868 16 = true :=
  appendWindows (start := 868) (a := 8) (b := 8) wordWindow_868_8 wordWindow_876_8

private theorem wordWindow_884_8 : checkWordWindow 884 8 = true :=
  appendWindows (start := 884) (a := 4) (b := 4) wordWindow_884_4 wordWindow_888_4

private theorem wordWindow_884_12 : checkWordWindow 884 12 = true :=
  appendWindows (start := 884) (a := 8) (b := 4) wordWindow_884_8 wordWindow_892_4

private theorem wordWindow_868_28 : checkWordWindow 868 28 = true :=
  appendWindows (start := 868) (a := 16) (b := 12) wordWindow_868_16 wordWindow_884_12

private theorem wordWindow_896_8 : checkWordWindow 896 8 = true :=
  appendWindows (start := 896) (a := 4) (b := 4) wordWindow_896_4 wordWindow_900_4

private theorem wordWindow_904_8 : checkWordWindow 904 8 = true :=
  appendWindows (start := 904) (a := 4) (b := 4) wordWindow_904_4 wordWindow_908_4

private theorem wordWindow_896_16 : checkWordWindow 896 16 = true :=
  appendWindows (start := 896) (a := 8) (b := 8) wordWindow_896_8 wordWindow_904_8

private theorem wordWindow_912_8 : checkWordWindow 912 8 = true :=
  appendWindows (start := 912) (a := 4) (b := 4) wordWindow_912_4 wordWindow_916_4

private theorem wordWindow_912_12 : checkWordWindow 912 12 = true :=
  appendWindows (start := 912) (a := 8) (b := 4) wordWindow_912_8 wordWindow_920_4

private theorem wordWindow_896_28 : checkWordWindow 896 28 = true :=
  appendWindows (start := 896) (a := 16) (b := 12) wordWindow_896_16 wordWindow_912_12

private theorem wordWindow_868_56 : checkWordWindow 868 56 = true :=
  appendWindows (start := 868) (a := 28) (b := 28) wordWindow_868_28 wordWindow_896_28

private theorem wordWindow_812_112 : checkWordWindow 812 112 = true :=
  appendWindows (start := 812) (a := 56) (b := 56) wordWindow_812_56 wordWindow_868_56

private theorem wordWindow_696_228 : checkWordWindow 696 228 = true :=
  appendWindows (start := 696) (a := 116) (b := 112) wordWindow_696_116 wordWindow_812_112

private theorem wordWindow_464_460 : checkWordWindow 464 460 = true :=
  appendWindows (start := 464) (a := 232) (b := 228) wordWindow_464_232 wordWindow_696_228

private theorem wordWindow_0_924 : checkWordWindow 0 924 = true :=
  appendWindows (start := 0) (a := 464) (b := 460) wordWindow_0_464 wordWindow_464_460

theorem checkedMode : modeStateIndices.all checkWord = true :=
  wordWindow_0_924

theorem checked_mode_color {i : Nat} {xs : Array Nat}
    (hi : i ∈ modeStateIndices)
    (hm : xs ∈ admissible (unpack (stateWord i))) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_word_color (List.all_eq_true.mp checkedMode i hi) hm


private theorem wordWindow_0_2 : checkSeedWindow 0 2 = true :=
  appendSeedWindows (start := 0) (a := 1) (b := 1) wordWindow_0_1 wordWindow_1_1

private theorem wordWindow_0_3 : checkSeedWindow 0 3 = true :=
  appendSeedWindows (start := 0) (a := 2) (b := 1) wordWindow_0_2 wordWindow_2_1

private theorem wordWindow_3_2 : checkSeedWindow 3 2 = true :=
  appendSeedWindows (start := 3) (a := 1) (b := 1) wordWindow_3_1 wordWindow_4_1

private theorem wordWindow_0_5 : checkSeedWindow 0 5 = true :=
  appendSeedWindows (start := 0) (a := 3) (b := 2) wordWindow_0_3 wordWindow_3_2

private theorem wordWindow_5_2 : checkSeedWindow 5 2 = true :=
  appendSeedWindows (start := 5) (a := 1) (b := 1) wordWindow_5_1 wordWindow_6_1

private theorem wordWindow_5_3 : checkSeedWindow 5 3 = true :=
  appendSeedWindows (start := 5) (a := 2) (b := 1) wordWindow_5_2 wordWindow_7_1

private theorem wordWindow_8_2 : checkSeedWindow 8 2 = true :=
  appendSeedWindows (start := 8) (a := 1) (b := 1) wordWindow_8_1 wordWindow_9_1

private theorem wordWindow_5_5 : checkSeedWindow 5 5 = true :=
  appendSeedWindows (start := 5) (a := 3) (b := 2) wordWindow_5_3 wordWindow_8_2

private theorem wordWindow_0_10 : checkSeedWindow 0 10 = true :=
  appendSeedWindows (start := 0) (a := 5) (b := 5) wordWindow_0_5 wordWindow_5_5


private theorem mode_table_complete : modeGenerated.all packedMatches = true := by
  apply List.all_eq_true.mpr
  intro state hs
  obtain ⟨raw, hraw, hstate⟩ := List.mem_filterMap.mp hs
  change raw ∈ modeSeeds.flatMap modeRawAt at hraw
  obtain ⟨seed, hseed, hraw⟩ := List.mem_flatMap.mp hraw
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hseed
  have hiRange : i ∈ List.range' 0 10 := by
    apply List.mem_range'.mpr
    exact ⟨i, by simpa only [modeSeeds_length] using hi, by simp⟩
  have hc : checkSeedWindow 0 10 = true := wordWindow_0_10
  have h := List.all_eq_true.mp hc i hiRange
  change seedHasTable (getElem! modeSeeds (i)) = true at h
  rw [getElem!_pos modeSeeds i hi, he] at h
  exact List.all_eq_true.mp h state (List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩)

set_option maxRecDepth 8192 in
theorem normalized_mode_color {raw : Raw} {state : State} {xs : Array Nat}
    (hraw : raw ∈ (rawOutside true)) (hstate : mkState true raw = some state)
    (hm : xs ∈ admissible state) : ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  have hs : state ∈ modeGenerated := List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩
  let i := searchPacked (packState state) 10 0
  have hi := List.all_eq_true.mp mode_table_complete state hs
  change ((decide (i < 924) && (stateWord i) == packState state) &&
    decide (unpack (packState state) = state)) = true at hi
  simp only [Bool.and_eq_true] at hi
  obtain ⟨⟨hie, hpack⟩, hr⟩ := hi
  have hiBound : i < 924 := of_decide_eq_true hie
  have hiMode : i ∈ modeStateIndices := List.mem_range'.mpr ⟨i, hiBound, by simp⟩
  have hpack : (stateWord i) = packState state := beq_iff_eq.mp hpack
  have hr : unpack (packState state) = state := of_decide_eq_true hr
  exact checked_mode_color hiMode (by simpa [hpack, hr] using hm)

end C00OProof_SharedO
end


section
/- A checked bit-mask coloring gives a proper coloring of the original
blocks once their order and point labels have been specified. -/

open C00OProof_NormalizedCertificate Finset
open C00OProof_NormalizedCertificate (block fitPairs required block_disjoint_sound rawW012 mkState admissible linear_masks)
open private Circumstances Circumstances.M Circumstances.noSix from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00OProof_DecodeColor


/- Thirteen distinct large blocks exhaust a family of thirteen blocks. -/
private noncomputable def blockOrder {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (hL : L.card = 13) (blocks : List ↑L) (hlen : blocks.length = 13)
    (hd : blocks.Nodup) : Fin 13 ≃ ↑L := by
  let get : Fin 13 → ↑L := fun i => blocks.get (Fin.cast hlen.symm i)
  have hinj : Function.Injective get := by
    intro i j he
    exact Fin.ext (congrArg (fun k : Fin blocks.length => k.val) (hd.injective_get he))
  have hcard : Fintype.card (Fin 13) = Fintype.card ↑L := by
    simp [hL]
  exact Equiv.ofBijective get ((Fintype.bijective_iff_injective_and_card get).mpr ⟨hinj, hcard⟩)

theorem blockOrder_apply {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (hL : L.card = 13) (blocks : List ↑L) (hlen : blocks.length = 13)
    (hd : blocks.Nodup) (i : Fin 13) :
    blockOrder L hL blocks hlen hd i = blocks.get (Fin.cast hlen.symm i) := rfl

theorem properFromPacking {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (order : Fin 13 ≃ ↑L) (label : V ↪ Fin 12) (encoded c : Array Nat)
    (hc : c ∈ colorings) (hfit : fitPairs encoded (required c) = true)
    (hmask : ∀ i : Fin 13, (getElem! encoded (i.val)) =
      (block ((order i).1.toList.map fun v => (label v).val)).vertices) :
    ∃ c : ↑L → Fin 6, ∀ A B : ↑L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let c' : ↑L → Fin 6 := fun T => paint c hc (order.symm T)
  refine ⟨c', ?_⟩
  intro A B hn hAB heq
  have hne : order.symm A ≠ order.symm B := fun h => hn (order.symm.injective h)
  have hdisj := paint_sound hc hfit (order.symm A) (order.symm B) hne heq
  rw [hmask, hmask, order.apply_symm_apply, order.apply_symm_apply] at hdisj
  obtain ⟨v, hv⟩ := hAB
  have hA : (label v).val ∈ A.1.toList.map (fun w => (label w).val) :=
    List.mem_map.mpr ⟨v, mem_toList.mpr (mem_inter.mp hv).1, rfl⟩
  have hB : (label v).val ∈ B.1.toList.map (fun w => (label w).val) :=
    List.mem_map.mpr ⟨v, mem_toList.mpr (mem_inter.mp hv).2, rfl⟩
  exact block_disjoint_sound hdisj _ hA hB



private noncomputable def orderedPoints {V : Type} (label : V ↪ Fin 12) (A : Finset V) : List Nat :=
  (A.toList.map fun v => (label v).val).mergeSort

private theorem mem_orderedPoints {V : Type} (label : V ↪ Fin 12) (A : Finset V) (n : Nat) :
    n ∈ orderedPoints label A ↔ ∃ v ∈ A, (label v).val = n := by
  simp [orderedPoints, List.mem_mergeSort]

theorem pairMasksOfLinearBlocks {V : Type} [DecidableEq V] (label : V ↪ Fin 12)
    {A B : Finset V} (h : (A ∩ B).card ≤ 1) :
    (block (orderedPoints label A)).edges &&& (block (orderedPoints label B)).edges = 0 := by
  apply linear_masks
  · intro v hv
    obtain ⟨u, _, rfl⟩ := (mem_orderedPoints label A v).mp hv
    exact (label u).isLt
  · intro v hv
    obtain ⟨u, _, rfl⟩ := (mem_orderedPoints label B v).mp hv
    exact (label u).isLt
  · intro u hu v hv huB hvB
    obtain ⟨a, ha, ha_u⟩ := (mem_orderedPoints label A u).mp hu
    obtain ⟨b, hb, hb_v⟩ := (mem_orderedPoints label A v).mp hv
    obtain ⟨a', ha', ha'_u⟩ := (mem_orderedPoints label B u).mp huB
    obtain ⟨b', hb', hb'_v⟩ := (mem_orderedPoints label B v).mp hvB
    have haa : a = a' := label.injective (Fin.ext (ha_u.trans ha'_u.symm))
    have hbb : b = b' := label.injective (Fin.ext (hb_v.trans hb'_v.symm))
    have he := card_le_one.mp h a (mem_inter.mpr ⟨ha, haa.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, hbb.symm ▸ hb'⟩)
    calc
      u = (label a).val := ha_u.symm
      _ = (label b).val := congrArg (fun t => (label t).val) he
      _ = v := hb_v

/- The remaining transport obligation is to extract this layout from the
large blocks and their colors without strengthening the H4 hypotheses. -/
end C00OProof_DecodeColor
end


section
/- Transport a checked W012 coloring through an explicit block list. -/

open Finset C00OProof_NormalizedCertificate C00OProof_DecodeColor
open C00OProof_NormalizedCertificate (block rawW012 mkState admissible)
open private Circumstances Circumstances.M from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00OProof_W012Assembly

private noncomputable def maskOf {A : Type} [DecidableEq A]
    (label : A ↪ Fin 12) (s : Finset A) : Nat :=
  (block (s.toList.map fun v => (label v).val)).vertices

end C00OProof_W012Assembly
end


section
/- The mask and coloring transport for every quad position in H4. -/

open Finset C00OProof_NormalizedCertificate C00OProof_MaskBridge C00OProof_DecodeColor
open C00OProof_NormalizedCertificate (block)
open C00OProof_NormalizedCertificate (triples quads xEdges mkState unionEdges admissible admissible_mem ordinaryAt eligible disjoint fitPairs required)
open C00OProof_W012Assembly (maskOf)
open private Circumstances Circumstances.M Circumstances.noSix from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00OProof_GeneralTransport

theorem admissible_of_linear (quadInO : Bool) (raw : Raw) (a b c d : List Nat)
    (ha : block a ∈ if quadInO then quads else triples) (hb : block b ∈ triples)
    (hc : block c ∈ triples) (hd : block d ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c) (h3 : 3 ∉ d) (h4 : 4 ∉ d)
    (yes no : Fin 3) (hyes : yes.val ∈ d) (hno : no.val ∉ d)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, block d]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState quadInO raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push (block d).vertices) ∈ admissible state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, quadInO⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState quadInO raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, block d]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  have hdd := extra_mem (state := state) hd (hres (block d) (by simp)) h3 h4 yes no hyes hno
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA (block d) (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB (block d) (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 (block d) (by simp)
  have haa' : block a ∈ ordinaryAt
      (if state.quadInO then eligible state quads else eligible state triples) 0 := by
    cases quadInO <;> exact haa
  refine ⟨state, hm, admissible_mem haa' hbb hcc hdd ?_ ?_ ?_⟩
  · simp [disjoint, hab]
  · simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  · simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]


theorem contradiction_of_colored_list (D : Circumstances)
    (hcard : (Triples (Circumstances.M D)).card = 13)
    (label : V ↪ Fin 12) (actual : List ↑(Triples (Circumstances.M D)))
    (hlen : actual.length = 13) (hd : actual.Nodup)
    (encoded : Array Nat) (hfit : encoded = (actual.map fun s => maskOf label s.1).toArray)
    (hcolor : ∃ c ∈ colorings, fitPairs encoded (required c) = true) : False := by
  let order := blockOrder (Triples (Circumstances.M D)) hcard actual hlen hd
  have hmask (i : Fin 13) : (getElem! encoded (i.val)) =
      (block ((order i).1.toList.map fun v => (label v).val)).vertices := by
    have hi : i.val < (actual.map fun s => maskOf label s.1).toArray.size := by
      simp [hlen, i.isLt]
    change (getElem! encoded (i.val)) = maskOf label (order i).1
    rw [hfit, getElem!_pos (actual.map fun s => maskOf label s.1).toArray i.val hi]
    simp [order, blockOrder_apply]
  obtain ⟨color, hc, hcolor⟩ := hcolor
  exact Circumstances.noSix D (properFromPacking (Triples (Circumstances.M D))
    order label encoded color hc hcolor hmask)

end C00OProof_GeneralTransport
end


section
/- Distinctness of the enumerated block order follows from distinct
blocks within each color and different colors between the groups. -/

namespace C00OProof_ListGrouping

variable {α β : Type}

private def Separate (color : α → β) (a b : List α) : Prop :=
  ∀ s ∈ a, ∀ t ∈ b, color s ≠ color t

theorem flatten_nodup (color : α → β) {xs : List (List α)}
    (hs : xs.Pairwise (Separate color)) (h : ∀ a ∈ xs, a.Nodup) : xs.flatten.Nodup := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    change (a ++ tail.flatten).Nodup
    obtain ⟨hsep, htail⟩ := List.pairwise_cons.mp hs
    refine List.nodup_append.mpr ⟨h a (by simp), ih htail (fun b hb => h b (by simp [hb])), ?_⟩
    intro s hs t ht he
    obtain ⟨b, hb, ht⟩ := List.mem_flatten.mp ht
    exact hsep b hb s hs t ht (congrArg color he)

theorem ordered_rows_nodup (color : α → β) (a b c o : List α) (x e : α)
    (hs : [a, b, c, [x, e], o].Pairwise (Separate color))
    (hn : ∀ t ∈ [a, b, c, [x, e], o], t.Nodup) :
    (a ++ b ++ c ++ [x] ++ o ++ [e]).Nodup := by
  have hf := flatten_nodup color hs hn
  have hp := List.Perm.append_left (a ++ b ++ c ++ [x])
    (List.perm_append_comm (l₁ := [e]) (l₂ := o))
  have h : ((a ++ b ++ c ++ [x]) ++ ([e] ++ o)).Nodup := by
    simpa [List.append_assoc] using hf
  simpa [List.append_assoc] using hp.nodup_iff.mp h

end C00OProof_ListGrouping
end


section
/- Close the W012 quad case by assembling the original thirteen blocks
and applying the checked positive coloring certificate. -/

open Finset E19H4Absorb7Pd9
open C00OProof_NormalizedCertificate C00OProof_EncodedFamily C00OProof_MaskBridge C00OProof_W012Rows C00OProof_W012Extra
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.valid
  Circumstances.frame Circumstances.core oneQuadThirteen finalSubcases colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W O F i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (rootedW)
open C00OProof_NormalizedCertificate (block mkState unionEdges xEdges)
open C00OProof_W012Assembly (maskOf)

namespace C00OProof_W012Finish

private theorem nodup_append_colors {α β : Type} (color : α → β) {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ r, color a ≠ color b) : (l ++ r).Nodup :=
  List.nodup_append.mpr ⟨hl, hr, fun a ha b hb he => hd a ha b hb (congrArg color he)⟩

private def ordinaryList {D : Circumstances} {root : Fin 3} (R : C00OProof_W012Ordinary.Rows D root) :
    List ↑(Triples (Circumstances.M D)) := List.ofFn R.blockAt

private def suffixRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q)
    (R : C00OProof_W012Ordinary.Rows D K.root) (E : ExtraRow D K.free.points) :
    List ↑(Triples (Circumstances.M D)) := ordinaryList R ++ [E.T]

set_option maxHeartbeats 800000 in
private theorem large_distinct {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) (hQf : Circumstances.c D Q ∈ F D)
    (R : C00OProof_W012Ordinary.Rows D K.root) (E : ExtraRow D K.free.points) :
    (fixedRows K ++ suffixRows K R E).Nodup := by
  let c := Circumstances.c D
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  have h3o : i3 D ∉ O D := by
    simp [O, i0, i1, i2, i3, (SubA2Frame.hi03 (Circumstances.labels D)).symm,
      (SubA2Frame.hi13 (Circumstances.labels D)).symm,
      (SubA2Frame.hi23 (Circumstances.labels D)).symm]
  have hG (a) (ha : a ∈ firstRows K) : c a = K.firstColor := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (mem_filter.mp (K.free.matching.first i).2).2
  have hJ (a) (ha : a ∈ secondRows K) : c a = K.secondColor := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (mem_filter.mp (K.free.matching.second i).2).2
  have hO (a) (ha : a ∈ ordinaryList R) : c a ∈ O D := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    change Circumstances.c D (R.blockAt i) ∈ O D
    rw [R.colors i]
    exact C00OProof_W012Ordinary.colorAt_mem D K.root i
  have hQuadColor (q) (hq : q ∈ [Q, K.other]) : c q = c Q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rfl
    · exact K.other_color
  have hgn : (firstRows K).Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ he => K.free.matching.first.injective (Subtype.ext he))
  have hjn : (secondRows K).Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ he => K.free.matching.second.injective (Subtype.ext he))
  have hqn : ([Q, K.other] : List ↑(Triples (Circumstances.M D))).Nodup := by
    simp [K.other_ne.symm]
  have hgj := nodup_append_colors c hgn hjn (fun a ha b hb => by
    rw [hG a ha, hJ b hb]
    exact K.colors_ne)
  let free := firstRows K ++ secondRows K ++ [Q, K.other]
  have hfn : free.Nodup := nodup_append_colors c hgj hqn (fun a ha b hb => by
    change a ∈ firstRows K ++ secondRows K at ha
    rw [hQuadColor b hb]
    rcases List.mem_append.mp ha with ha | ha
    · rw [hG a ha]
      exact K.quad_ne_first.symm
    · rw [hJ a ha]
      exact K.quad_ne_second.symm)
  have hfree (a) (ha : a ∈ free) : c a ∈ F D := by
    change a ∈ (firstRows K ++ secondRows K) ++ [Q, K.other] at ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rw [hG a ha]
        exact K.first_free
      · rw [hJ a ha]
        exact K.second_free
    · rw [hQuadColor a ha]
      exact hQf
  have hcf : c Tx = i3 D := SubA2Frame.hTxc (Circumstances.labels D)
  have hp : (fixedRows K).Nodup := by
    change (free ++ [Tx]).Nodup
    apply nodup_append_colors c hfn (by simp)
    intro a ha t ht he
    rw [List.mem_singleton] at ht
    subst t
    have hm := hfree a ha
    rw [he, hcf] at hm
    exact (mem_sdiff.mp hm).2 (mem_insert_self _ _)
  have hon : (ordinaryList R).Nodup := List.nodup_ofFn_ofInjective (C00OProof_W012Ordinary.rows_injective R)
  have hs : (suffixRows K R E).Nodup := by
    apply nodup_append_colors c hon (by simp)
    intro a ha b hb he
    rw [List.mem_singleton] at hb
    subst b
    have hm : c E.T ∈ O D := he ▸ hO a ha
    exact h3o (E.color ▸ hm)
  refine List.nodup_append.mpr ⟨hp, hs, ?_⟩
  intro a ha b hb he
  change a ∈ free ++ [Tx] at ha
  change b ∈ ordinaryList R ++ [E.T] at hb
  rcases List.mem_append.mp ha with ha | ha
  · have hf := hfree a ha
    rcases List.mem_append.mp hb with hb | hb
    · exact (mem_sdiff.mp hf).2 (mem_insert_of_mem (he.symm ▸ hO b hb))
    · rw [List.mem_singleton] at hb
      have hci : c a = i3 D := (congrArg c (he.trans hb)).trans E.color
      exact (mem_sdiff.mp hf).2 (mem_insert.mpr (Or.inl hci))
  · rw [List.mem_singleton] at ha
    rcases List.mem_append.mp hb with hb | hb
    · have hci : c b = i3 D := (congrArg c (he.symm.trans ha)).trans hcf
      exact h3o (hci ▸ hO b hb)
    · rw [List.mem_singleton] at hb
      exact E.distinct (hb.symm.trans (he.symm.trans ha))

private theorem pair_rows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    (freePairs K).Nodup ∧ ∀ b ∈ freePairs K, b ∈ Circumstances.M D ∧ b.card = 2 := by
  have ha := (Circumstances.valid D).1 _ K.free.first_pair |>.1
  have hb := (Circumstances.valid D).1 _ K.free.second_pair |>.1
  have hne := ((Circumstances.valid D).2 _ K.free.first_pair _ K.free.second_pair
    (fun he => K.colors_ne (congrArg Prod.snd he))).1
  refine ⟨by simp [freePairs, hne], ?_⟩
  intro b hb'
  simp only [freePairs, List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl
  · exact ⟨(mem_filter.mp ha).1, pair2 ha⟩
  · exact ⟨(mem_filter.mp hb).1, pair2 hb⟩

set_option maxHeartbeats 800000 in
private theorem linear_original_order (D : Circumstances) {a b : List ↑(Triples (Circumstances.M D))}
    (hab : (a ++ b).Nodup) {pairs : List B} (hp : pairs.Nodup)
    (hPairs : ∀ s ∈ pairs, s ∈ Circumstances.M D ∧ s.card = 2) :
    ((a.map Subtype.val ++ pairs) ++ b.map Subtype.val).Pairwise (fun s t => (s ∩ t).card ≤ 1) := by
  let l := a.map Subtype.val
  let r := b.map Subtype.val
  have hbig : (l ++ r).Nodup := by
    change (a.map Subtype.val ++ b.map Subtype.val).Nodup
    rw [← List.map_append]
    exact hab.map Subtype.val_injective
  have hL {s} (hs : s ∈ l) : s ∈ Circumstances.M D ∧ 3 ≤ s.card := by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨(mem_filter.mp T.2).1, (mem_filter.mp T.2).2⟩
  have hR {s} (hs : s ∈ r) : s ∈ Circumstances.M D ∧ 3 ≤ s.card := by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨(mem_filter.mp T.2).1, (mem_filter.mp T.2).2⟩
  obtain ⟨hl, hr, hlr⟩ := List.nodup_append.mp hbig
  have hLP : (l ++ pairs).Nodup := List.nodup_append.mpr ⟨hl, hp, fun s hs t ht he => by
    have h1 := (hL hs).2
    have h2 := (hPairs t ht).2
    rw [he] at h1
    omega⟩
  have hn : ((l ++ pairs) ++ r).Nodup := List.nodup_append.mpr ⟨hLP, hr, fun s hs t ht he => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hlr s hs t ht he
    · have h1 := (hR ht).2
      have h2 := (hPairs s hs).2
      rw [← he] at h1
      omega⟩
  have hm {s} (hs : s ∈ (l ++ pairs) ++ r) : s ∈ Circumstances.M D := by
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact (hL hs).1
      · exact (hPairs s hs).1
    · exact (hR hs).1
  change ((l ++ pairs) ++ r).Pairwise (fun s t => s ≠ t) at hn
  exact hn.imp_of_mem (fun hs ht he => QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (hm hs)) _
    (QuadCore.subset (Circumstances.core D) (hm ht)) he)

end C00OProof_W012Finish
end


section
/- Every block in the normalized order occurs once. Colors separate
the five groups of rows. -/

open Finset
open private V B I Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private F O i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_W012Finish (nodup_append_colors)

namespace C00OProof_GeneralDistinct

set_option maxHeartbeats 800000 in
theorem ordered_rows_distinct (D : Circumstances)
    (g j f : I) (hg : g ∈ F D) (hj : j ∈ F D) (hf : f ∈ F D)
    (hgj : g ≠ j) (hgf : g ≠ f) (hjf : j ≠ f)
    (G J Orows : Fin 3 → ↑(Triples (Circumstances.M D)))
    (hGinj : Function.Injective G) (hJinj : Function.Injective J) (hOinj : Function.Injective Orows)
    (hGc : ∀ i, Circumstances.c D (G i) = g) (hJc : ∀ i, Circumstances.c D (J i) = j)
    (hOc : ∀ i, Circumstances.c D (Orows i) ∈ O D)
    (Q U Tx E : ↑(Triples (Circumstances.M D)))
    (hQU : Q ≠ U) (hTxE : Tx ≠ E)
    (hQ : Circumstances.c D Q = f) (hU : Circumstances.c D U = f)
    (hTx : Circumstances.c D Tx = i3 D) (hE : Circumstances.c D E = i3 D) :
    (List.ofFn G ++ List.ofFn J ++ [Q, U, Tx] ++ List.ofFn Orows ++ [E]).Nodup := by
  let c := Circumstances.c D
  let a := List.ofFn G
  let b := List.ofFn J
  let d := [Q, U]
  let o := List.ofFn Orows
  have h3o : i3 D ∉ O D := by
    simp [O, i0, i1, i2, i3, (SubA2Frame.hi03 (Circumstances.labels D)).symm,
      (SubA2Frame.hi13 (Circumstances.labels D)).symm,
      (SubA2Frame.hi23 (Circumstances.labels D)).symm]
  have h3f (x : I) (hx : x ∈ F D) : x ≠ i3 D := fun he =>
    (mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inl he))
  have hfo {x y : I} (hx : x ∈ F D) (hy : y ∈ O D) : x ≠ y := fun he =>
    (mem_sdiff.mp hx).2 (mem_insert_of_mem (he.symm ▸ hy))
  have ha (x) (hx : x ∈ a) : c x = g := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hGc i
  have hb (x) (hx : x ∈ b) : c x = j := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hJc i
  have hd (x) (hx : x ∈ d) : c x = f := by
    simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun he => he.symm ▸ hQ) (fun he => he.symm ▸ hU)
  have he (x) (hx : x ∈ [Tx, E]) : c x = i3 D := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun he => he.symm ▸ hTx) (fun he => he.symm ▸ hE)
  have ho (x) (hx : x ∈ o) : c x ∈ O D := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hOc i
  have sep {l r : List ↑(Triples (Circumstances.M D))} {cl cr : I}
      (hl : ∀ x ∈ l, c x = cl) (hr : ∀ x ∈ r, c x = cr) (hne : cl ≠ cr) :
      C00OProof_ListGrouping.Separate c l r := fun x hx y hy => by rw [hl x hx, hr y hy]; exact hne
  have sepO {l : List ↑(Triples (Circumstances.M D))} {cl : I}
      (hl : ∀ x ∈ l, c x = cl) (hne : ∀ y ∈ O D, cl ≠ y) :
      C00OProof_ListGrouping.Separate c l o := fun x hx y hy => by rw [hl x hx]; exact hne _ (ho y hy)
  have hPairwise : [a, b, d, [Tx, E], o].Pairwise (C00OProof_ListGrouping.Separate c) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true]
    exact ⟨⟨sep ha hb hgj, sep ha hd hgf, sep ha he (h3f g hg), sepO ha (fun _ => hfo hg)⟩,
      ⟨sep hb hd hjf, sep hb he (h3f j hj), sepO hb (fun _ => hfo hj)⟩,
      ⟨sep hd he (h3f f hf), sepO hd (fun _ => hfo hf)⟩,
      sepO he (fun y hy eq => h3o (eq.symm ▸ hy))⟩
  have hInd : ∀ t ∈ [a, b, d, [Tx, E], o], t.Nodup := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact List.nodup_ofFn_ofInjective hGinj
    · exact List.nodup_ofFn_ofInjective hJinj
    · simp [d, hQU]
    · simp [hTxE]
    · exact List.nodup_ofFn_ofInjective hOinj
  simpa [a, b, d, o, List.append_assoc] using
    C00OProof_ListGrouping.ordered_rows_nodup c a b d o Tx E hPairwise hInd

end C00OProof_GeneralDistinct
end


section
/- Apply the ordinary-quad certificate to the original thirteen-block family. -/

open Finset E19H4Absorb7Pd9
open C00OProof_EncodedFamily C00OProof_NormalizedCertificate C00OProof_W012Extra C00OProof_ORows
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.labels
  Circumstances.valid oneQuadThirteen finalSubcases colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private F W W34 O i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00OProof_NormalizeGeometry (outerW outerW_mem rootedW pairsInColor)
open C00OProof_W012Labels (rootedOuter)
open C00OProof_W34Geometry (W_separated_from_W34)
open C00OProof_NormalizedCertificate (block mkState unionEdges xEdges)
open C00OProof_W012Assembly (maskOf)
open C00OProof_W012Finish (linear_original_order nodup_append_colors)

namespace C00OProof_OFinish

private theorem opt_assigned (D : Circumstances) {root : Fin 3} {f : I}
    (C : C00OProof_OrdinarySlotRows.Slots D root f) (p : C00OProof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) (e : B)
    (he : e ∈ optionalPair p C.pair) : (e, f) ∈ Circumstances.A D := by
  cases hC : C.pair with
  | none => simp [hC, optionalPair] at he
  | some ab =>
    obtain ⟨a, b⟩ := ab
    have hc : pairsInColor D f = {(({rootedW D root a, rootedW D root b} : B), f)} := by
      have h := C.pairs
      rwa [hC] at h
    simp only [hC, optionalPair, List.mem_singleton] at he
    have ham : (e, f) ∈ pairsInColor D f := by rw [hc, he, hp]; simp
    exact (mem_filter.mp ham).1

private theorem pair_rows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    (freePairs K).Nodup ∧ ∀ b ∈ freePairs K, b ∈ Circumstances.M D ∧ b.card = 2 := by
  let p := K.free.points
  let c := K.f
  let gu := optionalPair p K.free.firstSlots.pair
  let ju := optionalPair p K.free.secondSlots.pair
  let w := p.W (Fin.castAdd 2 K.crossIndex)
  let ea : B := {w, p.W K.outerIndex}
  let eb : B := (W D).erase w
  let ga := gu.map (fun e => (e, K.g))
  let ja := ju.map (fun e => (e, K.j))
  let L := ga ++ ja ++ [(ea, c), (eb, c)]
  have hA (e) (he : e ∈ L) : e ∈ Circumstances.A D := by
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
        exact opt_assigned D K.free.firstSlots p K.free.points_W v hv
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
        exact opt_assigned D K.free.secondSlots p K.free.points_W v hv
    · have he' : e ∈ pairsInColor D c := by
        rw [K.pair_shapes]
        change e ∈ ({(ea, c), (eb, c)} : Finset (B × I))
        simpa using he
      exact (mem_filter.mp he').1
  have hopt (j : C00OProof_OutsideRaw.PairChoice) (i : I) :
      ((optionalPair p j).map fun e => (e, i)).Nodup := by
    rcases j with _ | ⟨u, v⟩ <;> simp [optionalPair]
  have hgn : ga.Nodup := hopt K.free.firstSlots.pair K.g
  have hjn : ja.Nodup := hopt K.free.secondSlots.pair K.j
  have hcross : (ga ++ ja).Nodup := nodup_append_colors Prod.snd hgn hjn (by
    intro u hu v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact K.g_ne_j)
  have h34 : p.W K.outerIndex ∈ W34 D := by
    rcases K.outer_ok with he | he
    · rw [he, K.free.points_W]
      change rootedW D K.ordinary.root (Fin.natAdd 3 (0 : Fin 2)) ∈ _
      rw [rootedOuter]
      exact outerW_mem D 0
    · rw [he, K.free.points_W]
      change rootedW D K.ordinary.root (Fin.natAdd 3 (1 : Fin 2)) ∈ _
      rw [rootedOuter]
      exact outerW_mem D 1
  have heDiff : ea ≠ eb := by
    intro he
    have hIn : p.W K.outerIndex ∈ ea := by simp [ea]
    rw [he] at hIn
    exact disjoint_left.mp (W_separated_from_W34 D) (mem_erase.mp hIn).2 h34
  have hEnds : ([(ea, c), (eb, c)] : List (B × I)).Nodup := by simp [heDiff]
  have hN : L.Nodup := nodup_append_colors Prod.snd hcross hEnds (by
    intro u hu v hv
    have hvC : v.2 = c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    rw [hvC]
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
      exact K.g_ne_f
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
      exact K.j_ne_f)
  have hMap : L.map Prod.fst = freePairs K := by
    simp [L, ga, ja, freePairs, gu, ju, List.map_map, Function.comp_def, p, w, ea, eb]
  constructor
  · rw [← hMap, List.nodup_iff_pairwise_ne, List.pairwise_map]
    change L.Pairwise (fun a b => a ≠ b) at hN
    exact hN.imp_of_mem (fun ha hb he => ((Circumstances.valid D).2 _ (hA _ ha) _ (hA _ hb) he).1)
  · intro b hb
    rw [← hMap] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hPair := ((Circumstances.valid D).1 _ (hA _ ha)).1
    exact ⟨(mem_filter.mp hPair).1, pair2 hPair⟩

set_option maxHeartbeats 1200000 in
theorem no_ordinary_quad (D : Circumstances) (hc : colorSize D = 2) (h : finalSubcases D)
    (hcounts : oneQuadThirteen D) (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQO : Circumstances.c D Q ∈ O D) : False := by
  obtain ⟨K⟩ := C00OProof_OQuad.extract D hc h hcounts Q hq hQO
  let P := K.free.points
  let R := K.ordinary
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  obtain ⟨E⟩ := extra_encoding D hc h R.root P K.free.points_W K.free.points_x
  let S := List.ofFn R.blockAt ++ [E.T]
  let actual := fixedRows K ++ S
  have hN : actual.Nodup := by
    simpa [actual, S, fixedRows, firstRows, secondRows, Tx, List.append_assoc] using
      C00OProof_GeneralDistinct.ordered_rows_distinct D K.g K.j K.f
      K.g_free K.j_free K.f_free K.g_ne_j K.g_ne_f K.j_ne_f
      (fun i => (K.free.matchings.first i).1) (fun i => (K.free.matchings.second i).1) R.blockAt
      (fun _ _ he => K.free.matchings.first.injective (Subtype.ext he))
      (fun _ _ he => K.free.matchings.second.injective (Subtype.ext he))
      (C00OProof_OOrdinary.rows_injective R)
      (fun i => (mem_filter.mp (K.free.matchings.first i).2).2)
      (fun i => (mem_filter.mp (K.free.matchings.second i).2).2)
      (fun i => (R.color i).symm ▸ C00OProof_W012Ordinary.colorAt_mem D R.root i)
      K.plain.T K.plain.U Tx E.T K.plain.distinct E.distinct.symm
      K.plain.first_color K.plain.second_color
      (SubA2Frame.hTxc (Circumstances.labels D)) E.color
  have hlen : actual.length = 13 := by
    simp [actual, S, fixedRows, firstRows, secondRows]
  let a := enumerate (label P) (R.blockAt 0).1
  let b := enumerate (label P) (R.blockAt 1).1
  let c := enumerate (label P) (R.blockAt 2).1
  let d := enumerate (label P) E.T.1
  let suf := [a, b, c, d]
  have henc (i : Fin 3) := enumerate_encodes (label P) (R.blockAt i).1
  have hed := enumerate_encodes (label P) E.T.1
  have hs : List.Forall₂ (Encodes (label P)) suf (S.map Subtype.val) :=
    .cons (henc 0) (.cons (henc 1) (.cons (henc 2) (.cons hed .nil)))
  have hbnd (i : Fin 3) := all_below_x K.free.points_x (R.avoidsX i)
  have hbound : ∀ s ∈ suf, ∀ n ∈ s, n < 11 := by
    intro s hS n hn
    simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, rfl⟩ := (henc 0 n).mp hn
      exact hbnd 0 v hv
    · obtain ⟨v, hv, rfl⟩ := (henc 1 n).mp hn
      exact hbnd 1 v hv
    · obtain ⟨v, hv, rfl⟩ := (henc 2 n).mp hn
      exact hbnd 2 v hv
    · obtain ⟨v, hv, rfl⟩ := (hed n).mp hn
      exact E.below v hv
  have havoid (i : Fin 3) : i.val ∉ enumerate (label P) (R.blockAt i).1 := by
    have hw : P.W (Fin.castAdd 2 i) ∉ (R.blockAt i).1 := by
      rw [K.free.points_W]
      exact R.avoidsW i
    exact avoids_named_point (henc i) (P.label_W (by decide) (Fin.castAdd 2 i)) hw
  have hLin := linear_original_order D hN (pair_rows K).1 (pair_rows K).2
  have hAll := List.rel_append (List.rel_append (fixed_rows_encoding K) (fixed_pairs_encoding K)) hs
  have hlNum := family_mask_linear hAll hLin
  have hlNum' : (((raw K).1.map block ++ (raw K).2.map block) ++ suf.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0) := by simpa [List.map_append] using hlNum
  have hlin := C00OProof_OFixedEdges.add_x_edges (raw K) (raw_mem K) suf hbound hlNum'
  have hQsize : (R.blockAt 0).1.card = 4 := R.first_is_quad.symm ▸ hq
  obtain ⟨state, hstate, hAdm⟩ := C00OProof_GeneralTransport.admissible_of_linear true (raw K) a b c d
    (quad_of_encoding (henc 0) hQsize (hbnd 0))
    (triple_of_encoding (henc 1) (R.size_other 1 (by decide)) (hbnd 1))
    (triple_of_encoding (henc 2) (R.size_other 2 (by decide)) (hbnd 2))
    (triple_of_encoding hed E.size E.below)
    (havoid 0) (havoid 1) (havoid 2) E.avoidsThree E.avoidsFour
    E.present E.absent E.hasPresent E.lacksAbsent hlin
  let encoded := ((((state.fixed.push (block a).vertices).push (block b).vertices).push
    (block c).vertices).push (block d).vertices)
  have hstateFixed : state.fixed = ((raw K).1.map block |>.map Block.vertices).toArray := by
    change (unionEdges ((raw K).1.map block ++ ((raw K).2 ++ xEdges).map block)).map
      (fun f => ⟨((raw K).1.map block |>.map Block.vertices).toArray, f, true⟩) =
        some state at hstate
    generalize hval : unionEdges ((raw K).1.map block ++ ((raw K).2 ++ xEdges).map block) =
      result at hstate
    cases result with
    | none => simp at hstate
    | some value =>
      have he := Option.some.inj hstate
      exact congrArg State.fixed he.symm
  have hprefixEq : state.fixed = ((fixedRows K).map fun t => maskOf (label P) t.1).toArray := by
    rw [hstateFixed, masks_eq_of_family_encoding (fixed_rows_encoding K)]
    simp [List.map_map, Function.comp_def, maskOf, enumerate, P]
  have hfit : encoded = (actual.map fun t => maskOf (label P) t.1).toArray := by
    apply Array.toList_inj.mp
    simp [encoded, hprefixEq, actual, S, maskOf, a, b, c, d, enumerate]
  exact C00OProof_GeneralTransport.contradiction_of_colored_list D hcounts.2 (label P)
    actual hlen hN encoded hfit (C00OProof_SharedO.normalized_mode_color (raw_mem K) hstate hAdm)

end C00OProof_OFinish
end

open Finset
open private quadColors from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro D hc hcounts hfinal _ _ _ _ _ hquad
  obtain ⟨f, hf, hmem, _⟩ := hquad
  have hm : f ∈ quadColors D := hmem
  obtain ⟨Q, hQ, hfQ⟩ := mem_image.mp hm
  have hq : Q.1.card = 4 := (mem_filter.mp hQ).2
  have hf' := hfQ.symm ▸ hf
  exact C00OProof_OFinish.no_ordinary_quad D hc hfinal hcounts Q hq hf'

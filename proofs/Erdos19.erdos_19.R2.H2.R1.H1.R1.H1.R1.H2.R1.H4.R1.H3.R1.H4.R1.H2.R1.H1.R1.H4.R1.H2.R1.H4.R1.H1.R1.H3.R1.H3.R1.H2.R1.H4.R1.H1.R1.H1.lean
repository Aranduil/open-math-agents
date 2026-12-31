import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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

namespace C00F3Proof_NormalizeGeometry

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


private theorem cycle_values :
    ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      b = 1 + a ∧ c = 2 + a := by
  decide +kernel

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

end C00F3Proof_NormalizeGeometry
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
open C00F3Proof_NormalizeGeometry (Wset_eq Wset_card pairsInColor quadsInColor freeClassFull freeColorUsage freeColorFootprint freeClassOnlyWAssigned halfEquiv halfMap_mem oneW_of_free_triple threeClassWSlots threeClassWithPair otherBlock_is_triple)

namespace C00F3Proof_SlotFootprints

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

end C00F3Proof_SlotFootprints
end


section
/- When the two-block free color has no quad, its two triples are the
two halves of Y. Its assigned pairs cover W012 and one outer point. -/

open Finset C00F3Proof_SlotFootprints
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c finalSubcases colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (Wset_eq sameClass_Y_split otherBlock_is_triple pairsInColor)

namespace C00F3Proof_PlainTwoClass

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

end C00F3Proof_PlainTwoClass
end


section
/- The three-block color of the quad has no assigned pair. Its W
points are all three ordinary points and exactly one outer point. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private V B I Triples used csz cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.hx_not from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  Circumstances.labels oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (Wset_eq pairsInColor quadsInColor freeColorUsage freeColorFootprint otherBlock_is_triple proper_disjoint)
open C00F3Proof_SlotFootprints (card_ordinary_W every_ordinary_uses_free)

namespace C00F3Proof_F3Footprint

private structure Shape (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) where
  outer : V
  outer_mem : outer ∈ W34 D
  no_pair : pairsInColor D (Circumstances.c D Q) = ∅
  covering : (cblk (Circumstances.c D) (Circumstances.c D Q)).biUnion
    (fun T => T.1 ∩ (W D ∪ W34 D)) = insert outer (W D)

set_option maxHeartbeats 800000 in
theorem extract (D : Circumstances) (hn : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hf : Circumstances.c D Q ∈ F D) (h3 : csz (Circumstances.c D) (Circumstances.c D Q) = 3) :
    Nonempty (Shape D Q) := by
  let f := Circumstances.c D Q
  let use := fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v
  have hqOnly : quadsInColor D f = {Q} := by
    ext T
    rw [mem_singleton]
    constructor
    · intro hT
      have hT4 := (mem_filter.mp hT).2
      by_contra he
      have hT3 := otherBlock_is_triple D hn Q hq he
      omega
    · intro he
      subst T
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hq⟩
  have hno : pairsInColor D f = ∅ := by
    have hmass := freeColorUsage D hf
    change 3 * csz (Circumstances.c D) f + (quadsInColor D f).card +
      2 * (pairsInColor D f).card ≤ 11 at hmass
    rw [h3, hqOnly, card_singleton] at hmass
    exact card_eq_zero.mp (show (pairsInColor D f).card = 0 by omega)
  have hwUse : ∀ v ∈ W D, use v := every_ordinary_uses_free D f hf
  have hfoot := freeColorFootprint D hf
  change 6 + ((W D).filter use).card + ((W34 D).filter use).card =
    3 * csz (Circumstances.c D) f + (quadsInColor D f).card + 2 * (pairsInColor D f).card at hfoot
  rw [filter_eq_self.mpr hwUse, card_ordinary_W D, h3, hqOnly, card_singleton, hno, card_empty] at hfoot
  have hcard : ((W34 D).filter use).card = 1 := by omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hcard
  have hvUse : v ∈ (W34 D).filter use := by rw [hv]; simp
  have large_of_use (w : V) (hw : use w) :
      ∃ T ∈ cblk (Circumstances.c D) f, w ∈ T.1 := by
    rcases mem_union.mp hw with ht | hp
    · obtain ⟨T, hvT, hTc⟩ := mem_tc.mp ht
      exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hvT⟩
    · obtain ⟨p, hpA, _, hpf⟩ := mem_pc.mp hp
      have hm : p ∈ pairsInColor D f := mem_filter.mpr ⟨hpA, hpf⟩
      rw [hno] at hm
      exact (notMem_empty _ hm).elim
  refine ⟨⟨v, (mem_filter.mp hvUse).1, hno, ?_⟩⟩
  ext w
  constructor
  · intro hw
    obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp hw
    have huse : use w := mem_union_left _ (mem_tc.mpr ⟨T, (mem_inter.mp hwT).1, (mem_filter.mp hT).2⟩)
    rcases mem_union.mp (mem_inter.mp hwT).2 with hwW | hw34
    · exact mem_insert_of_mem hwW
    · have hh : w ∈ (W34 D).filter use := mem_filter.mpr ⟨hw34, huse⟩
      rw [hv, mem_singleton] at hh
      exact mem_insert.mpr (Or.inl hh)
  · intro hw
    rcases mem_insert.mp hw with he | hw
    · subst w
      obtain ⟨T, hT, hvT⟩ := large_of_use v (mem_filter.mp hvUse).2
      exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hvT, mem_union_right _ (mem_filter.mp hvUse).1⟩⟩
    · obtain ⟨T, hT, hwT⟩ := large_of_use w (hwUse w hw)
      exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hwT, mem_union_left _ hw⟩⟩

theorem slot_cardinality (D : Circumstances) {f : I} (hf : f ∈ F D)
    (L R : B) (hYR : Y D = L ∪ R) (hd : Disjoint L R)
    (T : ↑(Triples (Circumstances.M D))) (ht : T ∈ cblk (Circumstances.c D) f)
    (hL : (T.1 ∩ L).card = 1) (hR : (T.1 ∩ R).card = 1) :
    2 + (T.1 ∩ (W D ∪ W34 D)).card = T.1.card := by
  have hf3 : f ≠ i3 D := fun he => (mem_sdiff.mp hf).2 (mem_insert.mpr (Or.inl he))
  have hx : Circumstances.x D ∉ T.1 := SubA2Frame.hx_not (Circumstances.labels D) f hf3 T ht
  have hW : W D ∪ W34 D = (univ : B) \ insert (Circumstances.x D) (Y D) := Wset_eq D
  have hdisj : Disjoint (T.1 ∩ Y D) (T.1 ∩ (W D ∪ W34 D)) := by
    apply disjoint_left.mpr
    intro v hvY hvW
    rw [hW] at hvW
    exact (mem_sdiff.mp (mem_inter.mp hvW).2).2 (mem_insert_of_mem (mem_inter.mp hvY).2)
  have he : (T.1 ∩ Y D) ∪ (T.1 ∩ (W D ∪ W34 D)) = T.1 := by
    ext v
    constructor
    · exact fun hv => (mem_union.mp hv).elim (fun h => (mem_inter.mp h).1)
        (fun h => (mem_inter.mp h).1)
    · intro hv
      by_cases hy : v ∈ Y D
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hy⟩)
      · have hvx : v ≠ Circumstances.x D := fun he => hx (he ▸ hv)
        have hvW : v ∈ W D ∪ W34 D := by
          rw [hW]
          exact mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hy]⟩
        exact mem_union_right _ (mem_inter.mpr ⟨hv, hvW⟩)
  have hY2 : (T.1 ∩ Y D).card = 2 := by
    rw [hYR, inter_union_distrib_left,
      card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), hL, hR]
  rw [← hY2, ← card_union_of_disjoint hdisj, he]

end C00F3Proof_F3Footprint
end


section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00F3Proof_NormalizedCertificate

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem triples_eq : triples = (triplesFrom (List.range 11)).map block := by
  decide +kernel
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem quads_eq : quads = (quadsFrom (List.range 11)).map block := by
  decide +kernel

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

set_option maxRecDepth 4096 in
private theorem requirements_eq : requirements = colorings.map required := by
  decide +kernel

private def fitPairs (vs : Array Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun (i, j) => disjoint (getElem! vs (i)) (getElem! vs (j))

private theorem colorsRange : colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((getElem! c (i)) < 6))) = true := by decide +kernel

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

end C00F3Proof_NormalizedCertificate
end


section
/- Encode the optional assigned pair of a free color with three triples
when the two-block free color has no quad. -/

open C00F3Proof_NormalizedCertificate
open C00F3Proof_NormalizedCertificate (W W012 W34 shifts permutations3 associate Tx rawOutside ordinarySlots SlotChoice)

namespace C00F3Proof_OutsideRaw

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

private theorem choice_mem : ∀ q : PairChoice, goodPair q → choice q ∈ ordinarySlots := by
  decide +kernel

private theorem shift_mem : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := by
  decide +kernel

private theorem inner_mem : ∀ j : Fin 3, j.val ∈ W012 := by
  decide +kernel

private theorem outer_mem : ∀ r : Fin 5, r = 3 ∨ r = 4 → r.val ∈ W34 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem first_slots :
    ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a < b → b < c →
      slots a b c = (choice q).1 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem second_slots :
    ∀ (q : PairChoice) (a b c : Fin 5), goodPair q →
      allowed q a → allowed q b → allowed q c → a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 (choice q).1 := by
  decide +kernel

private def layoutO (u v : PairChoice) (a b c d e f : Fin 5) (k j : Fin 3) (r : Fin 5) : Raw :=
  (associate (slots a b c) 0 ++ associate (slots d e f) k.val ++
    [[5, 6, 7], [8, 9, 10], Tx],
   (choice u).2 ++ (choice v).2 ++ [[j.val, r.val], W012.erase j.val])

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

end C00F3Proof_OutsideRaw
end


section
/- The twelve sorted slot lists for the free three-block quad case.
The membership proof in C00F3Proof_F3Raw checks these finite choices. -/

open C00F3Proof_NormalizedCertificate
open C00F3Proof_NormalizedCertificate (W012 W34 shifts permutations3 associate Tx ordinarySlots SlotChoice)

namespace C00F3Proof_F3FiniteLayouts

private def quadChoices : List SlotChoice := [
  ([[0, 1], [2], [3]], []),
  ([[0, 2], [1], [3]], []),
  ([[0, 3], [1], [2]], []),
  ([[0], [1, 2], [3]], []),
  ([[0], [1, 3], [2]], []),
  ([[0], [1], [2, 3]], []),
  ([[0, 1], [2], [4]], []),
  ([[0, 2], [1], [4]], []),
  ([[0, 4], [1], [2]], []),
  ([[0], [1, 2], [4]], []),
  ([[0], [1, 4], [2]], []),
  ([[0], [1], [2, 4]], [])
]

private def f3Layouts : List Raw :=
  quadChoices.flatMap fun (a, ea) =>
    ordinarySlots.flatMap fun (b, eb) =>
      shifts.flatMap fun shift =>
        (permutations3 b).flatMap fun vs =>
          W34.flatMap fun r =>
            W012.map fun u =>
              (associate a 0 ++ associate vs shift ++ [[5, 6, 7], [8, 9, 10], Tx],
                ea ++ eb ++ [[u, r], W012.erase u])

end C00F3Proof_F3FiniteLayouts
end


section
/- The first free color has one doubled W slot and two singleton slots.
Their increasing first indices give the order used by the F3 checker. -/

open C00F3Proof_NormalizedCertificate C00F3Proof_F3FiniteLayouts
open C00F3Proof_NormalizedCertificate (W012 W34 shifts permutations3 associate Tx ordinarySlots)
open C00F3Proof_OutsideRaw (choice_mem shift_mem inner_mem outer_mem second_slots)

namespace C00F3Proof_F3Raw

private def groupAt (a b c d : Fin 5) (i : Fin 3) : List Nat :=
  if i = 0 then [a.val, b.val] else if i = 1 then [c.val] else [d.val]

private def goodOuter (r : Fin 5) : Prop := r = 3 ∨ r = 4

private def coversFour (r a b c d : Fin 5) : Prop :=
  ∀ i : Fin 5, i ∈ [a, b, c, d] ↔ i ∈ [0, 1, 2, r]

private instance (r : Fin 5) : Decidable (goodOuter r) := by unfold goodOuter; infer_instance

private instance (r a b c d : Fin 5) : Decidable (coversFour r a b c d) := by
  unfold coversFour
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem sorted_groups_three :
    ∀ (a b c d : Fin 5) (i j k : Fin 3),
      a < b → coversFour 3 a b c d → i ≠ j → i ≠ k → j ≠ k →
      (groupAt a b c d i).head! < (groupAt a b c d j).head! →
      (groupAt a b c d j).head! < (groupAt a b c d k).head! →
      ([groupAt a b c d i, groupAt a b c d j, groupAt a b c d k], []) ∈ quadChoices := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem sorted_groups_four :
    ∀ (a b c d : Fin 5) (i j k : Fin 3),
      a < b → coversFour 4 a b c d → i ≠ j → i ≠ k → j ≠ k →
      (groupAt a b c d i).head! < (groupAt a b c d j).head! →
      (groupAt a b c d j).head! < (groupAt a b c d k).head! →
      ([groupAt a b c d i, groupAt a b c d j, groupAt a b c d k], []) ∈ quadChoices := by
  decide +kernel

theorem sorted_groups_mem (r a b c d : Fin 5) (i j k : Fin 3)
    (hr : goodOuter r) (hab : a < b) (hcover : coversFour r a b c d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : (groupAt a b c d i).head! < (groupAt a b c d j).head!)
    (h2 : (groupAt a b c d j).head! < (groupAt a b c d k).head!) :
    ([groupAt a b c d i, groupAt a b c d j, groupAt a b c d k], []) ∈ quadChoices := by
  rcases hr with rfl | rfl
  · exact sorted_groups_three a b c d i j k hab hcover hij hik hjk h1 h2
  · exact sorted_groups_four a b c d i j k hab hcover hij hik hjk h1 h2

private def layout (first : List (List Nat)) (p : C00F3Proof_OutsideRaw.PairChoice)
    (a b c : Fin 5) (shift j : Fin 3) (outer : Fin 5) : Raw :=
  (associate first 0 ++ associate (C00F3Proof_OutsideRaw.slots a b c) shift.val ++
    [[5, 6, 7], [8, 9, 10], Tx],
   (C00F3Proof_OutsideRaw.choice p).2 ++ [[j.val, outer.val], W012.erase j.val])

theorem layout_mem (first : List (List Nat)) (p : C00F3Proof_OutsideRaw.PairChoice)
    (a b c : Fin 5) (shift j : Fin 3) (outer : Fin 5)
    (hfirst : (first, []) ∈ quadChoices) (hp : C00F3Proof_OutsideRaw.goodPair p)
    (hshift : shift ≠ 0) (hOuter : goodOuter outer)
    (ha : C00F3Proof_OutsideRaw.allowed p a) (hb : C00F3Proof_OutsideRaw.allowed p b)
    (hc : C00F3Proof_OutsideRaw.allowed p c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    layout first p a b c shift j outer ∈ f3Layouts := by
  unfold f3Layouts
  refine List.mem_flatMap.mpr ⟨(first, []), ?_, ?_⟩
  · exact hfirst
  refine List.mem_flatMap.mpr ⟨C00F3Proof_OutsideRaw.choice p, choice_mem p hp, ?_⟩
  refine List.mem_flatMap.mpr ⟨shift.val, shift_mem shift hshift, ?_⟩
  refine List.mem_flatMap.mpr
    ⟨C00F3Proof_OutsideRaw.slots a b c, second_slots p a b c hp ha hb hc hab hac hbc, ?_⟩
  refine List.mem_flatMap.mpr ⟨outer.val, outer_mem outer hOuter, ?_⟩
  exact List.mem_map.mpr ⟨j.val, inner_mem j, rfl⟩

end C00F3Proof_F3Raw
end


section
namespace C00F3Proof_LabelParts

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

private theorem roleIndex_W : ∀ i : Fin 5, (roleIndex (.inl i)).val = i.val := by
  decide +kernel

private theorem roleIndex_Y0 :
    ∀ i : Fin 3, (roleIndex (.inr (.inl i))).val = 5 + i.val := by
  decide +kernel

private theorem roleIndex_Y1 :
    ∀ i : Fin 3, (roleIndex (.inr (.inr (.inl i)))).val = 8 + i.val := by
  decide +kernel

theorem Parts.label_W [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 5) : (p.label h (p.W i)).val = i.val :=
  (congrArg Fin.val (p.label_point h (.inl i))).trans (roleIndex_W i)

theorem Parts.label_Y0 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y0 i)).val = 5 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inl i)))).trans (roleIndex_Y0 i)

theorem Parts.label_Y1 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y1 i)).val = 8 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inl i))))).trans (roleIndex_Y1 i)

theorem Parts.label_x [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    (p.label h p.x).val = 11 :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inr 0))))).trans (by decide +kernel)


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

end C00F3Proof_LabelParts
end


section
/- Point labels with the selected W012 vertex at zero. -/

open Finset
open E19H4Absorb7Pd9
open private V B nb remaining from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x Circumstances.M Circumstances.A from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW ordinaryColor outerW rootedW WbyGroup rootedW_mem Wset_eq Wset_card)

namespace C00F3Proof_W012Labels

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
    (hLR : Disjoint L R) : C00F3Proof_LabelParts.Parts V := by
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

end C00F3Proof_W012Labels
end


section
/- Give the outer quad point label 3 and keep the ordinary point
labels in their original order. -/

open Finset E19H4Absorb7Pd9
open private V B from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW outerW ordinaryW_mem outerW_mem WbyGroup WbyGroup_injective Wset_eq Wset_card)
open C00F3Proof_W012Labels (y_not_x)

namespace C00F3Proof_W34Labels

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
    (hLR : Disjoint L R) : C00F3Proof_LabelParts.Parts V := by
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

end C00F3Proof_W34Labels
end


section
/- Index the W point of each triple by the fixed five-point labeling.
The first free color uses these indices in increasing order. -/

open Finset
open private V B I cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (rootedW ordinaryW)
open C00F3Proof_W012Labels (rootedWEquiv rootedZero)

namespace C00F3Proof_W012SlotOrder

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
  (finCongr h.symm).trans (C00F3Proof_LabelParts.sortedByKey e)

theorem sortedThree_strict {α : Type} [Fintype α] (e : α ↪ Fin 5)
    (h : Fintype.card α = 3) : StrictMono (fun i => e (sortedThree e h i)) := by
  intro i j hij
  exact C00F3Proof_LabelParts.sortedByKey_strict e
    (show (finCongr h.symm) i < (finCongr h.symm) j from hij)

end C00F3Proof_W012SlotOrder
end


section
/- Number the quad color's four W points and sort its three slots
by their first point. -/

open Finset C00F3Proof_W012SlotOrder C00F3Proof_F3Footprint C00F3Proof_F3Raw
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F W W34 Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW outerW rootedW rootedW_mem ordinaryW_mem proper_disjoint otherBlock_is_triple)
open C00F3Proof_W012Labels (chooseRoot rootedOrdinary rootedOuter)
open C00F3Proof_F3FiniteLayouts (quadChoices)
open C00F3Proof_W34Labels (chooseOuter)

namespace C00F3Proof_F3SlotRows

private structure Slots (D : Circumstances) (root : Fin 3) (Q : ↑(Triples (Circumstances.M D))) where
  order : Fin 3 ≃ ↥(cblk (Circumstances.c D) (Circumstances.c D Q))
  row : Fin 3 → List Nat
  bounds : ∀ i, ∀ n ∈ row i, n < 5
  point_mem : ∀ i (j : Fin 5), j.val ∈ row i ↔ rootedW D root j ∈ (order i).1.1
  good_rows : ([row 0, row 1, row 2], []) ∈ quadChoices

private theorem index_mem_ordinary (D : Circumstances) (root : Fin 3) (i : Fin 5) :
    rootedW D root i ∈ W D ↔ i ∈ ([0, 1, 2] : List (Fin 5)) := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := chooseRoot D hi
    let k := Equiv.swap 0 root j
    have hk : rootedW D root (Fin.castAdd 2 k) = ordinaryW D j := by
      rw [rootedOrdinary]
      change ordinaryW D (Equiv.swap 0 root (Equiv.swap 0 root j)) = ordinaryW D j
      rw [Equiv.swap_apply_self]
    have he := (rootedW D root).injective (hj.symm.trans hk.symm)
    rw [he]
    exact (by decide +kernel : ∀ j : Fin 3, Fin.castAdd 2 j ∈ ([0, 1, 2] : List (Fin 5))) k
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · change rootedW D root (Fin.castAdd 2 (0 : Fin 3)) ∈ W D
      rw [rootedOrdinary]
      exact ordinaryW_mem D _
    · change rootedW D root (Fin.castAdd 2 (1 : Fin 3)) ∈ W D
      rw [rootedOrdinary]
      exact ordinaryW_mem D _
    · change rootedW D root (Fin.castAdd 2 (2 : Fin 3)) ∈ W D
      rw [rootedOrdinary]
      exact ordinaryW_mem D _

set_option maxHeartbeats 1200000 in
theorem extract (D : Circumstances) (root : Fin 3) (hn : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hf : Circumstances.c D Q ∈ F D) (h3 : csz (Circumstances.c D) (Circumstances.c D Q) = 3)
    (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R)
    (hL : ∀ T ∈ cblk (Circumstances.c D) (Circumstances.c D Q), (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) (Circumstances.c D Q), (T.1 ∩ R).card = 1) :
    Nonempty (Slots D root Q) := by
  let f := Circumstances.c D Q
  let C := cblk (Circumstances.c D) f
  let Wtot := W D ∪ W34 D
  obtain ⟨K⟩ := C00F3Proof_F3Footprint.extract D hn Q hq hf h3
  have hQ : Q ∈ C := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hC' : (C.erase Q).card = 2 := by
    rw [card_erase_of_mem hQ, show C.card = 3 from h3]
  obtain ⟨U, V', hUV, hC⟩ := card_eq_two.mp hC'
  have hUe : U ∈ C.erase Q := by rw [hC]; simp
  have hVe : V' ∈ C.erase Q := by rw [hC]; simp
  have hU : U ∈ C := (mem_erase.mp hUe).2
  have hV : V' ∈ C := (mem_erase.mp hVe).2
  have hUQ := (mem_erase.mp hUe).1
  have hVQ := (mem_erase.mp hVe).1
  have hct : C = {Q, U, V'} := by rw [← insert_erase hQ, hC]
  have hWcard (T : ↑(Triples (Circumstances.M D))) (ht : T ∈ C) :
      2 + (T.1 ∩ Wtot).card = T.1.card :=
    slot_cardinality D hf L R hYR hLR T ht (hL T ht) (hR T ht)
  have hcu : U.1.card = 3 := otherBlock_is_triple D hn Q hq hUQ
  have hcv : V'.1.card = 3 := otherBlock_is_triple D hn Q hq hVQ
  have hQw : (Q.1 ∩ Wtot).card = 2 := by have h := hWcard Q hQ; omega
  have hUw : (U.1 ∩ Wtot).card = 1 := by have h := hWcard U hU; omega
  have hVw : (V'.1 ∩ Wtot).card = 1 := by have h := hWcard V' hV; omega
  obtain ⟨a, b, hab, haQ⟩ := card_eq_two.mp hQw
  obtain ⟨c, hcU⟩ := card_eq_one.mp hUw
  obtain ⟨d, hdV⟩ := card_eq_one.mp hVw
  have haQ' : a ∈ Q.1 ∩ Wtot := by rw [haQ]; simp
  have hbQ' : b ∈ Q.1 ∩ Wtot := by rw [haQ]; simp
  have hcU' : c ∈ U.1 ∩ Wtot := by rw [hcU]; simp
  have hdV' : d ∈ V'.1 ∩ Wtot := by rw [hdV]; simp
  have hCover := K.covering
  change C.biUnion (fun T => T.1 ∩ Wtot) = insert K.outer (W D) at hCover
  rw [hct, biUnion_insert, biUnion_insert, singleton_biUnion, haQ, hcU, hdV] at hCover
  have hCover' : ({a, b} ∪ {c} ∪ {d} : B) = insert K.outer (W D) := by
    ext v
    have hv := Finset.ext_iff.mp hCover v
    simp only [mem_union, mem_insert, mem_singleton] at hv ⊢
    tauto
  let ai := pointIndex D root a (mem_inter.mp haQ').2
  let bi := pointIndex D root b (mem_inter.mp hbQ').2
  let ci := pointIndex D root c (mem_inter.mp hcU').2
  let di := pointIndex D root d (mem_inter.mp hdV').2
  have ha : rootedW D root ai = a := pointIndex_to_point D root a (mem_inter.mp haQ').2
  have hb : rootedW D root bi = b := pointIndex_to_point D root b (mem_inter.mp hbQ').2
  have hc : rootedW D root ci = c := pointIndex_to_point D root c (mem_inter.mp hcU').2
  have hd : rootedW D root di = d := pointIndex_to_point D root d (mem_inter.mp hdV').2
  have hab' : ai ≠ bi := fun h => hab (ha.symm.trans ((congrArg (rootedW D root) h).trans hb))
  let a' := min ai bi
  let b' := max ai bi
  have hlt : a' < b' := by
    rcases lt_or_gt_of_ne hab' with hl | hl
    · simpa [a', b', min_eq_left hl.le, max_eq_right hl.le] using hl
    · simpa [a', b', min_eq_right hl.le, max_eq_left hl.le] using hl
  have hQrows : ({rootedW D root a', rootedW D root b'} : B) = Q.1 ∩ Wtot := by
    rw [haQ]
    rcases lt_or_gt_of_ne hab' with hl | hl
    · simp [a', b', min_eq_left hl.le, max_eq_right hl.le, ha, hb]
    · simp [a', b', min_eq_right hl.le, max_eq_left hl.le, ha, hb, Finset.pair_comm]
  obtain ⟨r, hr⟩ := chooseOuter D K.outer_mem
  let ri := Fin.natAdd 3 r
  have hri : rootedW D root ri = K.outer := by rw [rootedOuter, hr]
  have hrCode : goodOuter ri := by unfold goodOuter; fin_cases r <;> decide
  have hCoverCode : coversFour ri a' b' ci di := by
    intro i
    have hk : i = a' ∨ i = b' ∨ i = ci ∨ i = di ↔
        rootedW D root i ∈ ({rootedW D root a', rootedW D root b'} ∪ {c} ∪ {d} : B) := by
      rw [← hc, ← hd]
      simp only [mem_union, mem_insert, mem_singleton, (rootedW D root).injective.eq_iff]
      tauto
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rw [hk, hQrows, haQ, hCover']
    rw [mem_insert, ← hri, (rootedW D root).injective.eq_iff, index_mem_ordinary]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    change (i = ri ∨ i = 0 ∨ i = 1 ∨ i = 2) ↔ (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = ri)
    constructor
    · rintro (hi | hi | hi | hi)
      · exact Or.inr (Or.inr (Or.inr hi))
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
    · rintro (hi | hi | hi | hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
      · exact Or.inl hi
  let T : Fin 3 → ↥C := ![⟨Q, hQ⟩, ⟨U, hU⟩, ⟨V', hV⟩]
  have hTi : Function.Injective T := by
    intro i j he
    have he' := congrArg (fun t : ↥C => t.1) he
    fin_cases i <;> fin_cases j <;>
      simp [T, hUQ, hVQ, hUV, hUQ.symm, hVQ.symm, hUV.symm] at he' ⊢
  let e := Equiv.ofBijective T
    ((Fintype.bijective_iff_injective_and_card T).mpr ⟨hTi, by rw [Fintype.card_fin, Fintype.card_coe]; exact h3.symm⟩)
  let keyFn : Fin 3 → Fin 5 := ![a', ci, di]
  have hfSlot (i j : Fin 3) (hij : i ≠ j)
      (hv : rootedW D root (keyFn i) ∈ (T i).1.1)
      (hw : rootedW D root (keyFn j) ∈ (T j).1.1) : keyFn i ≠ keyFn j := by
    intro he
    have hne : (T i).1 ≠ (T j).1 := fun h => hij (hTi (Subtype.ext h))
    exact disjoint_left.mp (proper_disjoint D (T i).2 (T j).2 hne) hv (he.symm ▸ hw)
  have hKeyMem (i : Fin 3) : rootedW D root (keyFn i) ∈ (T i).1.1 := by
    fin_cases i
    · have hh : rootedW D root a' ∈ Q.1 ∩ Wtot := by rw [← hQrows]; simp
      exact (mem_inter.mp hh).1
    · change rootedW D root ci ∈ U.1
      rw [hc]
      exact (mem_inter.mp hcU').1
    · change rootedW D root di ∈ V'.1
      rw [hd]
      exact (mem_inter.mp hdV').1
  have hKi : Function.Injective keyFn :=
    fun i j he => by by_contra h; exact hfSlot i j h (hKeyMem i) (hKeyMem j) he
  let key : Fin 3 ↪ Fin 5 := ⟨keyFn, hKi⟩
  let order := sortedThree key (by decide)
  let row := fun i => groupAt a' b' ci di (order i)
  have hSort := sortedThree_strict key (by decide : Fintype.card (Fin 3) = 3)
  have keyHead (i : Fin 3) : (groupAt a' b' ci di i).head! = (key i).val := by fin_cases i <;> rfl
  have hrows : ([row 0, row 1, row 2], []) ∈ quadChoices := by
    apply sorted_groups_mem ri a' b' ci di _ _ _ hrCode hlt hCoverCode
    · exact fun he => (by decide : (0 : Fin 3) ≠ 1) (order.injective he)
    · exact fun he => (by decide : (0 : Fin 3) ≠ 2) (order.injective he)
    · exact fun he => (by decide : (1 : Fin 3) ≠ 2) (order.injective he)
    · rw [keyHead, keyHead]
      exact hSort (by decide : (0 : Fin 3) < 1)
    · rw [keyHead, keyHead]
      exact hSort (by decide : (1 : Fin 3) < 2)
  refine ⟨⟨order.trans e, row, ?_, ?_, hrows⟩⟩
  · intro i n hn
    change n ∈ groupAt a' b' ci di (order i) at hn
    have hh (k : Fin 3) (h : n ∈ groupAt a' b' ci di k) : n < 5 := by
      fin_cases k <;> simp [groupAt] at h
      · exact h.elim (fun h => h.symm ▸ a'.isLt) (fun h => h.symm ▸ b'.isLt)
      · exact h.symm ▸ ci.isLt
      · exact h.symm ▸ di.isLt
    exact hh _ hn
  · intro i j
    change j.val ∈ groupAt a' b' ci di (order i) ↔ rootedW D root j ∈ (T (order i)).1.1
    have hh (k : Fin 3) : j.val ∈ groupAt a' b' ci di k ↔ rootedW D root j ∈ (T k).1.1 := by
      have hw : rootedW D root j ∈ Wtot := rootedW_mem D root j
      fin_cases k
      · change j.val ∈ [a'.val, b'.val] ↔ rootedW D root j ∈ Q.1
        calc
          _ ↔ rootedW D root j ∈ ({rootedW D root a', rootedW D root b'} : B) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
              (rootedW D root).injective.eq_iff, Fin.val_inj]
          _ ↔ _ := by rw [hQrows, mem_inter]; simp only [hw, and_true]
      · change j.val ∈ [ci.val] ↔ rootedW D root j ∈ U.1
        calc
          _ ↔ rootedW D root j ∈ ({c} : B) := by
            rw [← hc]
            simp only [List.mem_cons, List.not_mem_nil, or_false, mem_singleton,
              (rootedW D root).injective.eq_iff, Fin.val_inj]
          _ ↔ _ := by rw [← hcU, mem_inter]; simp only [hw, and_true]
      · change j.val ∈ [di.val] ↔ rootedW D root j ∈ V'.1
        calc
          _ ↔ rootedW D root j ∈ ({d} : B) := by
            rw [← hd]
            simp only [List.mem_cons, List.not_mem_nil, or_false, mem_singleton,
              (rootedW D root).injective.eq_iff, Fin.val_inj]
          _ ↔ _ := by rw [← hdV, mem_inter]; simp only [hw, and_true]
    exact hh (order i)

end C00F3Proof_F3SlotRows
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
open C00F3Proof_NormalizeGeometry (Wset_eq Wset_card pairsInColor quadsInColor oneFromEachHalf freeClassOnlyWAssigned threeClassWithPair freeClassFull freeColorUsage quad_two_block_YSplit)

namespace C00F3Proof_W34Geometry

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

end C00F3Proof_W34Geometry
end


section
/- Index a three-triple free color whose assigned pair may lie anywhere
among the five W points. -/

open Finset E19H4Absorb7Pd9
open C00F3Proof_W012SlotOrder C00F3Proof_SlotFootprints
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.valid
  oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F W W34 Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW outerW outerW_mem rootedW rootedW_mem WbyGroup_injective WbyGroup pairsInColor freeClassOnlyWAssigned)
open C00F3Proof_W012Labels (chooseRoot rootedOrdinary rootedOuter)
open C00F3Proof_W34Geometry (pair_not_contained_in_W34)

namespace C00F3Proof_OrdinarySlotRows

private structure Slots (D : Circumstances) (root : Fin 3) (f : I) where
  pair : C00F3Proof_OutsideRaw.PairChoice
  good_pair : C00F3Proof_OutsideRaw.goodPair pair
  index : ↥(cblk (Circumstances.c D) f) ↪ Fin 5
  point_mem : ∀ T, rootedW D root (index T) ∈ T.1.1
  allowed : ∀ T, C00F3Proof_OutsideRaw.allowed pair (index T)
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
    ∃ a b : Fin 5, p = {rootedW D root a, rootedW D root b} ∧ C00F3Proof_OutsideRaw.goodPair (some (a, b)) := by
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
      C00F3Proof_OutsideRaw.goodPair (some (a, b)) := by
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

end C00F3Proof_OrdinarySlotRows
end


section
/- Order the two free classes by their common first half of Y.
Their second-half indices then differ by a nonzero shift. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00F3Proof_NormalizeGeometry (halfEquiv halfMap_mem matching matching_distinct relative_three_cycle)

namespace C00F3Proof_W012Matching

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

end C00F3Proof_W012Matching
end


section
/- Membership for the W012 layout obtained by normalizing its assigned
pairs, the two matchings, and the order of the first matching. -/

open C00F3Proof_NormalizedCertificate
open C00F3Proof_NormalizedCertificate (positivePartners shifts permutations3 associate Tx rawW012)

namespace C00F3Proof_W012Raw

private def allowed (u w : Fin 5) : Prop := w ≠ 0 ∧ w ≠ u

private instance (u w : Fin 5) : Decidable (allowed u w) := by
  unfold allowed
  infer_instance

private def slots (a b c : Fin 5) : List (List Nat) :=
  [[a.val], [b.val], [c.val]]

private theorem positivePartner : ∀ u : Fin 5, u ≠ 0 → u.val ∈ positivePartners := by
  decide +kernel

private theorem shiftOfNonzero : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem first_slots :
    ∀ u a b c : Fin 5, u ≠ 0 → allowed u a → allowed u b → allowed u c →
      a < b → b < c → slots a b c = (positivePartners.erase u.val).map List.singleton := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem second_slots :
    ∀ v a b c : Fin 5, v ≠ 0 → allowed v a → allowed v b → allowed v c →
      a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 ((positivePartners.erase v.val).map List.singleton) := by
  decide +kernel

private def layout (u v a b c d e f : Fin 5) (k : Fin 3) : Raw :=
  (associate (slots a b c) 0 ++ associate (slots d e f) k.val ++
    [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u.val], [0, v.val]])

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

end C00F3Proof_W012Raw
end


section
/- Extract the first six rows of the normalized W012 layout from the
two free colors, their two halves of Y, and their assigned pairs. -/

open Finset C00F3Proof_NormalizedCertificate C00F3Proof_W012Matching C00F3Proof_W012SlotOrder
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW rootedW ordinaryW_mem otherBlock_is_triple pairsInColor assignedPartners_at_W012_quad threeClassWSlots)
open C00F3Proof_W012Labels (frameParts rootedZero)
open C00F3Proof_NormalizedCertificate (rawW012)

namespace C00F3Proof_W012FreeLayout

private structure Layout (D : Circumstances) (root : Fin 3) (g j : I) (L R : B) where
  matching : IndexedMatchings D g j L R
  points : C00F3Proof_LabelParts.Parts V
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
  raw_mem : C00F3Proof_W012Raw.layout partnerG partnerJ (slotsG 0) (slotsG 1) (slotsG 2)
    (slotsJ 0) (slotsJ 1) (slotsJ 2) matching.shift ∈ rawW012

private theorem eq_triple_of_points (p : C00F3Proof_LabelParts.Parts V) (s : B) (hc : s.card = 3)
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
  have hmemb := C00F3Proof_W012Raw.layout_mem a b (A 0) (A 1) (A 2) (B' 0) (B' 1) (B' 2) M.shift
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

end C00F3Proof_W012FreeLayout
end


section
/- Identify the two blocks of the two-block free color and put their
quad point in the zero position of the W012 layout. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c oneQuadThirteen finalSubcases
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW rootedW Wset_eq sameClass_Y_split oneFromEachHalf free_three_classes quad_two_block_YSplit)
open C00F3Proof_W012Labels (chooseRoot rootedZero)

namespace C00F3Proof_W012Quad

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
  free : C00F3Proof_W012FreeLayout.Layout D root firstColor secondColor L R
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
  obtain ⟨M⟩ := C00F3Proof_W012FreeLayout.construct D h hcounts hf hg hj hgj h2 hg3 hj3 Q hq rfl root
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

end C00F3Proof_W012Quad
end


section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00F3Proof_NormalizedCertificate
open C00F3Proof_NormalizedCertificate (block edge_test fold_vertices_test mergeEdgeMasks_exists unionEdges triples quads triplesFrom quadsFrom triples_eq quads_eq eligible ordinaryAt extraClass disjoint xEdges mkState admissible admissible_mem)

namespace C00F3Proof_MaskBridge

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

private theorem low_three_bit : ∀ v : Fin 3, (7 : Nat).testBit v.val = true := by
  decide +kernel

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

end C00F3Proof_MaskBridge
end


section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00F3Proof_NormalizedCertificate C00F3Proof_MaskBridge
open C00F3Proof_NormalizedCertificate (block linear_masks triples quads)

namespace C00F3Proof_EncodedFamily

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

end C00F3Proof_EncodedFamily
end


section
/- Encode the two blocks in the distinguished color. -/

open Finset C00F3Proof_EncodedFamily
open private V B I Triples cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  colorSize finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W w0 w1 w2 i3 wCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW rootedW outerW proper_disjoint distinguishedExtra_shape)
open C00F3Proof_W012Labels (rootedOrdinary rootedOuter chooseRoot)

namespace C00F3Proof_W012Extra

private noncomputable def label (p : C00F3Proof_LabelParts.Parts V) : V ↪ Fin 12 :=
  (p.label (by decide)).toEmbedding

private theorem label_W (p : C00F3Proof_LabelParts.Parts V) (i : Fin 5) :
    (label p (p.W i)).val = i.val := p.label_W (by decide) i

private theorem label_x (p : C00F3Proof_LabelParts.Parts V) : (label p p.x).val = 11 :=
  p.label_x (by decide)

theorem avoids_named_point {p : C00F3Proof_LabelParts.Parts V} {s : B} {vs : List Nat}
    {u : V} {n : Nat} (he : Encodes (label p) vs s) (hn : (label p u).val = n)
    (hu : u ∉ s) : n ∉ vs := by
  intro h
  obtain ⟨v, hv, hvn⟩ := (he n).mp h
  have e := (label p).injective (Fin.ext (hvn.trans hn.symm))
  exact hu (e ▸ hv)

theorem label_outer₃ (D : Circumstances) (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) : (label p (SubA2Frame.w3 (Circumstances.labels D))).val = 3 := by
  have he : p.W 3 = SubA2Frame.w3 (Circumstances.labels D) := by
    rw [hp]
    exact rootedOuter D root 0
  rw [← he]
  exact label_W p 3

theorem label_outer₄ (D : Circumstances) (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) : (label p (SubA2Frame.w4 (Circumstances.labels D))).val = 4 := by
  have he : p.W 4 = SubA2Frame.w4 (Circumstances.labels D) := by
    rw [hp]
    exact rootedOuter D root 1
  rw [← he]
  exact label_W p 4

theorem tx_encoding (D : Circumstances) (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V)
    (hp : p.W = rootedW D root) (hx : p.x = Circumstances.x D) :
    Encodes (label p) [3, 4, 11] (SubA2Frame.Tx (Circumstances.labels D)).1 := by
  intro n
  have hx' : (label p (Circumstances.x D)).val = 11 := hx ▸ label_x p
  rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  rw [hx', label_outer₃ D root p hp, label_outer₄ D root p hp]
  tauto

theorem all_below_x {D : Circumstances} {p : C00F3Proof_LabelParts.Parts V} (hx : p.x = Circumstances.x D)
    {s : B} (hs : Circumstances.x D ∉ s) : ∀ v ∈ s, (label p v).val < 11 := by
  intro v hv
  have hlt := (label p v).isLt
  have he : (label p v).val ≠ 11 := by
    intro he
    have hvx : v = p.x := (label p).injective (Fin.ext (he.trans (label_x p).symm))
    exact hs ((hvx.trans hx) ▸ hv)
  omega

theorem covered_w_index (D : Circumstances) (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V)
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

private structure ExtraRow (D : Circumstances) (p : C00F3Proof_LabelParts.Parts V) where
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
    (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V) (hp : p.W = rootedW D root)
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

end C00F3Proof_W012Extra
end


section
/- The nine reserved pairs through label 11 share no pair with a block
that avoids label 11. The fixed block through 11 avoids the nine pairs. -/

open C00F3Proof_NormalizedCertificate
open C00F3Proof_NormalizedCertificate (rawW012 block xEdges Tx linear_masks disjoint)

namespace C00F3Proof_W012FixedEdges

private theorem raw_avoids_x_except_Tx :
    rawW012.all (fun r => (r.1 ++ r.2).all
      (fun vs => vs == Tx || vs.all (fun n => decide (n < 11)))) = true := by
  decide +kernel

private theorem Tx_avoids_x_edges :
    xEdges.all (fun e => disjoint (block Tx).edges (block e).edges) = true := by
  decide +kernel

private theorem x_pairwise :
    (xEdges.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  decide +kernel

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

end C00F3Proof_W012FixedEdges
end


section
/- The fixed rows of the W012 certificate encode nine actual large
blocks and two actual assigned pairs. -/

open Finset C00F3Proof_EncodedFamily C00F3Proof_NormalizedCertificate C00F3Proof_W012Extra
open private V B Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00F3Proof_NormalizedCertificate (associate Tx rawW012)
open C00F3Proof_W012Raw (slots)

namespace C00F3Proof_W012Rows

private abbrev QLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) :=
  C00F3Proof_W012Quad.QuadLayout D Q

private def raw {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : Raw :=
  let m := K.free
  C00F3Proof_W012Raw.layout m.partnerG m.partnerJ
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

private theorem encodes_triple (p : C00F3Proof_LabelParts.Parts V) (w : Fin 5) (a b : Fin 3) :
    Encodes (label p) [w.val, 5 + a.val, 8 + b.val] {p.W w, p.Y0 a, p.Y1 b} := by
  intro n
  have hw : (label p (p.W w)).val = w.val := p.label_W (by decide) w
  have ha : (label p (p.Y0 a)).val = 5 + a.val := p.label_Y0 (by decide) a
  have hb : (label p (p.Y1 b)).val = 8 + b.val := p.label_Y1 (by decide) b
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left, hw, ha, hb]
  tauto

private theorem encodes_pair (p : C00F3Proof_LabelParts.Parts V) (a b : Fin 5) :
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

private theorem half_encoding (p : C00F3Proof_LabelParts.Parts V) (k : Nat) {S : B}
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

end C00F3Proof_W012Rows
end


section
/- Label the quad color's three rows and the other three-block color's
rows by their shared two halves of Y. -/

open Finset C00F3Proof_EncodedFamily C00F3Proof_W012Matching C00F3Proof_W012Extra C00F3Proof_NormalizedCertificate
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.hx_not from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private F Y i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (rootedW otherBlock_is_triple)
open C00F3Proof_W012Labels (frameParts)
open C00F3Proof_W012FreeLayout (eq_triple_of_points)
open C00F3Proof_F3FiniteLayouts (f3Layouts)

namespace C00F3Proof_F3FreeLayout

private structure Layout (D : Circumstances) (root : Fin 3) (Q : ↑(Triples (Circumstances.M D)))
    (j : I) (L R : B) where
  matchings : IndexedMatchings D (Circumstances.c D Q) j L R
  points : C00F3Proof_LabelParts.Parts V
  points_W : points.W = rootedW D root
  points_x : points.x = Circumstances.x D
  points_L : ∀ i, points.Y0 i = (matchings.left i).1
  points_R : ∀ i, points.Y1 i = (matchings.right i).1
  firstSlot : Fin 3 → List Nat
  secondSlots : C00F3Proof_OrdinarySlotRows.Slots D root j
  first_encoding : ∀ i, Encodes (label points) (firstSlot i ++ [5 + i.val, 8 + i.val])
    (matchings.first i).1.1
  second_triples : ∀ i, (matchings.second i).1.1 =
    {points.W (secondSlots.index (matchings.second i)), points.Y0 i,
      points.Y1 (i + matchings.shift)}
  raw_mem : ∀ (k : Fin 3) (r : Fin 5), C00F3Proof_F3Raw.goodOuter r →
    C00F3Proof_F3Raw.layout [firstSlot 0, firstSlot 1, firstSlot 2] secondSlots.pair
      (secondSlots.index (matchings.second 0)) (secondSlots.index (matchings.second 1))
      (secondSlots.index (matchings.second 2)) matchings.shift k r ∈ f3Layouts

private theorem encode_one_row (p : C00F3Proof_LabelParts.Parts V) (T L R : B)
    (i : Fin 3) (w : List Nat) (hb : ∀ n ∈ w, n < 5)
    (hW : ∀ j : Fin 5, j.val ∈ w ↔ p.W j ∈ T)
    (hYL : ∀ j, p.Y0 j ∈ L) (hYR : ∀ j, p.Y1 j ∈ R)
    (hyL : T ∩ L = {p.Y0 i}) (hyR : T ∩ R = {p.Y1 i}) (hx : p.x ∉ T) :
    Encodes (label p) (w ++ [5 + i.val, 8 + i.val]) T := by
  intro n
  have hY0 (j : Fin 3) : (label p (p.Y0 j)).val = 5 + j.val := p.label_Y0 (by decide) j
  have hY1 (j : Fin 3) : (label p (p.Y1 j)).val = 8 + j.val := p.label_Y1 (by decide) j
  constructor
  · intro hn
    rcases List.mem_append.mp hn with hn | hn
    · let j : Fin 5 := ⟨n, hb n hn⟩
      exact ⟨p.W j, (hW j).mp hn, p.label_W (by decide) j⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · have hv : p.Y0 i ∈ T ∩ L := by rw [hyL]; simp
        exact ⟨p.Y0 i, (mem_inter.mp hv).1, hY0 i⟩
      · have hv : p.Y1 i ∈ T ∩ R := by rw [hyR]; simp
        exact ⟨p.Y1 i, (mem_inter.mp hv).1, hY1 i⟩
  · rintro ⟨v, hv, rfl⟩
    have hsur : Function.Surjective p.point :=
      ((Fintype.bijective_iff_injective_and_card p.point).mpr
        ⟨p.point_injective, by decide⟩).2
    obtain ⟨r, rfl⟩ := hsur v
    rcases r with j | j
    · change (label p (p.W j)).val ∈ w ++ _
      rw [show (label p (p.W j)).val = j.val from p.label_W (by decide) j]
      exact List.mem_append_left _ ((hW j).mpr hv)
    rcases j with j | j
    · change p.Y0 j ∈ T at hv
      have hh : p.Y0 j ∈ T ∩ L := mem_inter.mpr ⟨hv, hYL j⟩
      rw [hyL, mem_singleton] at hh
      obtain rfl := p.Y0.injective hh
      change (label p (p.Y0 j)).val ∈ w ++ _
      rw [hY0]
      simp
    rcases j with j | j
    · change p.Y1 j ∈ T at hv
      have hh : p.Y1 j ∈ T ∩ R := mem_inter.mpr ⟨hv, hYR j⟩
      rw [hyR, mem_singleton] at hh
      obtain rfl := p.Y1.injective hh
      change (label p (p.Y1 j)).val ∈ w ++ _
      rw [hY1]
      simp
    · exact (hx hv).elim

set_option maxHeartbeats 1000000 in
theorem construct (D : Circumstances) (h : finalSubcases D) (hn : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hg : Circumstances.c D Q ∈ F D) (hg3 : csz (Circumstances.c D) (Circumstances.c D Q) = 3)
    {j : I} (hj : j ∈ F D) (hj3 : csz (Circumstances.c D) j = 3)
    (hQj : Circumstances.c D Q ≠ j) (root : Fin 3)
    (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R) (hL : L.card = 3) (hR : R.card = 3)
    (gL : ∀ T ∈ cblk (Circumstances.c D) (Circumstances.c D Q), (T.1 ∩ L).card = 1)
    (gR : ∀ T ∈ cblk (Circumstances.c D) (Circumstances.c D Q), (T.1 ∩ R).card = 1)
    (jL : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ L).card = 1)
    (jR : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ R).card = 1) :
    Nonempty (Layout D root Q j L R) := by
  obtain ⟨G⟩ := C00F3Proof_F3SlotRows.extract D root hn Q hq hg hg3 L R hYR hLR gL gR
  obtain ⟨J⟩ := C00F3Proof_OrdinarySlotRows.extract D h hn hj hj3 Q hq hQj root L R hYR hLR jL jR
  obtain ⟨M, hM⟩ := indexed_matchings D hQj L R hLR gL gR jL jR
    (hg3.trans hL.symm) (hg3.trans hR.symm) (hj3.trans hL.symm) (hj3.trans hR.symm) G.order
  let P := frameParts D root M.left M.right
    (hYR.symm ▸ subset_union_left) (hYR.symm ▸ subset_union_right) hLR
  have hinj : Function.Injective (fun i => J.index (M.second i)) :=
    J.index.injective.comp M.second.injective
  refine ⟨⟨M, P, rfl, rfl, fun _ => rfl, fun _ => rfl, G.row, J, ?_, ?_, ?_⟩⟩
  · intro i
    let T := (M.first i).1
    have hT := (M.first i).2
    have hTT : (T.1 ∩ L).card = 1 := gL T hT
    have hTR : (T.1 ∩ R).card = 1 := gR T hT
    have hLi : P.Y0 i ∈ T.1 ∩ L := mem_inter.mpr ⟨M.first_left i, (M.left i).2⟩
    have hRi : P.Y1 i ∈ T.1 ∩ R := mem_inter.mpr ⟨M.first_right i, (M.right i).2⟩
    have hTL : T.1 ∩ L = {P.Y0 i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hLi) (by rw [hTT, card_singleton])).symm
    have hTR' : T.1 ∩ R = {P.Y1 i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hRi) (by rw [hTR, card_singleton])).symm
    have hfit (k : Fin 5) : k.val ∈ G.row i ↔ P.W k ∈ T.1 := by
      change k.val ∈ G.row i ↔ rootedW D root k ∈ (M.first i).1.1
      rw [hM]
      exact G.point_mem i k
    have hf0 : Circumstances.c D Q ≠ i3 D := fun he =>
      (mem_sdiff.mp hg).2 (mem_insert.mpr (Or.inl he))
    have hx : P.x ∉ T.1 := SubA2Frame.hx_not (Circumstances.labels D) _ hf0 T hT
    exact encode_one_row P T.1 L R i (G.row i) (G.bounds i) hfit
      (fun j => (M.left j).2) (fun j => (M.right j).2) hTL hTR' hx
  · intro i
    have hTc := (mem_filter.mp (M.second i).2).2
    have h3 := otherBlock_is_triple D hn Q hq (fun he => hQj (he ▸ hTc))
    exact eq_triple_of_points P _ h3 _ _ _ (J.point_mem (M.second i))
      (M.second_left i) (M.second_right i)
  · intro k r hr
    exact C00F3Proof_F3Raw.layout_mem _ J.pair _ _ _ _ k r G.good_rows J.good_pair M.shift_ne hr
      (J.allowed (M.second 0)) (J.allowed (M.second 1)) (J.allowed (M.second 2))
      (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he))
      (fun he => (by decide : (0 : Fin 3) ≠ 2) (hinj he))
      (fun he => (by decide : (1 : Fin 3) ≠ 2) (hinj he))

end C00F3Proof_F3FreeLayout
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
open C00F3Proof_NormalizeGeometry (ordinaryW ordinaryColor rootedW ordinaryColor_mem chosen_ordinary_pair ordinary_block_avoids_pair otherBlock_is_triple)
open C00F3Proof_W012Labels (rootedOrdinary)

namespace C00F3Proof_W012Ordinary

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

end C00F3Proof_W012Ordinary
end


section
/- Normalize the case with the quad in a three-block free color. -/

open Finset C00F3Proof_SlotFootprints
open private V B I Triples cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c colorSize finalSubcases oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open private SubA2Frame.hw34 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00F3Proof_NormalizeGeometry (ordinaryW outerW rootedW pairsInColor free_three_classes paletteSizes oneFromEachHalf)
open C00F3Proof_W012Labels (chooseRoot rootedOrdinary rootedOuter)
open C00F3Proof_W34Labels (chooseOuter)

namespace C00F3Proof_F3Quad

private structure Layout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) where
  root : Fin 3
  ordinary : C00F3Proof_W012Ordinary.Rows D root
  f : I
  j : I
  f_free : f ∈ F D
  j_free : j ∈ F D
  quad_ne_j : Circumstances.c D Q ≠ j
  quad_ne_f : Circumstances.c D Q ≠ f
  j_ne_f : j ≠ f
  plain : C00F3Proof_PlainTwoClass.Shape D f
  free : C00F3Proof_F3FreeLayout.Layout D root Q j plain.T.1 plain.U.1
  crossIndex : Fin 3
  outerIndex : Fin 5
  outer_ok : C00F3Proof_F3Raw.goodOuter outerIndex
  pair_shapes : pairsInColor D f =
    {(({free.points.W (Fin.castAdd 2 crossIndex), free.points.W outerIndex} : B), f),
      ((W D).erase (free.points.W (Fin.castAdd 2 crossIndex)), f)}

set_option maxHeartbeats 1000000 in
theorem extract (D : Circumstances) (hc : colorSize D = 2) (h : finalSubcases D)
    (hn : oneQuadThirteen D) (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q ∈ F D) (hQ3 : csz (Circumstances.c D) (Circumstances.c D Q) = 3) :
    Nonempty (Layout D Q) := by
  obtain ⟨R⟩ := C00F3Proof_W012Ordinary.extract D 0 hn Q hq hQf
  obtain ⟨_, f, hf, hf2, _⟩ := paletteSizes D h hc hn
  obtain ⟨g, hg, j, hj, hgj, hg3, hj3⟩ := free_three_classes D h
  have he : ∃ k ∈ F D, csz (Circumstances.c D) k = 3 ∧ Circumstances.c D Q ≠ k := by
    by_cases hqg : Circumstances.c D Q = g
    · exact ⟨j, hj, hj3, hqg.symm ▸ hgj⟩
    · exact ⟨g, hg, hg3, hqg⟩
  obtain ⟨k, hk, hk3, hQk⟩ := he
  have hQne : Circumstances.c D Q ≠ f := fun he => by rw [he, hf2] at hQ3; omega
  have hfk : f ≠ k := fun he => by rw [he, hk3] at hf2; omega
  obtain ⟨P⟩ := C00F3Proof_PlainTwoClass.extract D h hn hf hf2 Q hq hQne
  have hEqT : P.T.1 ∩ Y D = P.T.1 :=
    inter_eq_left.mpr (fun v hv => P.split_Y.symm ▸ mem_union_left _ hv)
  have hEqU : P.U.1 ∩ Y D = P.U.1 :=
    inter_eq_left.mpr (fun v hv => P.split_Y.symm ▸ mem_union_right _ hv)
  have hg1 := oneFromEachHalf D h hf hQf hQne.symm hQ3 P.distinct P.class_eq
  have hj1 := oneFromEachHalf D h hf hk hfk hk3 P.distinct P.class_eq
  rw [hEqT, hEqU] at hg1 hj1
  obtain ⟨M⟩ := C00F3Proof_F3FreeLayout.construct D h hn Q hq hQf hQ3 hk hk3 hQk 0
    P.T.1 P.U.1 P.split_Y P.disjoint P.first_size P.second_size
    (fun T ht => (hg1 T ht).1) (fun T ht => (hg1 T ht).2)
    (fun T ht => (hj1 T ht).1) (fun T ht => (hj1 T ht).2)
  have h34 : (W34 D).card = 2 := card_pair (SubA2Frame.hw34 (Circumstances.labels D))
  have hpos : 0 < ((W34 D).erase P.missingOuter).card := by
    rw [card_erase_of_mem P.missing_mem, h34]
    decide
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  obtain ⟨hvne, hv34⟩ := mem_erase.mp hv
  obtain ⟨i, hi⟩ := chooseOuter D hv34
  let o := Fin.natAdd 3 i
  have hvo : M.points.W o = v := by rw [M.points_W, rootedOuter, hi]
  obtain ⟨u, hu, hpair⟩ := pair_partition D f P.pair_card P.missing_mem hv34 hvne.symm P.pair_union
  obtain ⟨k', hk'⟩ := chooseRoot D hu
  have hku : M.points.W (Fin.castAdd 2 k') = u := by
    rw [M.points_W, rootedOrdinary, Equiv.swap_self]
    exact hk'
  have ho : C00F3Proof_F3Raw.goodOuter o := by unfold C00F3Proof_F3Raw.goodOuter; fin_cases i <;> decide
  refine ⟨⟨0, R, f, k, hf, hk, hQk, hQne, hfk.symm, P, M, k', o, ho, ?_⟩⟩
  rw [hku, hvo]
  exact hpair

end C00F3Proof_F3Quad
end


section
/- Encode the nine fixed large blocks and the assigned pairs when the
quad belongs to a three-block free color. -/

open Finset C00F3Proof_EncodedFamily C00F3Proof_NormalizedCertificate C00F3Proof_W012Extra
open private V B I Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W W34 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (ordinaryW ordinaryW_mem rootedW)
open C00F3Proof_W012Labels (rootedOrdinary)
open C00F3Proof_W012Rows (encodes_triple encodes_pair half_encoding half_mem)
open C00F3Proof_NormalizedCertificate (W012)
open C00F3Proof_F3FiniteLayouts (f3Layouts)

namespace C00F3Proof_F3Rows

private abbrev QLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) :=
  C00F3Proof_F3Quad.Layout D Q

private def raw {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : Raw :=
  let M := K.free.matchings
  let J := K.free.secondSlots
  C00F3Proof_F3Raw.layout [K.free.firstSlot 0, K.free.firstSlot 1, K.free.firstSlot 2] J.pair
    (J.index (M.second 0)) (J.index (M.second 1)) (J.index (M.second 2))
    M.shift K.crossIndex K.outerIndex

theorem raw_mem {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    raw K ∈ f3Layouts := K.free.raw_mem K.crossIndex K.outerIndex K.outer_ok

private def firstRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matchings.first i).1

private def secondRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matchings.second i).1

private def fixedRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  firstRows K ++ secondRows K ++ [K.plain.T, K.plain.U, SubA2Frame.Tx (Circumstances.labels D)]

private def optionalPair (p : C00F3Proof_LabelParts.Parts V) (q : C00F3Proof_OutsideRaw.PairChoice) : List B :=
  match q with
  | none => []
  | some (a, b) => [{p.W a, p.W b}]

private def freePairs {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : List B :=
  let P := K.free.points
  let u := P.W (Fin.castAdd 2 K.crossIndex)
  optionalPair P K.free.secondSlots.pair ++
    [{u, P.W K.outerIndex}, (W D).erase u]

theorem ordinary_w_encoding (D : Circumstances) (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V)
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
  have hg (i : Fin 3) := K.free.first_encoding i
  have hj (i : Fin 3) : Encodes (label P)
      [(K.free.secondSlots.index (M.second i)).val, 5 + i.val, 8 + (i + M.shift).val]
        (M.second i).1.1 := by
    rw [K.free.second_triples]
    exact encodes_triple P (K.free.secondSlots.index (M.second i)) i (i + M.shift)
  exact .cons (hg 0) (.cons (hg 1) (.cons (hg 2)
    (.cons (hj 0) (.cons (hj 1) (.cons (hj 2) (.cons (encoded_left K)
      (.cons (encoded_right K)
        (.cons (tx_encoding D K.root P K.free.points_W K.free.points_x) .nil))))))))

private theorem optional_encoding (p : C00F3Proof_LabelParts.Parts V) (q : C00F3Proof_OutsideRaw.PairChoice) :
    List.Forall₂ (Encodes (label p)) (C00F3Proof_OutsideRaw.choice q).2 (optionalPair p q) := by
  cases q with
  | none => exact .nil
  | some ab =>
    obtain ⟨a, b⟩ := ab
    exact .cons (encodes_pair p a b) .nil

private theorem erase_encoding (D : Circumstances) (root : Fin 3) (p : C00F3Proof_LabelParts.Parts V)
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
  exact List.rel_append (optional_encoding p K.free.secondSlots.pair)
    (.cons (encodes_pair p (Fin.castAdd 2 K.crossIndex) K.outerIndex)
      (.cons (erase_encoding D K.root p K.free.points_W K.crossIndex) .nil))

end C00F3Proof_F3Rows
end


section
/- The nine reserved pairs through label 11 share no pair with a block
that avoids label 11. The fixed block through 11 avoids the nine pairs. -/

open C00F3Proof_NormalizedCertificate C00F3Proof_F3FiniteLayouts
open C00F3Proof_NormalizedCertificate (block xEdges Tx linear_masks disjoint SlotChoice ordinarySlots shifts permutations3 associate W34 W012)

open C00F3Proof_W012FixedEdges (Tx_avoids_x_edges x_pairwise avoids_x_edge)

namespace C00F3Proof_F3FixedEdges

private def boundedSlots (s : SlotChoice) : Bool :=
  decide (s.1.length = 3) && (s.1 ++ s.2).all fun row => row.all (fun n => decide (n < 11))

private theorem quad_slots_bounded : quadChoices.all boundedSlots = true := by
  decide +kernel

private theorem ordinary_slots_bounded : ordinarySlots.all boundedSlots = true := by
  decide +kernel

private theorem transport_slot_bound {s : SlotChoice} (hs : boundedSlots s = true) :
    s.1.length = 3 ∧ ∀ vs ∈ s.1 ++ s.2, ∀ n ∈ vs, n < 11 := by
  obtain ⟨hlen, hball⟩ := Bool.and_eq_true_iff.mp hs
  exact ⟨of_decide_eq_true hlen, fun vs hv n hn =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hball vs hv) n hn)⟩

private theorem permutations3_perm {slots vs : List (List Nat)} (hv : vs ∈ permutations3 slots) :
    vs.Perm slots := by
  rcases slots with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
  all_goals simp only [permutations3, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.Perm.refl _
  · exact List.Perm.cons a (List.Perm.swap b c [])
  · exact List.Perm.swap a b [c]
  · exact (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])
  · exact (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
  · exact (List.Perm.swap b c [a]).trans ((List.Perm.cons b (List.Perm.swap a c [])).trans
      (List.Perm.swap a b [c]))

private theorem associate_below {slots : List (List Nat)} {shift : Nat}
    (hl : slots.length = 3) (hslots : ∀ b ∈ slots, ∀ i ∈ b, i < 11)
    {row : List Nat} (hr : row ∈ associate slots shift) (n : Nat) (hn : n ∈ row) : n < 11 := by
  obtain ⟨⟨ws, j⟩, hp, rfl⟩ := List.mem_map.mp hr
  rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨hj, rfl⟩ := hp
  rcases List.mem_append.mp hn with hws | ht
  · exact hslots _ (List.getElem_mem hj) n hws
  · have hmod := Nat.mod_lt (j + shift) (by decide : 0 < 3)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega

private theorem raw_avoids_x_except_Tx {r : Raw} (hr : r ∈ f3Layouts)
    {vs : List Nat} (hvs : vs ∈ r.1 ++ r.2) :
    vs = Tx ∨ ∀ n ∈ vs, n < 11 := by
  unfold f3Layouts at hr
  obtain ⟨⟨a, ea⟩, ha, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨⟨b, eb⟩, hb, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨shift, _, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨perm, hp, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hA, hab⟩ := transport_slot_bound (List.all_eq_true.mp quad_slots_bounded (a, ea) ha)
  obtain ⟨hB, hbb⟩ := transport_slot_bound (List.all_eq_true.mp ordinary_slots_bounded (b, eb) hb)
  have hPerm := permutations3_perm hp
  change vs ∈ (associate a 0 ++ associate perm shift ++ [[5, 6, 7], [8, 9, 10], Tx]) ++
      (ea ++ eb ++ [[u, w], W012.erase u]) at hvs
  rcases List.mem_append.mp hvs with hs | hs
  · rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inr (associate_below hA (fun row hm => hab row (List.mem_append_left _ hm)) hs)
      · exact Or.inr (associate_below (hPerm.length_eq.trans hB)
          (fun row hm => hbb row (List.mem_append_left _ (hPerm.mem_iff.mp hm))) hs)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inr (by intro n hn; simp at hn; omega)
      · exact Or.inr (by intro n hn; simp at hn; omega)
      · exact Or.inl rfl
  · rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inr (hab vs (List.mem_append_right _ hs))
      · exact Or.inr (hbb vs (List.mem_append_right _ hs))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · right
        intro n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · have h := List.mem_range.mp hu
          omega
        · simp only [W34, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> decide
      · right
        intro n hn
        have h := List.mem_range.mp (List.mem_of_mem_erase hn)
        omega

private theorem raw_compatible (r : Raw) (hr : r ∈ f3Layouts) (vs : List Nat)
    (hv : vs ∈ r.1 ++ r.2) (e : List Nat) (he : e ∈ xEdges) :
    (block vs).edges &&& (block e).edges = 0 := by
  rcases raw_avoids_x_except_Tx hr hv with hTx | hb
  · rw [hTx]
    exact beq_iff_eq.mp (List.all_eq_true.mp Tx_avoids_x_edges e he)
  · exact avoids_x_edge vs e hb he

theorem add_x_edges (r : Raw) (hr : r ∈ f3Layouts) (suffix : List (List Nat))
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

end C00F3Proof_F3FixedEdges
end


section
/- Check the fixed row pairs once for each coloring. Each extension
then checks only pairs that include an appended row. -/

open C00F3Proof_NormalizedCertificate
open C00F3Proof_NormalizedCertificate (requirements requirements_eq required fitPairs admissible)

namespace C00F3Proof_FastSuffixColor

private abbrev Req := List (Nat × Nat)

private def inPrefix (e : Nat × Nat) : Bool := decide (e.1 < 9 ∧ e.2 < 9)

private def prepare (fixed : Array Nat) (q : Req) : Bool × Req :=
  (fitPairs fixed (q.filter inPrefix), q.filter fun e => !inPrefix e)

private def checkSuffix : List (Bool × Req) → List (Array Nat) → Nat → Nat → Bool
  | _, [], n, _ => n == 0
  | reqs, x :: xs, n + 1, word =>
    match reqs[word &&& 15]? with
    | some (ok, suffix) => ok && fitPairs x suffix && checkSuffix reqs xs n (word >>> 4)
    | none => false
  | _, _ :: _, 0, _ => false

private def check (state : State) (count word : Nat) : Bool :=
  (state.fixed.size == 9) &&
    checkSuffix (requirements.map (prepare state.fixed)) (admissible state) count word

private theorem getElem!_push_prefix (fixed : Array Nat) (v i : Nat)
    (hi : i < fixed.size) : (fixed.push v)[i]! = (getElem! fixed (i)) := by
  rw [getElem!_pos (fixed.push v) i (by simpa only [Array.size_push] using Nat.lt_succ_of_lt hi),
    getElem!_pos fixed i hi, Array.getElem_push_lt hi]

private theorem prefix_unchanged {state : State} {xs : Array Nat} (h : state.fixed.size = 9)
    (hm : xs ∈ admissible state) : ∀ i < 9, (getElem! xs (i)) = state.fixed[i]! := by
  unfold admissible at hm
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
  split at hb
  · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hb
    split at hc
    · obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hc
      split at hd
      · obtain rfl := Option.some.inj hd
        intro i hi
        have hlt : i < state.fixed.size := by rwa [h]
        rw [getElem!_push_prefix _ _ _ (by simp only [Array.size_push]; omega),
          getElem!_push_prefix _ _ _ (by simp only [Array.size_push]; omega),
          getElem!_push_prefix _ _ _ (by simp only [Array.size_push]; omega),
          getElem!_push_prefix _ _ _ hlt]
      · simp at hd
    · simp at hc
  · simp at hb

private theorem transfer_fit {fixed xs : Array Nat} {q : Req}
    (h : ∀ i < 9, (getElem! xs (i)) = (getElem! fixed (i)))
    (hp : fitPairs fixed (q.filter inPrefix) = true)
    (hs : fitPairs xs (q.filter (fun e => !inPrefix e)) = true) :
    fitPairs xs q = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ hm
  by_cases he : inPrefix (a, b) = true
  · have hf := List.all_eq_true.mp hp (a, b) (List.mem_filter.mpr ⟨hm, he⟩)
    have hidx : a < 9 ∧ b < 9 := of_decide_eq_true he
    simpa only [h a hidx.1, h b hidx.2] using hf
  · exact List.all_eq_true.mp hs (a, b) (List.mem_filter.mpr ⟨hm, by simp [he]⟩)

private theorem sound_suffix {fixed xs : Array Nat} {forms : List (Array Nat)} {count word : Nat}
    (h : checkSuffix (requirements.map (prepare fixed)) forms count word = true)
    (hm : xs ∈ forms) (hp : ∀ i < 9, (getElem! xs (i)) = (getElem! fixed (i))) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  induction forms generalizing count word with
  | nil => simp at hm
  | cons a as ih =>
    cases count with
    | zero => simp [checkSuffix] at h
    | succ n =>
      simp only [checkSuffix, List.getElem?_map] at h
      cases hr : requirements[word &&& 15]? with
      | none => simp [hr] at h
      | some req =>
        simp only [hr, Option.map_some, prepare, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | htail
        · have hq : req ∈ requirements := List.mem_iff_getElem?.mpr ⟨_, hr⟩
          rw [requirements_eq] at hq
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
          exact ⟨c, hc, transfer_fit hp h.1.1 h.1.2⟩
        · exact ih h.2 htail

theorem sound {state : State} {xs : Array Nat} {count word : Nat}
    (h : check state count word = true) (hm : xs ∈ admissible state) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  obtain ⟨hsize, hs⟩ := Bool.and_eq_true_iff.mp h
  exact sound_suffix hs hm (prefix_unchanged (beq_iff_eq.mp hsize) hm)

end C00F3Proof_FastSuffixColor
end

section
/- Positive colorings for the F3 quad case. The point masks and
suffix checker are shared with the W012 certificate. -/

open C00F3Proof_NormalizedCertificate C00F3Proof_F3FiniteLayouts
open C00F3Proof_NormalizedCertificate (rawW34 rawOutside packState unpack mkState admissible checkSuffixes SlotChoice ordinarySlots shifts permutations3 W34 W012 associate Tx checked_suffix_color required fitPairs)

namespace C00F3Proof_SharedF3

private def packedStates : Array (Array Nat) := #[
  #[
    0x1001801c01a01d01781001261d41789af1030e001c0304882448908484252,
    0x1001801c01a01d01781001261d41791ad9030e001c0304882448908484252,
    0x1001801c01a01d01781001261d417a1ad9030e001c0304882448908484252,
    0x1001801c01a01d01781001261d51781ad5030e001c0304882448908484252,
    0x1001801c01a01d01781001261d61781ad5030e001c0304882448908484252,
    0x1001801c01a01d017810014a1d41799ad1030e001c0304882448908494242,
    0x1001801c01a01d017810014a1d41799ae1030e001c0304882448908494242,
    0x1001801c01a01d017810014a1d417b1ac9030e001c0304882448908494242,
    0x1001801c01a01d017810014a1d51791ac5030e001c0304882448908494242,
    0x1001801c01a01d017810014a1d61791ac5030e001c0304882448908494242,
    0x1001801c01a01d017810017a1d414b9ad1030e001c0310882448908494242,
    0x1001801c01a01d017810017a1d414b9ae1030e001c0310882448908494242,
    0x1001801c01a01d017810017a1d514b1ac5030e001c0310882448908494242,
    0x1001801c01a01d017810017a1d614b1ac5030e001c0310882448908494242,
    0x1001801c01a01d01781001921d51789ad1030e001c0304882448918484242,
    0x1001801c01a01d01781001921d51789ae1030e001c0304882448918484242,
    0x1001801c01a01d01781001921d51791ac9030e001c0304882448918484242,
    0x1001801c01a01d01781001921d517a1ac9030e001c0304882448918484242,
    0x1001801c01a01d01781001921d71781ac5030e001c0304882448918484242,
    0x1001801c01a01d01781001ae1d41791279030e001c0304890448908484252,
    0x1001801c01a01d01781001ae1d417a1279030e001c0304890448908484252,
    0x1001801c01a01d01781001ae1d51781275030e001c0304890448908484252,
    0x1001801c01a01d01781001ae1d61781275030e001c0304890448908484252,
    0x1001801c01a01d01781001d61261789ad9030e001c030488245091048424a,
    0x1001801c01a01d01781001d61261789ae9030e001c030488245091048424a,
    0x1001801c01a01d01781001d61271781acd030e001c030488245091048424a,
    0x1001801c01a01d01781001d614a1799ac9030e001c030488245091048c242,
    0x1001801c01a01d01781001d614a17a9ac9030e001c030488245091048c242,
    0x1001801c01a01d01781001d614b1789ac5030e001c030488245091048c242,
    0x1001801c01a01d01781001d61781269ad5030e001c0308882450910488246,
    0x1001801c01a01d01781001d61781269ae5030e001c0308882450910488246,
    0x1001801c01a01d01781001d61781271acd030e001c0308882450910488246
  ],
  #[
    0x1001801c01a01d01781001d617814b9ac9030e001c030888245091048c242,
    0x1001801c01a01d01781001d61781ac9275030e001c0308884450910488246,
    0x1001801c01a01d01781001d61781ad126d030e001c0308884450910488246,
    0x1001801c01a01d01781001d61781ae126d030e001c0308884450910488246,
    0x1001801c01a01d01781001d617914a9ac5030e001c030888245091048c242,
    0x1001801c01a01d01781001d617a14a9ac5030e001c030888245091048c242,
    0x1001801c01a01d01781001d61931789ad1030e001c0304882450918484242,
    0x1001801c01a01d01781001d61931789ae1030e001c0304882450918484242,
    0x1001801c01a01d01781001d61931791ac9030e001c0304882450918484242,
    0x1001801c01a01d01781001d619317a1ac9030e001c0304882450918484242,
    0x1001801c01a01d01781001d61ac1789279030e001c030488845091048424a,
    0x1001801c01a01d01781001d61ad178126d030e001c030488845091048424a,
    0x1001801c01a01d01781001d61ae178126d030e001c030488845091048424a,
    0x1001801c01a01d01781241021d41789af1030e001c0304882448908484262,
    0x1001801c01a01d01781241021d41791ae9030e001c0304882448908484262,
    0x1001801c01a01d01781241021d417a1ae9030e001c0304882448908484262,
    0x1001801c01a01d01781241021d51781ae5030e001c0304882448908484262,
    0x1001801c01a01d01781241021d61781ae5030e001c0304882448908484262,
    0x1001801c01a01d01781241321d414a9af1030e001c0310882448908484262,
    0x1001801c01a01d01781241321d414b1ae9030e001c0310882448908484262,
    0x1001801c01a01d01781241321d514a1ae5030e001c0310882448908484262,
    0x1001801c01a01d01781241321d614a1ae5030e001c0310882448908484262,
    0x1001801c01a01d01781241461921789af1030e001c0304882450908484262,
    0x1001801c01a01d01781241461921791ae9030e001c0304882450908484262,
    0x1001801c01a01d017812414619217a1ae9030e001c0304882450908484262,
    0x1001801c01a01d01781241461931781ae5030e001c0304882450908484262,
    0x1001801c01a01d01781301261d41499af1030e001c0320882448908484252,
    0x1001801c01a01d01781301261d414b1ad9030e001c0320882448908484252,
    0x1001801c01a01d01781301261d51491ad5030e001c0320882448908484252,
    0x1001801c01a01d01781301261d61491ad5030e001c0320882448908484252,
    0x1001801c01a01d01781301921d51499ad1030e001c0320882448918484242,
    0x1001801c01a01d01781301921d51499ae1030e001c0320882448918484242
  ],
  #[
    0x1001801c01a01d01781301921d514b1ac9030e001c0320882448918484242,
    0x1001801c01a01d01781301921d71491ac5030e001c0320882448918484242,
    0x1001801c01a01d01781301ae1d41489275030e001c0320890448908484252,
    0x1001801c01a01d01781301ae1d4149125d030e001c0320890448908484252,
    0x1001801c01a01d01781301ae1d414a125d030e001c0320890448908484252,
    0x1001801c01a01d01781301d61251489acd030e001c032088245091048424a,
    0x1001801c01a01d01781301d61261489acd030e001c032088245091048424a,
    0x1001801c01a01d01781301d61481259acd030e001c0320882450910488246,
    0x1001801c01a01d01781301d61481269acd030e001c0320882450910488246,
    0x1001801c01a01d01781301d61481ac925d030e001c0320884450910488246,
    0x1001801c01a01d01781301d61481ac926d030e001c0320884450910488246,
    0x1001801c01a01d01781301d61911499ac9030e001c0320882450918484242,
    0x1001801c01a01d01781301d619114a9ac9030e001c0320882450918484242,
    0x1001801c01a01d01781301d61931489ac5030e001c0320882450918484242,
    0x1001801c01a01d01781301d61ac148925d030e001c032088845091048424a,
    0x1001801c01a01d01781301d61ac148926d030e001c032088845091048424a,
    0x1001801c01a01d01781441261911789af1030e001c0304882460908484252,
    0x1001801c01a01d01781441261911791ad9030e001c0304882460908484252,
    0x1001801c01a01d017814412619117a1ad9030e001c0304882460908484252,
    0x1001801c01a01d01781441261931781ad5030e001c0304882460908484252,
    0x1001801c01a01d017814414a1911799ad1030e001c0304882460908494242,
    0x1001801c01a01d017814414a1911799ae1030e001c0304882460908494242,
    0x1001801c01a01d017814414a19117b1ac9030e001c0304882460908494242,
    0x1001801c01a01d017814414a1931791ac5030e001c0304882460908494242,
    0x1001801c01a01d017814417a19014b9ac9030e001c0310882460908494242,
    0x1001801c01a01d017814417a1911499ac5030e001c0310882460908494242,
    0x1001801c01a01d017814417a1921499ac5030e001c0310882460908494242,
    0x1001801c01a01d01781441921251789ad9030e001c030488246091048424a,
    0x1001801c01a01d01781441921251789ae9030e001c030488246091048424a,
    0x1001801c01a01d01781441921271781acd030e001c030488246091048424a,
    0x1001801c01a01d01781441921491799ac9030e001c030488246091048c242,
    0x1001801c01a01d017814419214917a9ac9030e001c030488246091048c242
  ],
  #[
    0x1001801c01a01d017814419214b1789ac5030e001c030488246091048c242,
    0x1001801c01a01d01781441921781259ad5030e001c0308882460910488246,
    0x1001801c01a01d01781441921781259ae5030e001c0308882460910488246,
    0x1001801c01a01d01781441921781271acd030e001c0308882460910488246,
    0x1001801c01a01d017814419217814b9ac9030e001c030888246091048c242,
    0x1001801c01a01d01781441921781ac9275030e001c0308884460910488246,
    0x1001801c01a01d01781441921781ad125d030e001c0308884460910488246,
    0x1001801c01a01d01781441921781ae125d030e001c0308884460910488246,
    0x1001801c01a01d01781441921791499ac5030e001c030888246091048c242,
    0x1001801c01a01d017814419217a1499ac5030e001c030888246091048c242,
    0x1001801c01a01d01781441921ac1789279030e001c030488846091048424a,
    0x1001801c01a01d01781441921ad178125d030e001c030488846091048424a,
    0x1001801c01a01d01781441921ae178125d030e001c030488846091048424a,
    0x1001801c01a01d01781441ae1901789279030e001c0304890460908484252,
    0x1001801c01a01d01781441ae191178125d030e001c0304890460908484252,
    0x1001801c01a01d01781441ae192178125d030e001c0304890460908484252,
    0x1001801c01a01d01781481021d417a9ad1030e001c03048824489084a4242,
    0x1001801c01a01d01781481021d417a9ae1030e001c03048824489084a4242,
    0x1001801c01a01d01781481021d417b1ac9030e001c03048824489084a4242,
    0x1001801c01a01d01781481021d517a1ac5030e001c03048824489084a4242,
    0x1001801c01a01d01781481021d617a1ac5030e001c03048824489084a4242,
    0x1001801c01a01d017814814619217a9ad1030e001c03048824509084a4242,
    0x1001801c01a01d017814814619217a9ae1030e001c03048824509084a4242,
    0x1001801c01a01d017814814619217b1ac9030e001c03048824509084a4242,
    0x1001801c01a01d017814814619317a1ac5030e001c03048824509084a4242,
    0x1001801c01a01d017814818a1d417a9271030e001c03048904489084a4242,
    0x1001801c01a01d017814818a1d417b1269030e001c03048904489084a4242,
    0x1001801c01a01d017814818a1d517a1265030e001c03048904489084a4242,
    0x1001801c01a01d017814818a1d617a1265030e001c03048904489084a4242,
    0x1001801c01a01d01781781021d414b9ad1030e001c03208824489084a4242,
    0x1001801c01a01d01781781021d414b9ae1030e001c03208824489084a4242,
    0x1001801c01a01d01781781021d514b1ac5030e001c03208824489084a4242
  ],
  #[
    0x1001801c01a01d01781781021d614b1ac5030e001c03208824489084a4242,
    0x1001801c01a01d017817814619014b9ac9030e001c03208824509084a4242,
    0x1001801c01a01d017817814619114a9ac5030e001c03208824509084a4242,
    0x1001801c01a01d017817814619214a9ac5030e001c03208824509084a4242,
    0x1001801c01a01d017817818a1d414a9255030e001c03208904489084a4242,
    0x1001801c01a01d017817818a1d414a9265030e001c03208904489084a4242,
    0x1001801c01a01d017817818a1d414b124d030e001c03208904489084a4242,
    0x1001801c01a01d017818814a1d41799271030e001c03048a0448908494242,
    0x1001801c01a01d017818814a1d417b1259030e001c03048a0448908494242,
    0x1001801c01a01d017818814a1d51791255030e001c03048a0448908494242,
    0x1001801c01a01d017818814a1d61791255030e001c03048a0448908494242,
    0x1001801c01a01d017818817a1d41499255030e001c03108a0448908494242,
    0x1001801c01a01d017818817a1d41499265030e001c03108a0448908494242,
    0x1001801c01a01d017818817a1d414b124d030e001c03108a0448908494242,
    0x1001801c01a01d01781881921d51789271030e001c03048a0448918484242,
    0x1001801c01a01d01781881921d51791259030e001c03048a0448918484242,
    0x1001801c01a01d01781881921d517a1259030e001c03048a0448918484242,
    0x1001801c01a01d01781881921d71781255030e001c03048a0448918484242,
    0x1001801c01a01d01781881d6149178924d030e001c03048a045091048c242,
    0x1001801c01a01d01781881d614a178924d030e001c03048a045091048c242,
    0x1001801c01a01d01781881d6178149924d030e001c03088a045091048c242,
    0x1001801c01a01d01781881d617814a924d030e001c03088a045091048c242,
    0x1001801c01a01d01781881d61911789259030e001c03048a0450918484242,
    0x1001801c01a01d01781881d61911789269030e001c03048a0450918484242,
    0x1001801c01a01d01781881d6193178124d030e001c03048a0450918484242,
    0x1001801c01a01d01781901021d61789ad1030e001c0304882448928484242,
    0x1001801c01a01d01781901021d61789ae1030e001c0304882448928484242,
    0x1001801c01a01d01781901021d61791ac9030e001c0304882448928484242,
    0x1001801c01a01d01781901021d617a1ac9030e001c0304882448928484242,
    0x1001801c01a01d01781901021d71781ac5030e001c0304882448928484242,
    0x1001801c01a01d01781901321d614a9ad1030e001c0310882448928484242,
    0x1001801c01a01d01781901321d614a9ae1030e001c0310882448928484242
  ],
  #[
    0x1001801c01a01d01781901321d614b1ac9030e001c0310882448928484242,
    0x1001801c01a01d01781901321d714a1ac5030e001c0310882448928484242,
    0x1001801c01a01d01781901461261789ad9030e001c030488245092048424a,
    0x1001801c01a01d01781901461261789ae9030e001c030488245092048424a,
    0x1001801c01a01d01781901461271781acd030e001c030488245092048424a,
    0x1001801c01a01d017819014614a1799ac9030e001c030488245092048c242,
    0x1001801c01a01d017819014614a17a9ac9030e001c030488245092048c242,
    0x1001801c01a01d017819014614b1789ac5030e001c030488245092048c242,
    0x1001801c01a01d01781901461781269ad5030e001c0308882450920488246,
    0x1001801c01a01d01781901461781269ae5030e001c0308882450920488246,
    0x1001801c01a01d01781901461781271acd030e001c0308882450920488246,
    0x1001801c01a01d017819014617814b9ac9030e001c030888245092048c242,
    0x1001801c01a01d01781901461781ac9275030e001c0308884450920488246,
    0x1001801c01a01d01781901461781ad126d030e001c0308884450920488246,
    0x1001801c01a01d01781901461781ae126d030e001c0308884450920488246,
    0x1001801c01a01d017819014617914a9ac5030e001c030888245092048c242,
    0x1001801c01a01d017819014617a14a9ac5030e001c030888245092048c242,
    0x1001801c01a01d01781901461ac1789279030e001c030488845092048424a,
    0x1001801c01a01d01781901461ad178126d030e001c030488845092048424a,
    0x1001801c01a01d01781901461ae178126d030e001c030488845092048424a,
    0x1001801c01a01d017819018a1d61789271030e001c0304890448928484242,
    0x1001801c01a01d017819018a1d61791269030e001c0304890448928484242,
    0x1001801c01a01d017819018a1d617a1269030e001c0304890448928484242,
    0x1001801c01a01d017819018a1d71781265030e001c0304890448928484242,
    0x1001801c01a01d01781ac1021d41791279030e001c03048a0448908484262,
    0x1001801c01a01d01781ac1021d417a1279030e001c03048a0448908484262,
    0x1001801c01a01d01781ac1021d51781275030e001c03048a0448908484262,
    0x1001801c01a01d01781ac1021d61781275030e001c03048a0448908484262,
    0x1001801c01a01d01781ac1321d41489275030e001c03108a0448908484262,
    0x1001801c01a01d01781ac1321d4149126d030e001c03108a0448908484262,
    0x1001801c01a01d01781ac1321d414a126d030e001c03108a0448908484262,
    0x1001801c01a01d01781ac1461901789279030e001c03048a0450908484262
  ],
  #[
    0x1001801c01a01d01781ac146191178126d030e001c03048a0450908484262,
    0x1001801c01a01d01781ac146192178126d030e001c03048a0450908484262,
    0x1001801c01a01d01781d41021251789ad9030e001c030488246092048424a,
    0x1001801c01a01d01781d41021251789ae9030e001c030488246092048424a,
    0x1001801c01a01d01781d41021271781acd030e001c030488246092048424a,
    0x1001801c01a01d01781d41021491799ac9030e001c030488246092048c242,
    0x1001801c01a01d01781d410214917a9ac9030e001c030488246092048c242,
    0x1001801c01a01d01781d410214b1789ac5030e001c030488246092048c242,
    0x1001801c01a01d01781d41021781259ad5030e001c0308882460920488246,
    0x1001801c01a01d01781d41021781259ae5030e001c0308882460920488246,
    0x1001801c01a01d01781d41021781271acd030e001c0308882460920488246,
    0x1001801c01a01d01781d410217814b9ac9030e001c030888246092048c242,
    0x1001801c01a01d01781d41021781ac9275030e001c0308884460920488246,
    0x1001801c01a01d01781d41021781ad125d030e001c0308884460920488246,
    0x1001801c01a01d01781d41021781ae125d030e001c0308884460920488246,
    0x1001801c01a01d01781d41021791499ac5030e001c030888246092048c242,
    0x1001801c01a01d01781d410217a1499ac5030e001c030888246092048c242,
    0x1001801c01a01d01781d41021931789ad1030e001c0304882460928484242,
    0x1001801c01a01d01781d41021931789ae1030e001c0304882460928484242,
    0x1001801c01a01d01781d41021931791ac9030e001c0304882460928484242,
    0x1001801c01a01d01781d410219317a1ac9030e001c0304882460928484242,
    0x1001801c01a01d01781d41021ac1789279030e001c030488846092048424a,
    0x1001801c01a01d01781d41021ad178125d030e001c030488846092048424a,
    0x1001801c01a01d01781d41021ae178125d030e001c030488846092048424a,
    0x1001801c01a01d01781d41321251489acd030e001c031088246092048424a,
    0x1001801c01a01d01781d41321261489acd030e001c031088246092048424a,
    0x1001801c01a01d01781d41321481259acd030e001c0310882460920488246,
    0x1001801c01a01d01781d41321481269acd030e001c0310882460920488246,
    0x1001801c01a01d01781d41321481ac925d030e001c0310884460920488246,
    0x1001801c01a01d01781d41321481ac926d030e001c0310884460920488246,
    0x1001801c01a01d01781d41321921499ac9030e001c0310882460928484242,
    0x1001801c01a01d01781d413219214a9ac9030e001c0310882460928484242
  ],
  #[
    0x1001801c01a01d01781d41321931489ac5030e001c0310882460928484242,
    0x1001801c01a01d01781d41321ac148925d030e001c031088846092048424a,
    0x1001801c01a01d01781d41321ac148926d030e001c031088846092048424a,
    0x1001801c01a01d01781d418a149178924d030e001c030489046092048c242,
    0x1001801c01a01d01781d418a14a178924d030e001c030489046092048c242,
    0x1001801c01a01d01781d418a178149924d030e001c030889046092048c242,
    0x1001801c01a01d01781d418a17814a924d030e001c030889046092048c242,
    0x1001801c01a01d01781d418a1921789259030e001c0304890460928484242,
    0x1001801c01a01d01781d418a1921789269030e001c0304890460928484242,
    0x1001801c01a01d01781d418a193178124d030e001c0304890460928484242,
    0x1001801c01c01701b81001261b81cc9771030e001c0502288844908484252,
    0x1001801c01c01701b81001261b81cd1759030e001c0502288844908484252,
    0x1001801c01c01701b81001261b81ce1759030e001c0502288844908484252,
    0x1001801c01c01701b81001261b91cc1755030e001c0502288844908484252,
    0x1001801c01c01701b81001261ba1cc1755030e001c0502288844908484252,
    0x1001801c01c01701b810014a1b81cd9751030e001c0502288844908494242,
    0x1001801c01c01701b810014a1b81cd9761030e001c0502288844908494242,
    0x1001801c01c01701b810014a1b81cf1749030e001c0502288844908494242,
    0x1001801c01c01701b810014a1b91cd1745030e001c0502288844908494242,
    0x1001801c01c01701b810014a1ba1cd1745030e001c0502288844908494242,
    0x1001801c01c01701b81001761b81cd1279030e001c0510288844908484252,
    0x1001801c01c01701b81001761b81ce1279030e001c0510288844908484252,
    0x1001801c01c01701b81001761b91cc1275030e001c0510288844908484252,
    0x1001801c01c01701b81001761ba1cc1275030e001c0510288844908484252,
    0x1001801c01c01701b81001921b91cc9751030e001c0502288844918484242,
    0x1001801c01c01701b81001921b91cc9761030e001c0502288844918484242,
    0x1001801c01c01701b81001921b91cd1749030e001c0502288844918484242,
    0x1001801c01c01701b81001921b91ce1749030e001c0502288844918484242,
    0x1001801c01c01701b81001921bb1cc1745030e001c0502288844918484242,
    0x1001801c01c01701b81001ba1261cc9759030e001c050229084491048424a,
    0x1001801c01c01701b81001ba1261cc9769030e001c050229084491048424a,
    0x1001801c01c01701b81001ba1271cc174d030e001c050229084491048424a
  ],
  #[
    0x1001801c01c01701b81001ba14a1cd9749030e001c050229084491048c242,
    0x1001801c01c01701b81001ba14a1ce9749030e001c050229084491048c242,
    0x1001801c01c01701b81001ba14b1cc9745030e001c050229084491048c242,
    0x1001801c01c01701b81001ba1741cc9279030e001c050829084491048424a,
    0x1001801c01c01701b81001ba1751cc126d030e001c050829084491048424a,
    0x1001801c01c01701b81001ba1761cc126d030e001c050829084491048424a,
    0x1001801c01c01701b81001ba1931cc9751030e001c0502290844918484242,
    0x1001801c01c01701b81001ba1931cc9761030e001c0502290844918484242,
    0x1001801c01c01701b81001ba1931cd1749030e001c0502290844918484242,
    0x1001801c01c01701b81001ba1931ce1749030e001c0502290844918484242,
    0x1001801c01c01701b81001ba1cc1269755030e001c0502290848910488246,
    0x1001801c01c01701b81001ba1cc1269765030e001c0502290848910488246,
    0x1001801c01c01701b81001ba1cc127174d030e001c0502290848910488246,
    0x1001801c01c01701b81001ba1cc14b9749030e001c050229084891048c242,
    0x1001801c01c01701b81001ba1cc1749275030e001c0504290848910488246,
    0x1001801c01c01701b81001ba1cc175126d030e001c0504290848910488246,
    0x1001801c01c01701b81001ba1cc176126d030e001c0504290848910488246,
    0x1001801c01c01701b81001ba1cd14a9745030e001c050229084891048c242,
    0x1001801c01c01701b81001ba1ce14a9745030e001c050229084891048c242,
    0x1001801c01c01701b81001ce1b814b9751030e001c0502288850908494242,
    0x1001801c01c01701b81001ce1b814b9761030e001c0502288850908494242,
    0x1001801c01c01701b81001ce1b914b1745030e001c0502288850908494242,
    0x1001801c01c01701b81001ce1ba14b1745030e001c0502288850908494242,
    0x1001801c01c01701b81241021b81cc9771030e001c0502288844908484262,
    0x1001801c01c01701b81241021b81cd1769030e001c0502288844908484262,
    0x1001801c01c01701b81241021b81ce1769030e001c0502288844908484262,
    0x1001801c01c01701b81241021b91cc1765030e001c0502288844908484262,
    0x1001801c01c01701b81241021ba1cc1765030e001c0502288844908484262,
    0x1001801c01c01701b812412a1921cc9771030e001c0502290844908484262,
    0x1001801c01c01701b812412a1921cd1769030e001c0502290844908484262,
    0x1001801c01c01701b812412a1921ce1769030e001c0502290844908484262,
    0x1001801c01c01701b812412a1931cc1765030e001c0502290844908484262
  ],
  #[
    0x1001801c01c01701b81241861b814a9771030e001c0502288850908484262,
    0x1001801c01c01701b81241861b814b1769030e001c0502288850908484262,
    0x1001801c01c01701b81241861b914a1765030e001c0502288850908484262,
    0x1001801c01c01701b81241861ba14a1765030e001c0502288850908484262,
    0x1001801c01c01701b81281261911cc9771030e001c05022a0844908484252,
    0x1001801c01c01701b81281261911cd1759030e001c05022a0844908484252,
    0x1001801c01c01701b81281261911ce1759030e001c05022a0844908484252,
    0x1001801c01c01701b81281261931cc1755030e001c05022a0844908484252,
    0x1001801c01c01701b812814a1911cd9751030e001c05022a0844908494242,
    0x1001801c01c01701b812814a1911cd9761030e001c05022a0844908494242,
    0x1001801c01c01701b812814a1911cf1749030e001c05022a0844908494242,
    0x1001801c01c01701b812814a1931cd1745030e001c05022a0844908494242,
    0x1001801c01c01701b81281761901cc9279030e001c05102a0844908484252,
    0x1001801c01c01701b81281761911cc125d030e001c05102a0844908484252,
    0x1001801c01c01701b81281761921cc125d030e001c05102a0844908484252,
    0x1001801c01c01701b81281921251cc9759030e001c05022a084491048424a,
    0x1001801c01c01701b81281921251cc9769030e001c05022a084491048424a,
    0x1001801c01c01701b81281921271cc174d030e001c05022a084491048424a,
    0x1001801c01c01701b81281921491cd9749030e001c05022a084491048c242,
    0x1001801c01c01701b81281921491ce9749030e001c05022a084491048c242,
    0x1001801c01c01701b812819214b1cc9745030e001c05022a084491048c242,
    0x1001801c01c01701b81281921741cc9279030e001c05082a084491048424a,
    0x1001801c01c01701b81281921751cc125d030e001c05082a084491048424a,
    0x1001801c01c01701b81281921761cc125d030e001c05082a084491048424a,
    0x1001801c01c01701b81281921cc1259755030e001c05022a0848910488246,
    0x1001801c01c01701b81281921cc1259765030e001c05022a0848910488246,
    0x1001801c01c01701b81281921cc127174d030e001c05022a0848910488246,
    0x1001801c01c01701b81281921cc14b9749030e001c05022a084891048c242,
    0x1001801c01c01701b81281921cc1749275030e001c05042a0848910488246,
    0x1001801c01c01701b81281921cc175125d030e001c05042a0848910488246,
    0x1001801c01c01701b81281921cc176125d030e001c05042a0848910488246,
    0x1001801c01c01701b81281921cd1499745030e001c05022a084891048c242
  ],
  #[
    0x1001801c01c01701b81281921ce1499745030e001c05022a084891048c242,
    0x1001801c01c01701b81281ce19014b9749030e001c05022a0850908494242,
    0x1001801c01c01701b81281ce1911499745030e001c05022a0850908494242,
    0x1001801c01c01701b81281ce1921499745030e001c05022a0850908494242,
    0x1001801c01c01701b81481021b81ce9751030e001c05022888449084a4242,
    0x1001801c01c01701b81481021b81ce9761030e001c05022888449084a4242,
    0x1001801c01c01701b81481021b81cf1749030e001c05022888449084a4242,
    0x1001801c01c01701b81481021b91ce1745030e001c05022888449084a4242,
    0x1001801c01c01701b81481021ba1ce1745030e001c05022888449084a4242,
    0x1001801c01c01701b814812a1921ce9751030e001c05022908449084a4242,
    0x1001801c01c01701b814812a1921ce9761030e001c05022908449084a4242,
    0x1001801c01c01701b814812a1921cf1749030e001c05022908449084a4242,
    0x1001801c01c01701b814812a1931ce1745030e001c05022908449084a4242,
    0x1001801c01c01701b81481521b81ce9271030e001c05102888449084a4242,
    0x1001801c01c01701b81481521b81cf1269030e001c05102888449084a4242,
    0x1001801c01c01701b81481521b91ce1265030e001c05102888449084a4242,
    0x1001801c01c01701b81481521ba1ce1265030e001c05102888449084a4242,
    0x1001801c01c01701b815014a1b81cd9271030e001c0520288844908494242,
    0x1001801c01c01701b815014a1b81cf1259030e001c0520288844908494242,
    0x1001801c01c01701b815014a1b91cd1255030e001c0520288844908494242,
    0x1001801c01c01701b815014a1ba1cd1255030e001c0520288844908494242,
    0x1001801c01c01701b81501921b91cc9271030e001c0520288844918484242,
    0x1001801c01c01701b81501921b91cd1259030e001c0520288844918484242,
    0x1001801c01c01701b81501921b91ce1259030e001c0520288844918484242,
    0x1001801c01c01701b81501921bb1cc1255030e001c0520288844918484242,
    0x1001801c01c01701b81501ba1491cc924d030e001c052029084491048c242,
    0x1001801c01c01701b81501ba14a1cc924d030e001c052029084491048c242,
    0x1001801c01c01701b81501ba1911cc9259030e001c0520290844918484242,
    0x1001801c01c01701b81501ba1911cc9269030e001c0520290844918484242,
    0x1001801c01c01701b81501ba1931cc124d030e001c0520290844918484242,
    0x1001801c01c01701b81501ba1cc149924d030e001c052029084891048c242,
    0x1001801c01c01701b81501ba1cc14a924d030e001c052029084891048c242
  ],
  #[
    0x1001801c01c01701b81501ce1b81499255030e001c0520288850908494242,
    0x1001801c01c01701b81501ce1b81499265030e001c0520288850908494242,
    0x1001801c01c01701b81501ce1b814b124d030e001c0520288850908494242,
    0x1001801c01c01701b81741021b81cd1279030e001c0520288844908484262,
    0x1001801c01c01701b81741021b81ce1279030e001c0520288844908484262,
    0x1001801c01c01701b81741021b91cc1275030e001c0520288844908484262,
    0x1001801c01c01701b81741021ba1cc1275030e001c0520288844908484262,
    0x1001801c01c01701b817412a1901cc9279030e001c0520290844908484262,
    0x1001801c01c01701b817412a1911cc126d030e001c0520290844908484262,
    0x1001801c01c01701b817412a1921cc126d030e001c0520290844908484262,
    0x1001801c01c01701b81741861b81489275030e001c0520288850908484262,
    0x1001801c01c01701b81741861b8149126d030e001c0520288850908484262,
    0x1001801c01c01701b81741861b814a126d030e001c0520288850908484262,
    0x1001801c01c01701b81841261b81499771030e001c0502288860908484252,
    0x1001801c01c01701b81841261b814b1759030e001c0502288860908484252,
    0x1001801c01c01701b81841261b91491755030e001c0502288860908484252,
    0x1001801c01c01701b81841261ba1491755030e001c0502288860908484252,
    0x1001801c01c01701b81841761b81489275030e001c0510288860908484252,
    0x1001801c01c01701b81841761b8149125d030e001c0510288860908484252,
    0x1001801c01c01701b81841761b814a125d030e001c0510288860908484252,
    0x1001801c01c01701b81841921b91499751030e001c0502288860918484242,
    0x1001801c01c01701b81841921b91499761030e001c0502288860918484242,
    0x1001801c01c01701b81841921b914b1749030e001c0502288860918484242,
    0x1001801c01c01701b81841921bb1491745030e001c0502288860918484242,
    0x1001801c01c01701b81841ba125148974d030e001c050229086091048424a,
    0x1001801c01c01701b81841ba126148974d030e001c050229086091048424a,
    0x1001801c01c01701b81841ba148125974d030e001c0502290860910488246,
    0x1001801c01c01701b81841ba148126974d030e001c0502290860910488246,
    0x1001801c01c01701b81841ba148174925d030e001c0504290860910488246,
    0x1001801c01c01701b81841ba148174926d030e001c0504290860910488246,
    0x1001801c01c01701b81841ba174148925d030e001c050829086091048424a,
    0x1001801c01c01701b81841ba174148926d030e001c050829086091048424a
  ],
  #[
    0x1001801c01c01701b81841ba1911499749030e001c0502290860918484242,
    0x1001801c01c01701b81841ba19114a9749030e001c0502290860918484242,
    0x1001801c01c01701b81841ba1931489745030e001c0502290860918484242,
    0x1001801c01c01701b81901021ba1cc9751030e001c0502288844928484242,
    0x1001801c01c01701b81901021ba1cc9761030e001c0502288844928484242,
    0x1001801c01c01701b81901021ba1cd1749030e001c0502288844928484242,
    0x1001801c01c01701b81901021ba1ce1749030e001c0502288844928484242,
    0x1001801c01c01701b81901021bb1cc1745030e001c0502288844928484242,
    0x1001801c01c01701b819012a1261cc9759030e001c050229084492048424a,
    0x1001801c01c01701b819012a1261cc9769030e001c050229084492048424a,
    0x1001801c01c01701b819012a1271cc174d030e001c050229084492048424a,
    0x1001801c01c01701b819012a14a1cd9749030e001c050229084492048c242,
    0x1001801c01c01701b819012a14a1ce9749030e001c050229084492048c242,
    0x1001801c01c01701b819012a14b1cc9745030e001c050229084492048c242,
    0x1001801c01c01701b819012a1741cc9279030e001c050829084492048424a,
    0x1001801c01c01701b819012a1751cc126d030e001c050829084492048424a,
    0x1001801c01c01701b819012a1761cc126d030e001c050829084492048424a,
    0x1001801c01c01701b819012a1cc1269755030e001c0502290848920488246,
    0x1001801c01c01701b819012a1cc1269765030e001c0502290848920488246,
    0x1001801c01c01701b819012a1cc127174d030e001c0502290848920488246,
    0x1001801c01c01701b819012a1cc14b9749030e001c050229084892048c242,
    0x1001801c01c01701b819012a1cc1749275030e001c0504290848920488246,
    0x1001801c01c01701b819012a1cc175126d030e001c0504290848920488246,
    0x1001801c01c01701b819012a1cc176126d030e001c0504290848920488246,
    0x1001801c01c01701b819012a1cd14a9745030e001c050229084892048c242,
    0x1001801c01c01701b819012a1ce14a9745030e001c050229084892048c242,
    0x1001801c01c01701b81901521ba1cc9271030e001c0510288844928484242,
    0x1001801c01c01701b81901521ba1cd1269030e001c0510288844928484242,
    0x1001801c01c01701b81901521ba1ce1269030e001c0510288844928484242,
    0x1001801c01c01701b81901521bb1cc1265030e001c0510288844928484242,
    0x1001801c01c01701b81901861ba14a9751030e001c0502288850928484242,
    0x1001801c01c01701b81901861ba14a9761030e001c0502288850928484242
  ],
  #[
    0x1001801c01c01701b81901861ba14b1749030e001c0502288850928484242,
    0x1001801c01c01701b81901861bb14a1745030e001c0502288850928484242,
    0x1001801c01c01701b81b81021251cc9759030e001c05022a084492048424a,
    0x1001801c01c01701b81b81021251cc9769030e001c05022a084492048424a,
    0x1001801c01c01701b81b81021271cc174d030e001c05022a084492048424a,
    0x1001801c01c01701b81b81021491cd9749030e001c05022a084492048c242,
    0x1001801c01c01701b81b81021491ce9749030e001c05022a084492048c242,
    0x1001801c01c01701b81b810214b1cc9745030e001c05022a084492048c242,
    0x1001801c01c01701b81b81021741cc9279030e001c05082a084492048424a,
    0x1001801c01c01701b81b81021751cc125d030e001c05082a084492048424a,
    0x1001801c01c01701b81b81021761cc125d030e001c05082a084492048424a,
    0x1001801c01c01701b81b81021931cc9751030e001c05022a0844928484242,
    0x1001801c01c01701b81b81021931cc9761030e001c05022a0844928484242,
    0x1001801c01c01701b81b81021931cd1749030e001c05022a0844928484242,
    0x1001801c01c01701b81b81021931ce1749030e001c05022a0844928484242,
    0x1001801c01c01701b81b81021cc1259755030e001c05022a0848920488246,
    0x1001801c01c01701b81b81021cc1259765030e001c05022a0848920488246,
    0x1001801c01c01701b81b81021cc127174d030e001c05022a0848920488246,
    0x1001801c01c01701b81b81021cc14b9749030e001c05022a084892048c242,
    0x1001801c01c01701b81b81021cc1749275030e001c05042a0848920488246,
    0x1001801c01c01701b81b81021cc175125d030e001c05042a0848920488246,
    0x1001801c01c01701b81b81021cc176125d030e001c05042a0848920488246,
    0x1001801c01c01701b81b81021cd1499745030e001c05022a084892048c242,
    0x1001801c01c01701b81b81021ce1499745030e001c05022a084892048c242,
    0x1001801c01c01701b81b81521491cc924d030e001c05102a084492048c242,
    0x1001801c01c01701b81b815214a1cc924d030e001c05102a084492048c242,
    0x1001801c01c01701b81b81521921cc9259030e001c05102a0844928484242,
    0x1001801c01c01701b81b81521921cc9269030e001c05102a0844928484242,
    0x1001801c01c01701b81b81521931cc124d030e001c05102a0844928484242,
    0x1001801c01c01701b81b81521cc149924d030e001c05102a084892048c242,
    0x1001801c01c01701b81b81521cc14a924d030e001c05102a084892048c242,
    0x1001801c01c01701b81b8186125148974d030e001c05022a085092048424a
  ],
  #[
    0x1001801c01c01701b81b8186126148974d030e001c05022a085092048424a,
    0x1001801c01c01701b81b8186148125974d030e001c05022a0850920488246,
    0x1001801c01c01701b81b8186148126974d030e001c05022a0850920488246,
    0x1001801c01c01701b81b8186148174925d030e001c05042a0850920488246,
    0x1001801c01c01701b81b8186148174926d030e001c05042a0850920488246,
    0x1001801c01c01701b81b8186174148925d030e001c05082a085092048424a,
    0x1001801c01c01701b81b8186174148926d030e001c05082a085092048424a,
    0x1001801c01c01701b81b81861921499749030e001c05022a0850928484242,
    0x1001801c01c01701b81b818619214a9749030e001c05022a0850928484242,
    0x1001801c01c01701b81b81861931489745030e001c05022a0850928484242,
    0x1001801c01c01701b81cc1021b814b9751030e001c05022888609084a4242,
    0x1001801c01c01701b81cc1021b814b9761030e001c05022888609084a4242,
    0x1001801c01c01701b81cc1021b914b1745030e001c05022888609084a4242,
    0x1001801c01c01701b81cc1021ba14b1745030e001c05022888609084a4242,
    0x1001801c01c01701b81cc12a19014b9749030e001c05022908609084a4242,
    0x1001801c01c01701b81cc12a19114a9745030e001c05022908609084a4242,
    0x1001801c01c01701b81cc12a19214a9745030e001c05022908609084a4242,
    0x1001801c01c01701b81cc1521b814a9255030e001c05102888609084a4242,
    0x1001801c01c01701b81cc1521b814a9265030e001c05102888609084a4242,
    0x1001801c01c01701b81cc1521b814b124d030e001c05102888609084a4242
  ]
]

private def stateWord (i : Nat) : Nat :=
  getElem! (getElem! packedStates (i / 32)) (i % 32)

private def witnessWords : Array (Array (Nat × Nat)) := #[
  #[
    (86, 0x0),
    (214, 0x3013301330010000000003310003000133010000010000010010010002000000000011001100330010000000003310033001100010000000002201000200000000022010000010001110100000000000000000000000000000000000000000000000000000000000000000),
    (185, 0x0),
    (214, 0x0),
    (185, 0x0),
    (214, 0x3000013301000000330010000000003310000000031330100000000010010010010002000000000000001100110000000330011330010000000003310100000000022010002000000000220100000000000011110100000000000000000000000000000000000000000000),
    (185, 0x0),
    (86, 0x0),
    (214, 0x0),
    (185, 0x0),
    (152, 0x230000001100230023000000020300223311002206000002020033113333000600000011111111000100000011111100110200000202002233110022002233110022001111111100010000),
    (130, 0x23000000110023002300000001010022310100000101003133010000001111020000001111020000020200223104000002020022310400000202001111010000),
    (152, 0x231002060000020020000000000100200200000020003000000001330060001000000001110010000000000200000000001002002100000000111001000000000000000000000000000000),
    (130, 0x23101000001002000000000010020020000001000000030000133001000000010000111002000000000000001000011100100000000000000000000000000000),
    (214, 0x3001103030000000303100000000003010100300300000000001010000000002200000000022100000001011000000003003000000000330100030030000000003301000111010100000000000000000000000000000000010000000300300100010001000000000000000),
    (185, 0x2000010100200200000000202100000201010020020000010100000000330000000033100101100020020000000022010000200200000000220100001110101000000301010030030000003110303000000000000000000000000000),
    (214, 0x300010100300300000003033100010031103030000001100000000022000000000221000201110001003030000000003301000000100303000000000330100000010011101010000000000000000000000000000000000000000000000000000000000000000000000000),
    (185, 0x2000010100200200000020212020000002010100200200000000000101000000003300000000331101000101110100002002000000002201020020000020020000000022010200200000111010100000000000000000000000000000),
    (86, 0x0),
    (152, 0x33001133333300221111000023000011002300230011001111111100111111330022111133002211110000230000110023002300000300000300002300000002030001000003000023000100),
    (130, 0x3001333002211000023000011002300230010011110011113002211300221100010000010000110000000101000200000200002300020000230002000023000100),
    (152, 0x3000000000002000000000000000300210021000001000000000002000000000000000100110011030021002103002100210030000000000000200030002010000000000100000000000),
    (130, 0x300000002000000000000000300211000001010011103002110300211001000000000000000000000100010001020000000000000000100000000000000000),
    (172, 0x3101333030010000000000404003310000000033031101001101000011101001100000000001001000200000100000000002020022001101000201000000000000110111010011010000331100110000331100110000),
    (86, 0x21012021000000000002210201000110111110201000000000003300010301010100010301000103010001),
    (188, 0x33001133003030110000110300030300030000303000101000000000000000110010101100001101000101000111000000001100000020020020021111000033110000000030300010100000000000000000001100002200001100000000),
    (172, 0x3303110100110133033001000040400000000331101333331011101100111011111001001000200110100002020000000022010002001101001100111101000000000000000000000000000000000000000000000000),
    (86, 0x2010001022100000000000220102022101011101010111020001000000000003301030001000100011101),
    (188, 0x303000001010000000004400303033100001110030303300110000331100001010111000011100101011001100000010000110000100000011110000000300300100104000040000000000000000030030010010400004000000000000),
    (172, 0x30331011303330330000400040000030020331100200200002011111111000000000101111001001000020203311002002203311002002000000000000000000000202001100110011001100000000000000000),
    (86, 0x301030300000001002000001000000100000202000002020000020000000000000000000000000000),
    (188, 0x30010030203030113302030301030203020002030300101010000000200002101010101111010101010101010111110000331100000002030300101010000000200002100000000100000000002000020000110000220011000022000000)
  ],
  #[
    (188, 0x2030001010000002400002402023311030200302030200302020200331100010111110101001010101001010101001111000000420303003020101001010000004200000042030300302010100101000000420000111120000220000200),
    (188, 0x30010030030302113300303021000000110000303020010101000000004410010101111100101011000000111111331100003030200101010000000044100100030300004010100000000400400000030300004010100000000400400000),
    (172, 0x3303110133033303000000004040330211001111111111001101110011330211001133021100110000020020000100200200000000002002000010020020000000000000000020000020000000000200000000000),
    (86, 0x3010303000000020001000200020000000000000010000010000000000300000300000300000000000),
    (172, 0x200200200000203000040000004000001030300000300000000000000000000000000000200200000000000100200200200200000000000100200200000000000000000000000000000000000000000000000000000),
    (86, 0x2000001030001030300000100000000000000000000000000000000000000000000000000000000000000),
    (152, 0x3300030000110000110000000300003633331000000100063333111111110000000000111111100000010000111111100000020001111111111111000000003311110000003311110000),
    (130, 0x220002000011000011000000020000223221010002322111111000000011111101000011111102000111111111100000043331111110000004333111111000),
    (152, 0x33330006111111113333000063111133330003000033000011000011000100001111000011111111111111000011111111110111000000000000000000000000001000000030010030000000),
    (130, 0x3220002111111322000022111322322000200002200001100001100010002000211100001111111111111100001111111111101110000001000000030103000000),
    (188, 0x33001133020211030003022030003022110002030101000000240000240011010111010001011010001011111100110300030320000420100010110040040300030320000420100010110040040000000000020301010000002400002400),
    (172, 0x300000004000000400000000000020020020000000000000000000020020000000000000000000002002000000000000000010010010002002002000200200200000000000002000002000000000000000000000),
    (86, 0x3000000000000020000010002000200000000000000000100000100000000000000000000000000000),
    (86, 0x0),
    (185, 0x0),
    (214, 0x10000010002001001000000000030101330013300000000033100000031013300000111100000201000000000220100000000022010000001330000000003310000133100000011011100000000000000000000000000000000000000000000000000000000000000000),
    (185, 0x0),
    (214, 0x0),
    (50, 0x111102223011110112011111022221011112011101120112),
    (181, 0x10101011002200334001100111000022033001011101001102003200202010111101011002200222010011010010011110011001110200320100200222200101110100110100110010101011110200030023020003002301011),
    (75, 0x22200000202020000000000222000000111000111000000000000000000000000000000),
    (129, 0x11100000202020001010100000000000000000000111000000111000233000000000000000000000000000000000000000000000000000000000000000000),
    (50, 0x11110011110021220),
    (75, 0x100100100100000031001002100100110010021001002000000000000000000000000000000),
    (129, 0x100111001110011100110000210011111003100111110011001111100310011111003001111000000000000000000000000010303030000000000000000000000),
    (181, 0x101000101010001000000300200000402000010100011100202030001100010100011100101010002200001111101000000020100101001000100000000000102003010010002000000000000011000012000020001000000000),
    (50, 0x1210011110111102223101111201111102222011101210121),
    (181, 0x10111020032010011002020010101011001100111002200334000022033110101100111020032001100111010000222220100110022002220100001111100101110100110100110010111010110002030023000203002300111),
    (129, 0x111000002020200010101000000000000111000111000233000000000000000000000000000000000000000000000000000000000000000000),
    (75, 0x2220000020202000000222000111000111000000000000000000000000000000),
    (129, 0x111100330000000110002020200222210111100010101011110111100020202020033000203030032330100026621111001100000001100300000011003000000),
    (75, 0x110020010002020200320222210111100200020303002200001111110010011002001100200)
  ],
  #[
    (181, 0x10111120000302212002100100101100020200002003220100111100222211011011300003022000202000030022200110003022220001011110010111110000101111001100100110003002023000000300202300001100011),
    (50, 0x12100001110111022200011100012100012100000000000),
    (49, 0x1200111211100113001130010100000000000000000000000),
    (241, 0x10100010000000001010001111000010100020202000101011100100000000000000001111000011110002030000002330000101100010001000000000000010100010000000000010110003000100000000000110000000022010000000000000003300010010000033003000110000000000000000000),
    (280, 0x10110220001100002000220000101000110000100020001111001100011001000220022000110000111100020222000002220000101110110010010010000340000010001100000010100011001001000101000003020200010000000100001000011100000330220110001100100011000011000200200000220020000220000110000000000000000000),
    (173, 0x10000006001000000100000000000000020000000200200200000100200100000200000000200003000000000300200100000002100002000000100100000060010000600000060010000001000000000000000100000),
    (64, 0x1001001000000200200130100000110010010010010010010000000000200000),
    (173, 0x11011101061101101101110110110110000110110110130220201111013303061011013033030661101202202220220220210000110110010003000010030030001000000000000000300000300100300300000100000),
    (64, 0x1101021111001202011203021203021013023023020000100000111100000200),
    (173, 0x11011101000611011011011101101101010001000000020101101203202002000111013303000610110130330300600061101202202220220220201000100000001010010000003001101011030330011010300000000),
    (64, 0x1101111110120211302113021101203203203000000200020001020200010000),
    (241, 0x1111000006003300011000101010111000202020022220101001111101111110002020202220202002222101111000003000101010111000203030233000000300330002030300323301000266201010011110303003233000010004060211110000010011000020030001100000030000300011000000300),
    (280, 0x1101110020200020002321002200110001011100020022330100111110111011100023030222024030022221101111100202000200010111000220202220002202000232000200322201100022222010011110320200322200110100042220202110111001010001000111004030020031001100001000030023000001000100010011001000010100000101),
    (49, 0x12100113001110013100131000000000000000000000000),
    (173, 0x10100600000010110000000110110000000000000000000100010201003000001101023000002000000002000110100110000000000101006000000011010066000000000010110000000110110000000000000000000),
    (64, 0x20000000100200000020000010000100002000020001000000010000000000),
    (50, 0x101110201220101110),
    (129, 0x100111110031001110011100111001100002100111110011001111100310011111003100111000000000000000000000010000303030000000000000000000000),
    (75, 0x100100210010010010000003100100110010021001002000000000000000000000000000000),
    (181, 0x101000111002030200011000101000101010001000000200300000204000010100011100101010002200110011100100020030000101001000002000000100100002010010000010000010000100000012000020000100000000),
    (129, 0x1111000010000001110011100111001110000000000000011110000200000011110000300111100003111111111111000000003000030010060060000000000),
    (75, 0x1000000100100100100000000100000010000001000011110000200002001002002000000),
    (50, 0x12100000000000000000011100012100012100000000000),
    (181, 0x1000010111200301001011000010000101100001010010001000030001000010000101111001010010220000111100003000030200000003002100001010010003000010001000000001100000002020000220000000000000000),
    (49, 0x100102002020020200201001030020300203002000000000),
    (241, 0x10110001000036000101000010100101000010101000010010000010010000010111000103200003022000101100030000010111000303301010010110100101100101000100100030000300100600600000000000010000004000000600000000000000000000000000000000000000000000000000000),
    (280, 0x10100001100011000100001100001010000101010000100100000200200000010100004002200021100010320000302200000011000100002002200020001101000000110000220200101001010040003000210010100010010000300003001000010000000000000100000040000000100000000000000000000000000000000000000000000000000000),
    (210, 0x10000060063000036100001000001001100001100000002002210000101000200200000003003300000100110003001000000000033000011003000000030033003010000010110100002030010010100003001000000060000010100203000010100010000101000),
    (214, 0x100000200220000022100001000001001100000110000000400331000010100020020000000200220000010011000200100000000000220000011002000000000200220020100000101101000020300100101000020300101000400002030000010030000100000001000),
    (140, 0x10000100022000001100100001000110000032001000010000000020000002001111001001003200110002000100010100002030000000000001000000200011001100010001),
    (210, 0x10000630600000036101300100010100001102000000002201000000111011002000201010020002000033000011001000000103000000003300300101003000010001030000003301000000110003000030300001011100301001000000000000000000000000000),
    (214, 0x100000220200000022101200021000100000110400000000330100000011101100013000101002000200000220000011001000200002000000002200200101002000200100020000002201000000110002000020200001110030100100000000000000000000000000000)
  ],
  #[
    (140, 0x1113200010100011000000111110002030001100000010000100001100300000210000010000002001003000001000010100000130000030000004001001000003000010),
    (210, 0x101133101110036063006010110111012023021000110101100101001011101101001100003022033110100003303006101120220200002202001100002022010100003000100003000100003000010000000000000000000000000000000003001003001000000000),
    (214, 0x1011321011100110011001010110111012023031000220040220020300101110110100110000302203211010000330200100004301011202203000022030022101000030001000020001000020000100000000000000000000000000000000000002001002001000000000),
    (140, 0x11321010100202001010111120203001010020201111001001321100003200200110101020203000002300000011000002200000000000000000000000001111000022001001),
    (140, 0x10200022010001100100011010001102000320020002110003000220100011000000030002200000000010101000110300032000000030003200000000040211000020000200),
    (140, 0x11320101010000111111020302000011111132110000320101010203020000230000000024000300301001001003000010100000000101001030030010010000304000000001),
    (210, 0x101133101101006001011011101202203010001000020101110110100002000013311010000330300006101120220200002202000010000110100000000330110100110030011003000000000003030300101010010000033030000033030010000000000000000000),
    (214, 0x1011231011010020001011011101302203010001000004010111011010000200001231101000023030000210113022020000320200001000011010000000011002200200110010022002000000000000010101002020200200000220200002020010000000000000000000),
    (210, 0x10630001013001010006003600000010101100010101101002030200010010011000001001000020330000101100000110030001101010003000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (214, 0x100110001013001010001001100000010040220001010110100203020002003002200000100100002001100000202200000110010002201010003000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (140, 0x10002022000101111000101100030221110002032000101100000000020320000200010110003032000000000303200004000000000000000010100203000000011000002400),
    (210, 0x100000361000000001000000110110000000000000000101000000000003300001101003000000000000000110110100110000000000300101000600000000001100022020001100000000000000000333000000011100010030000100000000000000000000000000),
    (214, 0x1000001101000000001000000220041000000000000000010100000000000110000022002002000000000000000001101101001100000000003001010001000000000011000220200022000000000000000001110000000222000200200001000000000000000000000000),
    (49, 0x1100022000220002200011000320003200032000000000),
    (241, 0x1100011000000003110001100000110000011000000000020011100000110000000000100020001100000110000000000300030001100011000000003100111111010000000000001000001000030000100000000010001022022020010000000000003300001001000033003000110000000000000000000),
    (280, 0x1100001000101001100000000311000110000000000002001110000002000202000041100000000001000200001000101000200020200002000020202000000000000001000100001001110001011010000000000001000001000000101010000000001000102200000202200100000000000001100000200200000220020000110000000000000000000000),
    (185, 0x0),
    (214, 0x10010002001001000000000000000003010133000000001330000000003310000000031013300000011110000000000201000000000220100000000022010000000000000133100133000000000331011011100000000000000000000000000000000000000000000),
    (86, 0x0),
    (185, 0x0),
    (214, 0x0),
    (75, 0x1001001001000000001000000100000010000001000011110000002002001002002000000),
    (129, 0x1110011100111001110000000000000011110000100000011110000200000011110000300111100003111111111111000000000030030010060060000000000),
    (50, 0x11200011100011200011200000000000),
    (181, 0x1000010110000101001000300001000100001000010111100102003011000010000101111001010010220000111100000000000200330000203100001010100100003000010000000000002020000110000220000000000000000),
    (181, 0x10100111000032234000011111001010011100101110100110200321100111111100002222201001101001104000020220000111110200320100110200004022010100002203300303010110010011110030022340010101011),
    (50, 0x111102223011110000112011111111022221111011112122),
    (75, 0x222000000000000000022200000000000000000000111000203030000001110000000),
    (129, 0x111000000000000000000000000000011100000000000000000000111000002030300000026600000000000000101010000000000000000000000000000),
    (130, 0x11110200000000230000110023002300000001011002230001000101003133010000100111000200020210022300040002021002230004000202001111010000),
    (152, 0x111111110001000000002300001100230023000000020311002233002200060002020033113333000600001100111100110002000202110022330022110022330022001111111100010000),
    (130, 0x1000011100200000001002300010001000000200000010020020000001000000030000133001000000000000001000011100100000000000000000000000000000)
  ],
  #[
    (152, 0x10000000011100100010023002000600020000002000000100200200000020003000000001330060000000000000020000001002002100000000111001000000000000000000000000000000),
    (49, 0x100102002010010300203002030020000020020200200000),
    (280, 0x10100001010100001001000002002000010100001100011000100001100000010100004002200021100010320000302200000011000100002002200020001101000000110000220200101001010040003000210010100010010000003003001000010000000000000100000040000000100000000000000000000000000000000000000000000000000000),
    (241, 0x10100001010010100001010100001001000001001000101100010000360000010111000103200003022000101100030000010111000303301010010110100101100101000100100000300300100600600000000000010000004000000600000000000000000000000000000000000000000000000000000),
    (280, 0x1000010010001100000010020020001000110002200110001100110010111110010110000030220001000100022001001100001100001000340022000340010010110101111000010030004002011010010000100000220000220000011000000001000011000000000100011000004222000002200000100011000000000200020100022200010001010000),
    (241, 0x1000010010001111000001000001000010010010001000100010063001011111100030220001000111000001000030000000034000010010101111000100010010100100001010100000000000000000000000000000000000001010000000004060000000000000000000002030300000026600000000000),
    (49, 0x1201110000011210000022001100000000000000110000011),
    (181, 0x10111020032010011110010100111000011111000032234001010011111001111102003200001111101001100020040220100110000222220100110004002022010100303000022033001110000322340000111110010100111),
    (50, 0x1210011110111102223000101111111201111122102222111),
    (129, 0x1110000000000000000000000011100000000000000000111000000020303000026600000000000000000010101000000000000000000000000),
    (75, 0x2220000000000000022200000000000000000111000002030300001110000000),
    (241, 0x1000100010063010000100100011110000010000010000100100100010101111100030220000001000111001000030000000034000010010101111000100010010100100000000101010000000000000000000000000000000001010000000004060000000000000000000000020303000026600000000000),
    (280, 0x1000110002200110001100110100001001000110000001002002000110101110010110000030220000022010001001001100001100001000340022000340010010110101111000010030004002011010010000002200010000220000011000000001000011000000000100011000004222000002200000100011000000000200020100022200010001010000),
    (49, 0x1201111100000212200000001100000000000000111100000),
    (181, 0x10111102000302200110010110000000200302222001011000020402211110300030220000000300202222010001011000000040202210100111020030011110110002022341001000111001002234011000101111100100011),
    (129, 0x111100331100002020202222111111111100330000302030323300110060060110100001111011110002333000000000000001010110000203033000000000000),
    (75, 0x110021000030202022111111100200002020303200100200200002223011110001111000000),
    (50, 0x101111110201111220102221110),
    (173, 0x10060000110000200000000100000000001110002002000300000300000000020010000300003000001000000001000000020030000300010000000000000000000000001010200000002000000020000020000000000),
    (64, 0x1100110111002010003100100100000200000001000000020000010000000000),
    (173, 0x1106001101101000101100001011010110110100100300010110000110033003000101100001003201000000000000001000000002000000000000000000000000000100000020000000000000000000020000000000),
    (64, 0x200100000002000000010020020001000000200010000001000000000000000),
    (241, 0x1111003300000611001010111100002020202222000010101111111111002020222200002020222211110010101111003030323300004003000060003300003020303233001100600600000300001010111100002030323300000100000000011000010100000030000111101111000203040002333000000),
    (280, 0x1110110030220002020020010110010111100002022330000111111101100202043222000020332221011000020220010111100303022222000042020020000100101003022000030222200101100001011000202002000011110000202222200010100100000001011011100110101100022031000022000111011111000222204040002223301100000101),
    (49, 0x111110000211220000121110000),
    (185, 0x1010000000033000000003310010200001002002000000002021001000020100200200000101100000000022002002010000000000220020020100100110101000000000000000000000000000010000301003003000010031030300),
    (214, 0x1010000000002200000000022100000001300103030000000303100000000100030100300300000000001011000000000000000033030030100000000000330300301001011010100000003000001000000030010001000100000000000000000000000000000000000000),
    (185, 0x1010000000033000000003310010101020000100200200000020210020201000020100200200000000000101100101000000002200200201000020020000000022002002010000200210011010100000000000000000000000000000),
    (214, 0x110000000002200000000022100200103000100300300000003033100101003103030000001110010000000000330030301000100000000000033003030100010001001101010000000000000000000000000000000000000000000000000000000000000000000000000),
    (86, 0x0),
    (75, 0x100020202003202222110020010111100020303002200200001111110010011002001100200),
    (129, 0x110002020200222210111100010101011111003300000001110111100020202020002030300323300330100026621111001100000001100300000011003000000)
  ],
  #[
    (181, 0x10110002020000300222010022220011110010111120000203211001200211011011000202000020032230000203201010100011110300022220010111110000101111001100100030020230011000000300202300001100011),
    (50, 0x1110222011100011200011100011200011200000000000),
    (214, 0x100000100110000011000000040033100001000002002200000221000010100020020000000100110000020022000200100000000000110000022002000000000200220020100000101101000020300100101000030010000100000001000001010020300040000203000),
    (210, 0x10000010011000011000000020022100001000006006300003610000101000200200000001001100000300330003001000000000011000033003000000030033003010000010110100002030010010100002030010100001010001000010100000100300000006000),
    (140, 0x10000100302000010100100001001010000202001000010000000020000002001111001001000302000010100000000000020000001000110023000100020011001100010001),
    (214, 0x100000110400000000330100000011101300100010100000220200000022101100200020101002000200000110000022001000000202000000002200200101001000020002010000001102000000220002000020200001110030100100000000000000000000000000000),
    (210, 0x10000110200000000220100000011101200021000100006306000000361011000130001010020002000011000033001000100003000000003300300101001000100300010000001103000000330003000030300001011100301001000000000000000000000000000),
    (140, 0x1110302000110011000000111010100023001100000010000100001100300003010000100000004001000030000100010100001030000200000002001000010000300010),
    (214, 0x1011012023031101100022004022002030010111011321001100110010101101101100110000302202022031011000022030022110132000033020010000430100100030001000010002000020000100000000000000000000000000000000000002001001002000000000),
    (210, 0x101101202302110110001101011001010010111011331003606300601011011011001100003022020220210110000220200110000202201101330000330300610010003000100001000300003000010000000000000000000000000000000003001001003000000000),
    (140, 0x11203020110202001010111010102301010020201111001001203020101010000032000000220000011011230000230010020000000000000000000000001111000022001001),
    (140, 0x10200302010010120002001010010102002021000100110003003020100101000000030030200000040200001001010300202000000030020200000010100011000020000200),
    (140, 0x11030202110000111101010123000011111103020201010100003200000000421123000023000300301001001000030400100000000101001030030010000101003000000001),
    (214, 0x1011013022031101010001000004010111011230100200010110110110000200001302202101100003202000010000111012300002303000021001000000022002011000110022001002000000000000020202002001010100000220200002020010000000000000000000),
    (210, 0x101101202203110101000100002010111011330100600101101101100002000012022021011000022020000100001110133000033030000610010000000110103300110011003003000000000001010100100303030000033030000033030010000000000000000000),
    (214, 0x10040220001010120302001010002003002200000100110001011010030001001100000010100002002022000001100000110022000100110003000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (210, 0x1010110001010120302001010001001001100000106300010110100300060036000000101000020101100003300000110011000300110003000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (140, 0x10030022001001111001001100200221110030032001001100000000300320000400100110020032000000002003200002000000203001010000000240000011000000000000),
    (214, 0x1000000220041000000000000000010000011010000000010010000000000220020000110002000000000000000001101011001100000000000220200011000220000000000000101003000100000000000002220002000000111000200001000000000000000000000000),
    (210, 0x100000011011000000000000000010000036100000000100100000000001101000033003000000000000000110101100110000000000022020001100011000000000000010100300060000000000000111000100000033300030000100000000000000000000000000),
    (181, 0x10110000000300202222001011000040202200101111020002032001111110000000200302222030002032010001011000000020402201101011000223410010110100011111001000110011112003011020002234100100011),
    (75, 0x100003020202211111002111100002020303200200100200200222300011110001111000000),
    (129, 0x110000202020222211111111003311111100003020303233003300110060061010100111100011110002333000000000010101100000000203033000000000000),
    (50, 0x11111110022211110011121220),
    (130, 0x1001113001331300221000000230011002300230011001111300221130022100020000010000000100110000000101000002002300000200230000020023000100),
    (152, 0x11001111113300113333113300221100000023001100230023001111001111113300221111330022110000002300110023002300000100000300000003002300000002030000030023000100),
    (130, 0x100000300000000000200000000000130021011001101300210130021002000000000100000000000000000000010000010100000000100000000000000000),
    (152, 0x1000000000300000000000000020000000000013002002100000000000200000000000110010011013002002101300200210010000030000000000000200000302000000100000000000),
    (49, 0x1200111211100101000000000000000000000001300113001),
    (280, 0x10100011000010002000100101102200011000020002200100111100011001000220011000022000111100020222000002220000101110110010010010000340000010001100000010100011001001000101000003020200010000000100001000010011000330220110001100100011000020020000110000220020000220000110000000000000000000),
    (241, 0x10100011110000101000202020001010100101000100000001001100000000000001111000000011110002030000002330000101100010001000000000000010100010000000000010110003000100000000000100100000022010000000000000001001000033000033003000110000000000000000000),
    (49, 0x1100022000110003200032000320000000022000220000)
  ],
  #[
    (280, 0x1100011000000000000200111000010001010011000000003110000002000202000041100000000001000200001000101000200020200002000020202000000000000001000100000011110001011010000000001000000001000000101010000000000010102200000202200100000000000002002000001100000220020000110000000000000000000000),
    (241, 0x1100011000001100000110000000000200111000110000000031100000110000000000100020001100000110000000000300030001100011000000003001111111010000000001000000001000030000100000000000101022022020010000000000001001000033000033003000110000000000000000000),
    (86, 0x10111120120210000000000022101020001110201000000000003300010301010100010103000101030001),
    (172, 0x1110100110000000013013330300100000000004040033100000000110133030011010000001001000200000100000000002020022001101000201000000000000110111010011010000113300110000113300110000),
    (188, 0x11001010110000110100010100011133003300303011000011030003030003001010000030300000000000000011000011000000000000220000221111000011330000001010000030300000000000000000001100001100002200000000),
    (86, 0x1110101010102000102210000000000022010202120111020001000000000003301030001000100011101),
    (172, 0x1101100111011111110133030011013303300100004040000000033110133331301001001000200110100002020000000022010002001101001100111101000000000000000000000000000000000000000000000000),
    (188, 0x101011100001110010101100110000101000303000000000004400303033100001110030303300110011003300100001000010000100001100110001001000000300300040040000000000000100100000030030004004000000000000),
    (86, 0x3010303000000010020000010100000202000002020000020000000000000000000000000000),
    (172, 0x1111111100000000000000303310113033303300004000400000300112033002002000020111011001001000020112033002002112033002002000000000000000000000202001100110011001100000000000000000),
    (188, 0x10101010111101010101010101011300003020303011330203030103020302010101000020303000000020000211110000113300000101010000203030000000200002100001000000000000000020000200110011000022000022000000),
    (188, 0x1011111010100101010100101010101010203000000002400002402023311030200302030200302020211003300110011000101001010000420303003020000004200010100101000042030300302000000420011001100200200200200),
    (188, 0x10010101111100101011000000111300003003030211330030302100000011001010100003030200000000441111113300101010000303020000000044110000010103030000400000000400004000010103030000400000000400004000),
    (86, 0x3010303000000020001000200020000000000000000000100000100000300000300000300000000000),
    (172, 0x1111111100000330311013303330300000000404011330200111111010011113302001111330200110000000200200100200200000000000020020010020020000000000000000000000200000200000200000000000),
    (86, 0x200000103000103030000010000000000000000000000000000000000000000000000000000),
    (172, 0x20020020000020300004000000400000103030000030000000000000000002002000000100200200000002002000000100200200000000000000000000000000000000000000000000000000000),
    (130, 0x111111010000110000220002000011000000020000223221011110002322111000000011111102111000111111100011100043331110001110004333111000),
    (152, 0x1111111000000100001100003300030000110000000300003633331000000111110006333311110000000000111111100000021111000111111111000000110033110000110033110000),
    (130, 0x1110000111111111111113220002111322000022111322322000011000200002200001100010002000211100001111111111110110000100010000000303000000),
    (152, 0x11110000111111111111113333000611113333000063111133330000110003000033000011000100001111000011111111111011000000000000000000000001000001000000030030000000),
    (188, 0x11010111010001011010001011111133003302021103000302203000302211010100020300000024000024001111000100010110300030320000420000440100010110300030320000420000440000000001010002030000002400002400),
    (86, 0x3000000000000020000010002000200000000000000000000000000010000010000000000000000000),
    (172, 0x30000000400000040000000000002002002000000000000000200200000000000000000000020020000000000010010010002002002000200200200000000000000000002000002000000000000000),
    (64, 0x1000001001000200200130100010010010010000000000200000100100100100),
    (173, 0x10000001000000000000000200000100000060000200200200000100200100002000000000200000000030000030200100000200100002000000100100000010000000000000001000001000000600100006000000600),
    (64, 0x1111001101021202011013023023020000112030212030200000110000021100),
    (173, 0x11011011011101101101100001101110111010610110130220201111012022022202202202100001101110133030610110130330306610010003000010030001003000000000000000000300300100000100300300000),
    (64, 0x1111011011120211012032032030000002013021130210000201000102020000),
    (173, 0x11011011011101101101010001000000020110111010006101101203202002000111012022022202202202010001000000010110133030006101101303303006000610010000000110103011001101030330300000000),
    (280, 0x1100010111000200223301001111101111101110020200020002321002200011100023030222024030022221101111100010111002020002000220202220002202000200322200023201100022222010011110320200322200110100042220202110111001010001000111004030020031001100001000030023000001000100010011001000010100000101),
    (241, 0x1100010101011100020202002222010100111110111111110000060033000110002020202220202002222101111000101010111000003000203030233000000300020303003233003301000266201010011110303003233000010004060211110000010011000020030001100000030000300011000000300)
  ],
  #[
    (49, 0x12100113001110000000000000000000000000013100131),
    (64, 0x200100000002020001000000100010000000100000000000020000200),
    (173, 0x10110000000110110000000000000000000101006000000100010201000001101003023000020000000200000110100110000000000101100000001101100000000000000000001010060000000110100660000000000),
    (64, 0x1011111001002010003100000200000001001001000000020001000000000000),
    (173, 0x10000200000000100000000001111006000010002002000030000000003000020010000010000000003000030001000000020030001000000030000000000000000000001010200000002000002000000200000000000),
    (64, 0x2001000000020010001000002002000200010000100000000000000000),
    (173, 0x1101000101100001011010110110110600110100100010110000300110001011000033003001003201000000000000001000000200000000000000000000000000000100000200000000000000000000020000000000),
    (280, 0x1100101111000020223300001111111110110030220002020020010101100202043222000020332221011000020220010111100303022222000042020020000100101000030222200302200101100001011000011110002020020000202222200010100100000001011101100110101100022031000011102200011111000222204040002223301100000101),
    (241, 0x1100101011110000202020222200001010111111111111003300000611002020222200002020222211110010101111003030323300004003000060000030203032330033001100600600001010111100000300002030323300000100000000101000010100000030011110001111000203040002333000000),
    (49, 0x111000011211000022121000011),
    (86, 0x0),
    (214, 0x300013301000031330133001000000000331000000010010010010002000000000011001100330011003300100000000033100010100000000022000200000000022010000010001110100000000000000000000000000000000000000000000000000000000000000000),
    (185, 0x0),
    (214, 0x0),
    (185, 0x0),
    (214, 0x313301000003000133010000003300100000000033100000000000010010010010002000000000000001100110000000330010000000003313300110101000000000220002000000000220100000000000011110100000000000000000000000000000000000000000000),
    (185, 0x0),
    (86, 0x0),
    (214, 0x0),
    (185, 0x0),
    (152, 0x2300001100230023000033113333002233111100111111110011111111002233111100223311110000230000110023002300000000020303000003000000230100000300000023010000),
    (130, 0x230000110023002300003133002231100111100111110022311002231100000001010100000100000011020000020000002302000000230200000023010000),
    (152, 0x30021002103000000000002000000000000000000010000000000020000000000000000000100110011030021002103002100210000300020003000000000002000100000000001000000000),
    (130, 0x3002110300000002000000000000000000010000010011103002110300211000010001000100000000000000000001000200000000000000001000000000000000),
    (214, 0x3010100300300000000000031103030000000033100000000110000000002200000000022100000000111000000000303000000000330100003030000000003301000111010100000000000000000000000000000000000300000100300100010001000000000000000),
    (185, 0x2010100200200000000201010020020000000020210010100000000330000000033100101100020020000000022010000200200000000220100001110101000031103030000003010100300300000000000000000000000000000),
    (214, 0x31103030000000030101003003000000033031000110100000000022000000000221000210110001030030000000003301000000103003000000000330100000010011101010000000000000000000000000000000000000000000000000000000000000000000000000),
    (185, 0x2010100200200000000000000201010020020000002021022000101000000003300000000331011000101101100002002000000002201002020000020020000000022010020200000111010100000000000000000000000000000),
    (86, 0x0),
    (172, 0x3303110100110100003101330330010000000000404003310000000011011001100000000001001000200000011010100000000002020022000201000000000000110111010011010000331100110000331100110000),
    (86, 0x2010001210102210000000000022101111110200010100000000000330301010100010301000103010001),
    (188, 0x3030001010000000000000000033110030303311000011030030030030001010111100001101001001001000001100001100002000022000021111000000003030001010000000000000003311000000002200001100001100000000)
  ],
  #[
    (172, 0x3101330311010011013330300100004040000000033110133331110100111011111001001000201001101000020200000000220002001101001100111101000000000000000000000000000000000000000000000000),
    (86, 0x21010201000120210000000000022010202101101010111020100010000000000033030001000100011101),
    (188, 0x331100000030300010100000000044330030301000011133003030001100110010101000011111001010001100000010000110000100000011110000000300030100014000040000000000000000030003010001400004000000000000),
    (188, 0x20301010000002400002400003311020233110300300220300300221101011111010010011010010011110011110000420300300320100100114000040000420300300320100100114000040000000203010100000024000024000000),
    (172, 0x200200200000300000000400000040000000000000000000000000200000020000000000000000020000002000000000000000010010010002002002000200200200000002000000000002000000000000000000000),
    (86, 0x2000003000000000000000010002000200000001000000000000000100000000000000000000000000000),
    (152, 0x63333111111110000000003000033000011000011000000033333000036100000011111000011100000011111000011100000020001111111111111000000003311110000003311110000),
    (130, 0x2322111111000000200002200001100001100000002322000022101111000011101111000011102000111111111100000043331111110000004333111111000),
    (152, 0x30000330000110000110001000000063333111111110000633333111133330000111111111111110000111111111111110111000000000000000000000000000030000010010030000000),
    (130, 0x2000022000011000011000100020002000232211111100002232211132232200001111111111111100001111111111111101110000000000300010103000000),
    (172, 0x2033110020020000200000303301011303330330000400040000030011111111000000000101111001001000020203311002002203311002002000000000000000011000000020200110011001100000000000000000),
    (86, 0x20000010000030010303000000010000000100000202000002020000020000000000000000000000000000),
    (188, 0x20303001010100000002000020031000203030311020303033103020302010101011101010101110101010111110000000203030010101000000020000233110000000010000100000000200002000000002200110011000022000000),
    (188, 0x331100000203010100000024000024330202110302000320302000320202110101110101000110101000110101001111000000420303000320101000110000000042000042030300032010100011000000004200111120000220000200),
    (188, 0x3030200101010000000044003100003030231100303023310000001100101011110010101111000000111111000030302001010100000000443311001100000040303010100000040040000000000040303010100000040040000000),
    (172, 0x3302110011003303011013303330300000000404011111111001101110011330211001133021100110000200020000100200200000000020002000010020020000000000002000000000020000000000200000000000),
    (86, 0x2000003001030300000001000200020000000001000000000010000000000300000300000300000000000),
    (172, 0x20020020000020030004000000400000103030000030000000000000000000000000200200000000000100200200200200000000000100200200000000000000000000000000000000000000000000000000000),
    (86, 0x200000100300103030000010000000000000000000000000000000000000000000000000000000000),
    (152, 0x331133330006000000002300001100230023000000020333002211002200060002020011111111000100001100111100110002000202330022110022330022110022001111111100010000),
    (130, 0x31330100000000230000110023002300000001013002210001000101001111020000100111000200020230022100040002023002210004000202001111010000),
    (152, 0x30000000013300600030021002000600020000002000000100200200000020001000000001110010000000000000020000001002002100000000111001000000000000000000000000000000),
    (130, 0x3000013300100000003002100010001000000200000010020020000001000000010000111002000000000000001000011100100000000000000000000000000000),
    (86, 0x0),
    (185, 0x0),
    (214, 0x10010002001001000000000000003101330000310133001330000000003310000111100000201010000000002200000000022010000001331000013300000000033100000011011100000000000000000000000000000000000000000000000000000000000000000),
    (185, 0x0),
    (214, 0x0),
    (50, 0x11110011110021220),
    (75, 0x100100100100000031001002100100110010021001002000000000000000000000000000000),
    (129, 0x100111001110011100110000210011111003100111110011001111100310011111003001111000000000000000000000000010303030000000000000000000000),
    (181, 0x101000101010001000000300200000402000010100011100202030001100010100011100101010002200001111101000000020100101001000100000000000102003010010002000000000000011000012000020001000000000)
  ],
  #[
    (50, 0x111102223011110112011111022221011112011101120112),
    (181, 0x10101011002200334001100111000022033001011101001102003200202010111101011002200222010011010010011110011001110200320100200222200101110100110100110010101011110200030023020003002301011),
    (75, 0x22200000202020000000000222000000111000111000000000000000000000000000000),
    (129, 0x11100000202020001010100000000000000000000111000000111000233000000000000000000000000000000000000000000000000000000000000000000),
    (50, 0x101110201220101110),
    (129, 0x100111110031001110011100111001100002100111110011001111100310011111003100111000000000000000000000010000303030000000000000000000000),
    (75, 0x100100210010010010000003100100110010021001002000000000000000000000000000000),
    (181, 0x101000111002030200011000101000101010001000000200300000204000010100011100101010002200110011100100020030000101001000002000000100100002010010000010000010000100000012000020000100000000),
    (129, 0x1111000010000001110011100111001110000000000000011110000200000011110000300111100003111111111111000000003000030010060060000000000),
    (75, 0x1000000100100100100000000100000010000001000011110000200002001002002000000),
    (50, 0x12100000000000000000011100012100012100000000000),
    (181, 0x1000010111200301001011000010000101100001010010001000030001000010000101111001010010220000111100003000030200000003002100001010010003000010001000000001100000002020000220000000000000000),
    (49, 0x1100022000220002200011000320003200032000000000),
    (241, 0x1001011000300000100101000010100101000010000020010001000010100100010002000000001001011000300000100001010010003000300000000101011111100000000000001000001000000030100000000010010022020220100000000000000330000100100000333001001000000000000000000),
    (280, 0x1001001000001011100030000010010100001000002001000100001002000000042021001000100020000000001000001010200000002202000022000200000100010000000000001010110001101100000000000001000001000000101010000000001001002200000220201000000000000000110000020020000002220001001000000000000000000000),
    (210, 0x10000360000060063100001000011000000020022000001001110000101002000200000033000011003000000030033003010000000000300330000010011000300100000010110100100101000020300003001000000060000010100203000100001010000101000),
    (214, 0x100000220000020022100001000001100000004003300000100111000010100200020000000220000011002000000000200220020100000000002002200000100110002001000000101101001001010000203000020300101000400002030000010030000000100001000),
    (140, 0x10000100022000001100100001000110000032001000010000000020000002001111001001003200110002000100010100002030000000000001000000200011001100010001),
    (210, 0x10600000036000063101300100010101000000110000110200000000221011002000201010002002030000003301000000110003000030300001010000330000110010000001030000000033003001010030000100011100100301000000000000000000000000000),
    (214, 0x102000000220000022101200021000101000000110000011040000000033101100013000101000200202000000220100000011000200002020000100000220000011001000200002000000002200200101002000200100110010030100000000000000000000000000000),
    (140, 0x1113200010100011000000111110002030001100000010000100001100300000210000010000002001003000001000010100000130000030000004001001000003000010),
    (140, 0x10002022000101111000101100030221110002032000101100000000020320000200010110003032000000000303200004000000000000000010100203000000011000002400),
    (210, 0x10000361000000000010000011101000000000000000010010000000003300000111000300000000000001011010100110000000000300101000600000000010100202020001100000000000000003003300000100010110000300010000000000000000000000000),
    (214, 0x100000111000000000010000004220100000000000000001001000000000011000000222000200000000000000010110101001100000000003001010001000000000101002020200022000000000000000010011000002000202200002000100000000000000000000000),
    (210, 0x110133110101036006630011010111012302020010011100101011001101110101001100002203033110100003303006110122020200002202001100002202010010000300010000000000000000003001003001000000000000300010000300001000000000000000),
    (214, 0x1101321101010011001110011010111012302030010004220020302200110111010100110000220303211010000330200100004301101220203000022030022100100003000100000000000000000000002001002001000000000000200010000200001000000000000000),
    (140, 0x11321010100202001010111120203001010020201111001001321100003200200110101020203000002300000011000002200000000000000000000000001111000022001001),
    (140, 0x10200022010001100100011010001102000320020002110003000220100011000000030002200000000010101000110300032000000030003200000000040211000020000200),
    (140, 0x11320101010000111111020302000011111132110000320101010203020000230000000024000300301001001003000010100000000101001030030010010000304000000001),
    (210, 0x110133110101000601101011101220302001000200010110111010100001000023311010000330300006110122020200002202000010000101001000000330011100110030011000300000000000330300010011010000303030000303030001000000000000000000),
    (214, 0x1101231101010000201101011101320302001000040001011011101010000100002231101000023030000211013202020000320200001000010100100000001100022200110010022000200000000000001101000200220200002020200002020001000000000000000000),
    (210, 0x100630000113000110000366000001000111000001101101000220300001110010000010100002000330000111000000110030001101100030001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  ],
  #[
    (214, 0x1001100000113000110000111000001000220400000110110100022030000222003000001010000200011000002202000000110010002201100030001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (49, 0x100102002020020200201001030020300203002000000000),
    (241, 0x1000110001000360010001100000110000011000100100010001000100100100000111000102300022030010000011100030330100011000301011000110001101010100100011000000000000000000000000000000000000000003000030010060060000000000001000000400000060000000000000000),
    (280, 0x1000100110000011000100011000100011000001001000100010002002000100000100220004000021100010230002203000001100000100220002000020001011000000110000202200101100010003040000201010010001100000000000000000000000000000000000000003000030010000100000000000001000000400000001000000000000000000),
    (185, 0x0),
    (214, 0x10010002001001000000000000000310133000000003101330000000013300000000033100000000011110000000000201010000000002200000000022010000000000000133000000000331001331011011100000000000000000000000000000000000000000000),
    (86, 0x0),
    (185, 0x0),
    (214, 0x0),
    (75, 0x1001001001000000001000000100000010000001000011110000002002001002002000000),
    (129, 0x1110011100111001110000000000000011110000100000011110000200000011110000300111100003111111111111000000000030030010060060000000000),
    (50, 0x11200011100011200011200000000000),
    (181, 0x1000010110000101001000300001000100001000010111100102003011000010000101111001010010220000111100000000000200330000203100001010100100003000010000000000002020000110000220000000000000000),
    (181, 0x10100111000032234000011111001010011100101110100110200321100111111100002222201001101001104000020220000111110200320100110200004022010100002203300303010110010011110030022340010101011),
    (50, 0x111102223011110000112011111111022221111011112122),
    (75, 0x222000000000000000022200000000000000000000111000203030000001110000000),
    (129, 0x111000000000000000000000000000011100000000000000000000111000002030300000026600000000000000101010000000000000000000000000000),
    (181, 0x10111020032010011110010100111000011111000032234001010011111001111102003200001111101001100020040220100110000222220100110004002022010100303000022033001110000322340000111110010100111),
    (50, 0x1210011110111102223000101111111201111122102222111),
    (129, 0x1110000000000000000000000011100000000000000000111000000020303000026600000000000000000010101000000000000000000000000),
    (75, 0x2220000000000000022200000000000000000111000002030300001110000000),
    (181, 0x10111102000302200110010110000000200302222001011000020402211110300030220000000300202222010001011000000040202210100111020030011110110002022341001000111001002234011000101111100100011),
    (129, 0x111100331100002020202222111111111100330000302030323300110060060110100001111011110002333000000000000001010110000203033000000000000),
    (75, 0x110021000030202022111111100200002020303200100200200002223011110001111000000),
    (50, 0x101111110201111220102221110),
    (173, 0x10000600110010000000000000200000001110002002001000000020030000300010000000000000000000000000300000300000000020010000300003000001000000001020100000002000002000000020000000000),
    (64, 0x1100110111002010003100100100000200000001000000020000010000000000),
    (241, 0x1111000006003311000010101111001010111100002020202222111111000020202222002020222211110000030000101011110000203032330000010000000000101011110030303233000040030000600033000030203032330011006006011000000300001010000111101111000203040002333000000),
    (280, 0x1110110002020020030220010110000111100101111000020223311101100002033222002020432221011000020220002020020000111100002022222000101001000000010100101111003030222220000420200200001001010030220000302222001011000010111011100022030011010111000022000111011111000222204040002223301100000101),
    (49, 0x111110000211220000121110000),
    (173, 0x10106010110110000111000001101101011011001000300011100000110030033000111000010030210000000100000020000000000000000000020000000000000000000000001000000002000000000000000000000),
    (64, 0x200100000002000000010020020001000000200010000001000000000000000)
  ],
  #[
    (241, 0x10100010006300101000100011100001000100000101000010010011001111100022030000001000111001000000030000034000010100101110010100010100011000101000000000406000000000000000000000002030300002660000000000000000001010100000000000000000000000000000000),
    (280, 0x10110002200001101100011001010001000100001010000200200111001110011010000022030000022010001001001100001100001000340022000340010011010101110010010004030002101001100010001100000422200000220000010001100000000020002010002220001000101000000000220001000022000001100000000100001100000000),
    (49, 0x1201111100000212200000001100000000000000111100000),
    (130, 0x11110000002300110023002300003133100223110011111002231100223102000000000001010100000001000011000200002300020000230002000023010000),
    (152, 0x111111110000002300110023002300003311333311002233111100111111110022331111002233110000002300110023002300010000000000020303000000030000230003000023010000),
    (130, 0x1000001300210300000000000200000000000000011001101300210130021000020000000000010100010000000000000000000100000000001000000000000000),
    (152, 0x10000000001300200210300000000000000020000000000000000000002000000000000000110010011013002002101300200210000100000003020003000000000002000000001000000000),
    (49, 0x1100022000110003200032000320000000022000220000),
    (280, 0x1001010000100000200100010010010000010111000300000100001002000000042021001000100020000000001000001010200000002202000022000200000100010000000000000101110001101100000000001000000001000000101010000000000100102200000220201000000000000000200200000110000002220001001000000000000000000000),
    (241, 0x1001010000101001010000100000200100010010110003000001000010100100010002000000001001011000300000100001010010003000300000000010111111100000000001000000001000000030100000000001001022020220100000000000000100100003300000333001001000000000000000000),
    (49, 0x1200111211100101000000000000000000000001300113001),
    (280, 0x1000010011000000101000210001102200011000022000002010111010002200011001011000022000111100020222000002221000001110110010011000000110000034000001001010000001110001000101000003200020000010000010000000101011000330220101000110001100100200200001100000022200000220001001000000000000000000),
    (241, 0x1000010011110000001010101010002020210001000100000000101010000000000001111000000011110002030000002331000001100010100000000000001000001100030100000000000001000100010000000010100000022001000000000000010010000330000003330001001000000000000000000),
    (50, 0x1210011110111102223101111201111102222011101210121),
    (181, 0x10111020032010011002020010101011001100111002200334000022033110101100111020032001100111010000222220100110022002220100001111100101110100110100110010111010110002030023000203002300111),
    (129, 0x111000002020200010101000000000000111000111000233000000000000000000000000000000000000000000000000000000000000000000),
    (75, 0x2220000020202000000222000111000111000000000000000000000000000000),
    (49, 0x1200111211100113001130010100000000000000000000000),
    (241, 0x1000100010000000100001001111000000101010101000202021010010000000000000001111000011110002030000002331000001100010100000000000001000001100030100000000000001000100010000000101000000022001000000000000033000100100000003330001001000000000000000000),
    (280, 0x1000110220001100002200000210000100110000001010002110101010002200011001022000110000111100020222000002221000001110110010011000000110000034000001001010000001110001000101000003200020000010000010000000111010000330220101000110001100100110002002000000022200000220001001000000000000000000),
    (129, 0x111100330000000110002020200222210111100010101011110111100020202020033000203030032330100026621111001100000001100300000011003000000),
    (75, 0x110020010002020200320222210111100200020303002200001111110010011002001100200),
    (181, 0x10111120000302212002100100101100020200002003220100111100222211011011300003022000202000030022200110003022220001011110010111110000101111001100100110003002023000000300202300001100011),
    (50, 0x12100001110111022200011100012100012100000000000),
    (173, 0x10000600001000000000020000001000000000000200200200003000000000300200100000002000001002001000002000000002100001000020000100006000060000100006000010000000000100000010000000000),
    (64, 0x1001001000000200200130100000110010010010010010010000000000200000),
    (173, 0x10111011061011101011101011101101000011110101120302201110101130303306610113033061011202022202022202201000011101001000300300000300100300300000100000000100300300010000000000000),
    (64, 0x1101021111001202011203021203021013023023020000100000111100000200),
    (173, 0x10111011006010111010111010111011001000020001000101011202032001002010101130303300600601011303300601011202022202022202200100001000100001001000003000111011033030001110030000000),
    (64, 0x1101111110120211302113021101203203203000000200020001020200010000),
    (173, 0x1100600000001101000000011101000000000000000000010010102003000000111020300000020000002000101100110000000000010110066000000000001100600000001101000000011101000000000000000000),
    (64, 0x20000000100200000020000010000100002000020001000000010000000000)
  ],
  #[
    (241, 0x1111003300000600011000202020022220101001111000101010111101111110202002222000202020222101111003300020303003233010002662010100111103030032330000100040602000003000101010111000203030233000000311110011000020030000010001100300000011003000030000000),
    (280, 0x1101110002320020200021002200110002002233010011110001011110111011102403002222000230302221101111100023200020032220110002222201001111032020032220011010004222020200202000200010111000220202220002202110111000111004030020030010100011001100001000030023000100110010000101000001000100000101),
    (49, 0x12100113001110013100131000000000000000000000000),
    (185, 0x1010000000033000000003310010000201002002000001000020100200200000000202100101100000000022002002010000000000220020020100100110101000000000000000000000000000100310303000100003010030030000),
    (214, 0x110000000002200000000022100000000100030100300300000000001003103030000000033100000000111000000000000000033003030100000000000330030301001011010100000003000000030000010010001000100000000000000000000000000000000000000),
    (185, 0x1010000000033000000003310001101000020100200200000000000100002010020020000002021000220101100011000000002200200201000002020000000022002002010000020210011010100000000000000000000000000000),
    (214, 0x1010000000002200000000022100201003103030000001000301003003000000033031001010110010000000000330300301000100000000000033030030100010001001101010000000000000000000000000000000000000000000000000000000000000000000000000),
    (86, 0x0),
    (214, 0x100000110000000400330000010011100001000002200000200221000010100200020000000110000022002000000000200220020100000000001001100000200220002001000000101101001001010000203000030010000000100001000001010020300040000203000),
    (210, 0x10000110000000200220000010011100001000036000006006310000101002000200000011000033003000000030033003010000000000100110000030033000300100000010110100100101000020300002030010100010000101000010100000100300000006000),
    (140, 0x10000100302000010100100001001010000202001000010000000020000002001111001001000302000010100000000000020000001000110023000100020011001100010001),
    (214, 0x101000000110000011040000000033101300100010102000000220000022101100200020101000200201000000110200000022000200002020000100000110000022001000000202000000002200200101001000020002110010030100000000000000000000000000000),
    (210, 0x10100000011000011020000000022101200021000106000000360000631011000130001010002002010000001103000000330003000030300001010000110000330010001000030000000033003001010010001003001100100301000000000000000000000000000),
    (140, 0x1110302000110011000000111010100023001100000010000100001100300003010000100000004001000030000100010100001030000200000002001000010000300010),
    (140, 0x10030022001001111001001100200221110030032001001100000000300320000400100110020032000000002003200002000000203001010000000240000011000000000000),
    (214, 0x10000004220100000000000000001000001110000000000101000000000002220000011000200000000000000010101101001100000000002020200101000220000000000000101003000100000000000020002022000001001100002000100000000000000000000000),
    (210, 0x1000001110100000000000000001000036100000000001010000000000111000033000300000000000001010110100110000000000202020010100011000000000000010100300060000000000001000101100000300330000300010000000000000000000000000),
    (214, 0x1101012302031101001000422002030220011011101320100110011100110101110100110000220302202031101000022030022110132000033020010000430010100003000100000000000000000000002001001002000000000000100020000200001000000000000000),
    (210, 0x110101230202110100100111001010110011011101330103600663001101011101001100002203022020211010000220200110000220201101330000330300601010000300010000000000000000003001001003000000000000100030000300001000000000000000),
    (140, 0x11203020110202001010111010102301010020201111001001203020101010000032000000220000011011230000230010020000000000000000000000001111000022001001),
    (140, 0x10200302010010120002001010010102002021000100110003003020100101000000030030200000040200001001010300202000000030020200000010100011000020000200),
    (140, 0x11030202110000111101010123000011111103020201010100003200000000421123000023000300301001001000030400100000000101001030030010000101003000000001),
    (214, 0x1101013203021101001000040001011011101230100002011010111010000100002320202110100003202000010000111012300002303000020010100000000222001100110022001000200000000000002002202000110100002020200002020001000000000000000000),
    (210, 0x110101220302110100100020001011011101330100060110101110100001000022202021101000022020000100001110133000033030000600101000000011103300110011003000300000000000100110100033030000303030000303030001000000000000000000),
    (214, 0x1000220400000110102203001010000222003000001001100000110110030000111000001001000200022020000011000000110022000101010030001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (210, 0x100011100000110102203001010000111001000001006300001101100300003660000010010002000111000003300000110011000301010030001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (181, 0x10110000000300202222001011000040202200101111020002032001111110000000200302222030002032010001011000000020402201101011000223410010110100011111001000110011112003011020002234100100011),
    (75, 0x100003020202211111002111100002020303200200100200200222300011110001111000000),
    (129, 0x110000202020222211111111003311111100003020303233003300110060061010100111100011110002333000000000010101100000000203033000000000000),
    (50, 0x11111110022211110011121220),
    (75, 0x100020202003202222110020010111100020303002200200001111110010011002001100200),
    (129, 0x110002020200222210111100010101011111003300000001110111100020202020002030300323300330100026621111001100000001100300000011003000000)
  ],
  #[
    (181, 0x10110002020000300222010022220011110010111120000203211001200211011011000202000020032230000203201010100011110300022220010111110000101111001100100030020230011000000300202300001100011),
    (50, 0x1110222011100011200011100011200011200000000000),
    (86, 0x1111010200011201022100000000000221110200010100000000000330301010100010103000101030001),
    (172, 0x1101100110000000011013303001101000013013303300100000000004040033100000000001001000200000011010100000000002020022000201000000000000110111010011010000113300110000113300110000),
    (188, 0x101011110000110100100100100010100000303000000000000000110033003030331100001103003003003011000000001100000020020020021111000000101000003030000000000000001133000000001100002200001100000000),
    (86, 0x10110101011201010200012021000000000002201020211020100010000000000033030001000100011101),
    (172, 0x1110100111011111130111013303001101333030010000404000000003311013333001001000201001101000020200000000220002001101001100111101000000000000000000000000000000000000000000000000),
    (188, 0x11001010100001111100101000110011003300001010000030300000000044330030301000011133003030001100100001000010000100001100110001000100000300030040040000000000000100010000030003004004000000000000),
    (188, 0x1011111010010011010010011110101000203000000240000240011003302023311030030022030030022111100110100100110000420300300320040040100100110000420300300320040040000010100020300000024000024000000),
    (86, 0x2000003000000000000000010002000200000000000000000100000000000000010000000000000000000),
    (172, 0x20020020000030000000040000004000000000000000000002000000200000000000000000200000020000000000010010010002002002000200200200000000000002000000000002000000000000000),
    (130, 0x1110000111011110002322111000000011000200002200001100000002322000022101111000011102111000111111100011100043331110001110004333111000),
    (152, 0x11110000111000000111110006333311110000000000110003000033000011000000033333000036100000011111000011100000021111000111111111000000110033110000110033110000),
    (130, 0x111111111111110000110002000022000011000100020002111000232211100002232211132232200001111111111111110110000100000003000103000000),
    (152, 0x1111111111111100001100030000330000110001000011110006333311110000633333111133330000111111111111111011000000000000000000000001000000030000010030000000),
    (86, 0x200000100000300103030000000100100000202000002020000020000000000000000000000000000),
    (172, 0x1111111100000000011203300200200002000003033010113033303300004000400000300111011001001000020112033002002112033002002000000000000000011000000020200110011001100000000000000000),
    (188, 0x1010101110101010111010101010101010000203030000000200002100300020303031102030303310302030211110000010101000020303000000020000211330000100000000100000000002000020000110000220011000022000000),
    (188, 0x11010111010100011010100011010111003300010100020300000024000024330202110302000320302000320202110011000101000110000420303000320000000042010100011000042030300032000000004211001100200200200200),
    (188, 0x101011110010101111000000110010101000030302000000004410030000303023110030302331000000111111001010100003030200000000441133100100010100004030300000040000400000010100004030300000040000400000),
    (86, 0x2000003001030300000001000200020000000000000010000000000100000300000300000300000000000),
    (172, 0x1111111100113302001100330301101330333030000000040401111010011113302001111330200110000002000200100200200000000000200020010020020000000000000000020000000000200000200000000000),
    (86, 0x20000010030010303000001000000000000000000000000000000000000000000000000),
    (172, 0x2002002000002003000400000040000010303000003000000000000002002000000100200200000002002000000100200200000000000000000000000000000000000000000000000000000),
    (64, 0x1011111001002010003100000200000001001001000000020001000000000000),
    (173, 0x10010000000000000200000001111000060010002002001000000020030001000000030000000000000000000000030000000003000020010000010000000003000030001020100000002000020000002000000000000),
    (280, 0x1100001111001011110000202233111110110002020020030220010101100002033222002020432221011000020220000111100020200200002022222000101001000000010100101111003030222220000420200200001001010000302222003022001011000010111101100022030011010111000011102200011111000222204040002223301100000101),
    (241, 0x1100001010111100101011110000202020222211111111000006003311000020202222002020222211110000101011110000030000203032330000010000000000101011110030303233000040030000600000302030323300330011006006101000000300001010011110001111000203040002333000000),
    (49, 0x111000011211000022121000011),
    (64, 0x2001000000020010001000002002000200010000100000000000000000),
    (173, 0x10110000111000001101101011011010601011001000011100000300110001110000030033010030210000000100000200000000000000000000020000000000000000000000001000000200000000000000000000000),
    (64, 0x1000001001000200200130100010010010010000000000200000100100100100)
  ],
  #[
    (173, 0x10000000000200000010000000000100006000000200200200000000030000030200100000200000001002001000020000000002100001000020000100000000001000000100000000001000060000600001000060000),
    (64, 0x1111001101021202011013023023020000112030212030200000110000021100),
    (173, 0x10111010111010111011010000111101110110610101120302201110112020222020222022010000111101011303033066101130330601001000300000300300100000100300300000000100300010030000000000000),
    (64, 0x1111011011120211012032032030000002013021130210000201000102020000),
    (173, 0x10111010111010111011001000020001000101110110060101011202032001002010112020222020222022001000010001000101011303033006006010113033006001001000000011103011000111033030030000000),
    (64, 0x200100000002020001000000100010000000100000000000020000200),
    (173, 0x1101000000011101000000000000000000011006000000010010102000000111003020300002000000020000101100110000000000011010000000111010000000000000000000101100660000000000011006000000),
    (280, 0x1100020022330100111100010111101111101110002320020200021002200011102403002222000230302221101111100020032220002320110002222201001111032020032220011010004222020200010111002020002000220202220002202110111000111004030020030010100011001100001000030023000100110010000101000001000100000101),
    (241, 0x1100020202002222010100111100010101011110111111110033000006000110202002222000202020222101111000203030032330033010002662010100111103030032330000100040602000101010111000003000203030233000000311110011000020030000010001100300000011003000030000000),
    (49, 0x12100113001110000000000000000000000000013100131),
    (130, 0x11110200000031330100000000002300110023002300000001011300220000010101110011000002020213002200000402021300220000040202001111010000),
    (152, 0x111111110001000000331133330006000000000023001100230023000000020311330022002200000602021111001100110000020202113300220022113300220022001111111100010000),
    (130, 0x1000011100200000003000013300100000001300200000101000000000020010020020000001000000000000001000011100100000000000000000000000000000),
    (152, 0x10000000011100100030000000013300600013002002000006020000000000200100200200000020000000000000000002001002002100000000111001000000000000000000000000000000),
    (49, 0x100102002010010300203002030020000020020200200000),
    (280, 0x1000110000010010001000100020020001000100110000011000100011000100000100220004000021100010230002203000001100000100220002000020001011000000110000202200101100010003040000201010010001100000000000000000000000000000000000000000030030010000100000000000001000000400000001000000000000000000),
    (241, 0x1000110000011000001100010010001000100010010010001100010003600100000111000102300022030010000011100030330100011000301011000110001101010100100011000000000000000000000000000000000000000000030030010060060000000000001000000400000060000000000000000),
    (280, 0x10100010001000010100002002000010110002200001101100011100111110011010000022030001000100022001001100001100001000340022000340010011010101110010010004030002101001100010001100000422200000220000010001100000000020002010002220001000101000000010000022000022000001100000000100001100000000),
    (241, 0x10100010001110000100010000010100001001000010100010006310011111100022030001000111000001000000030000034000010100101110010100010100011000101000000000406000000000000000000000203030000002660000000000000010101000000000000000000000000000000000000),
    (49, 0x1201110000011210000022001100000000000000110000011)
  ]
]

private def witnessWord (i : Nat) : (Nat × Nat) :=
  getElem! (getElem! witnessWords (i / 32)) (i % 32)


private def checkWord (i : Nat) : Bool :=
  let (count, word) := witnessWord i
  C00F3Proof_FastSuffixColor.check (unpack (stateWord i)) count word

private theorem checked_word_color {i : Nat} {xs : Array Nat}
    (h : checkWord i = true) (hm : xs ∈ admissible (unpack (stateWord i))) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  C00F3Proof_FastSuffixColor.sound h hm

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

private def modeStateIndices : List Nat := List.range' 0 468

theorem checked_mode_color (hcheck : modeStateIndices.all checkWord = true) {i : Nat} {xs : Array Nat}
    (hi : i ∈ modeStateIndices)
    (hm : xs ∈ admissible (unpack (stateWord i))) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_word_color (List.all_eq_true.mp hcheck i hi) hm


private def modeGenerated : List State := f3Layouts.filterMap (mkState false)

private def searchPacked (word : Nat) : Nat → Nat → Nat
  | 0, base => base
  | n + 1, base =>
    let next := base + (1 <<< n)
    if next < 468 && (stateWord next) ≤ word then searchPacked word n next
    else searchPacked word n base

private def packedMatches (state : State) : Bool :=
  let needle := packState state
  let i := searchPacked needle 9 0
  (decide (i < 468) && (stateWord i) == needle) && decide (unpack needle = state)

private def modeSeeds : List SlotChoice := quadChoices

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
  ((modeRawAt seed).filterMap (mkState false)).all packedMatches

private def checkSeedWindow (start count : Nat) : Bool :=
  (List.range' start count).all fun i => seedHasTable (getElem! modeSeeds (i))

private theorem appendSeedWindows {start a b : Nat}
    (ha : checkSeedWindow start a = true) (hb : checkSeedWindow (start + a) b = true) :
    checkSeedWindow start (a + b) = true := by
  unfold checkSeedWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

private theorem modeSeeds_length : modeSeeds.length = 12 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_0_1 : checkSeedWindow 0 1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_1_1 : checkSeedWindow 1 1 = true := by
  decide +kernel

private theorem wordWindow_0_2 : checkSeedWindow 0 2 = true :=
  appendSeedWindows (start := 0) (a := 1) (b := 1) wordWindow_0_1 wordWindow_1_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_2_1 : checkSeedWindow 2 1 = true := by
  decide +kernel

private theorem wordWindow_0_3 : checkSeedWindow 0 3 = true :=
  appendSeedWindows (start := 0) (a := 2) (b := 1) wordWindow_0_2 wordWindow_2_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_3_1 : checkSeedWindow 3 1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_4_1 : checkSeedWindow 4 1 = true := by
  decide +kernel

private theorem wordWindow_3_2 : checkSeedWindow 3 2 = true :=
  appendSeedWindows (start := 3) (a := 1) (b := 1) wordWindow_3_1 wordWindow_4_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_5_1 : checkSeedWindow 5 1 = true := by
  decide +kernel

private theorem wordWindow_3_3 : checkSeedWindow 3 3 = true :=
  appendSeedWindows (start := 3) (a := 2) (b := 1) wordWindow_3_2 wordWindow_5_1

private theorem wordWindow_0_6 : checkSeedWindow 0 6 = true :=
  appendSeedWindows (start := 0) (a := 3) (b := 3) wordWindow_0_3 wordWindow_3_3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_6_1 : checkSeedWindow 6 1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_7_1 : checkSeedWindow 7 1 = true := by
  decide +kernel

private theorem wordWindow_6_2 : checkSeedWindow 6 2 = true :=
  appendSeedWindows (start := 6) (a := 1) (b := 1) wordWindow_6_1 wordWindow_7_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_8_1 : checkSeedWindow 8 1 = true := by
  decide +kernel

private theorem wordWindow_6_3 : checkSeedWindow 6 3 = true :=
  appendSeedWindows (start := 6) (a := 2) (b := 1) wordWindow_6_2 wordWindow_8_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_9_1 : checkSeedWindow 9 1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_10_1 : checkSeedWindow 10 1 = true := by
  decide +kernel

private theorem wordWindow_9_2 : checkSeedWindow 9 2 = true :=
  appendSeedWindows (start := 9) (a := 1) (b := 1) wordWindow_9_1 wordWindow_10_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_11_1 : checkSeedWindow 11 1 = true := by
  decide +kernel

private theorem wordWindow_9_3 : checkSeedWindow 9 3 = true :=
  appendSeedWindows (start := 9) (a := 2) (b := 1) wordWindow_9_2 wordWindow_11_1

private theorem wordWindow_6_6 : checkSeedWindow 6 6 = true :=
  appendSeedWindows (start := 6) (a := 3) (b := 3) wordWindow_6_3 wordWindow_9_3

private theorem wordWindow_0_12 : checkSeedWindow 0 12 = true :=
  appendSeedWindows (start := 0) (a := 6) (b := 6) wordWindow_0_6 wordWindow_6_6


private theorem mode_table_complete : modeGenerated.all packedMatches = true := by
  apply List.all_eq_true.mpr
  intro state hs
  obtain ⟨raw, hraw, hstate⟩ := List.mem_filterMap.mp hs
  change raw ∈ modeSeeds.flatMap modeRawAt at hraw
  obtain ⟨seed, hseed, hraw⟩ := List.mem_flatMap.mp hraw
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hseed
  have hiRange : i ∈ List.range' 0 12 := by
    apply List.mem_range'.mpr
    exact ⟨i, by simpa only [modeSeeds_length] using hi, by simp⟩
  have hc : checkSeedWindow 0 12 = true := wordWindow_0_12
  have h := List.all_eq_true.mp hc i hiRange
  change seedHasTable (getElem! modeSeeds (i)) = true at h
  rw [getElem!_pos modeSeeds i hi, he] at h
  exact List.all_eq_true.mp h state (List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩)

set_option maxRecDepth 8192 in
theorem normalized_mode_color (hcheck : checkWordWindow 0 468 = true) {raw : Raw} {state : State} {xs : Array Nat}
    (hraw : raw ∈ f3Layouts) (hstate : mkState false raw = some state)
    (hm : xs ∈ admissible state) : ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  have hs : state ∈ modeGenerated := List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩
  let i := searchPacked (packState state) 9 0
  have hi := List.all_eq_true.mp mode_table_complete state hs
  change ((decide (i < 468) && (stateWord i) == packState state) &&
    decide (unpack (packState state) = state)) = true at hi
  simp only [Bool.and_eq_true] at hi
  obtain ⟨⟨hie, hpack⟩, hr⟩ := hi
  have hiBound : i < 468 := of_decide_eq_true hie
  have hiMode : i ∈ modeStateIndices := List.mem_range'.mpr ⟨i, hiBound, by simp⟩
  have hpack : (stateWord i) = packState state := beq_iff_eq.mp hpack
  have hr : unpack (packState state) = state := of_decide_eq_true hr
  exact checked_mode_color hcheck hiMode (by simpa [hpack, hr] using hm)

end C00F3Proof_SharedF3
end


section
/- A checked bit-mask coloring gives a proper coloring of the original
blocks once their order and point labels have been specified. -/

open C00F3Proof_NormalizedCertificate Finset
open C00F3Proof_NormalizedCertificate (block fitPairs required block_disjoint_sound rawW012 mkState admissible linear_masks)
open private Circumstances Circumstances.M Circumstances.noSix from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00F3Proof_DecodeColor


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
end C00F3Proof_DecodeColor
end


section
/- Transport a checked W012 coloring through an explicit block list. -/

open Finset C00F3Proof_NormalizedCertificate C00F3Proof_DecodeColor
open C00F3Proof_NormalizedCertificate (block rawW012 mkState admissible)
open private Circumstances Circumstances.M from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00F3Proof_W012Assembly

private noncomputable def maskOf {A : Type} [DecidableEq A]
    (label : A ↪ Fin 12) (s : Finset A) : Nat :=
  (block (s.toList.map fun v => (label v).val)).vertices

end C00F3Proof_W012Assembly
end


section
/- The mask and coloring transport for every quad position in H4. -/

open Finset C00F3Proof_NormalizedCertificate C00F3Proof_MaskBridge C00F3Proof_DecodeColor
open C00F3Proof_NormalizedCertificate (block)
open C00F3Proof_NormalizedCertificate (triples quads xEdges mkState unionEdges admissible admissible_mem ordinaryAt eligible disjoint fitPairs required)
open C00F3Proof_W012Assembly (maskOf)
open private Circumstances Circumstances.M Circumstances.noSix from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00F3Proof_GeneralTransport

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

end C00F3Proof_GeneralTransport
end


section
/- Distinctness of the enumerated block order follows from distinct
blocks within each color and different colors between the groups. -/

namespace C00F3Proof_ListGrouping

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

end C00F3Proof_ListGrouping
end


section
/- Close the W012 quad case by assembling the original thirteen blocks
and applying the checked positive coloring certificate. -/

open Finset E19H4Absorb7Pd9
open C00F3Proof_NormalizedCertificate C00F3Proof_EncodedFamily C00F3Proof_MaskBridge C00F3Proof_W012Rows C00F3Proof_W012Extra
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.valid
  Circumstances.frame Circumstances.core oneQuadThirteen finalSubcases colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W O F i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (rootedW)
open C00F3Proof_NormalizedCertificate (block mkState unionEdges xEdges)
open C00F3Proof_W012Assembly (maskOf)

namespace C00F3Proof_W012Finish

private theorem nodup_append_colors {α β : Type} (color : α → β) {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ r, color a ≠ color b) : (l ++ r).Nodup :=
  List.nodup_append.mpr ⟨hl, hr, fun a ha b hb he => hd a ha b hb (congrArg color he)⟩

private def ordinaryList {D : Circumstances} {root : Fin 3} (R : C00F3Proof_W012Ordinary.Rows D root) :
    List ↑(Triples (Circumstances.M D)) := List.ofFn R.blockAt

private def suffixRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q)
    (R : C00F3Proof_W012Ordinary.Rows D K.root) (E : ExtraRow D K.free.points) :
    List ↑(Triples (Circumstances.M D)) := ordinaryList R ++ [E.T]

set_option maxHeartbeats 800000 in
private theorem large_distinct {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) (hQf : Circumstances.c D Q ∈ F D)
    (R : C00F3Proof_W012Ordinary.Rows D K.root) (E : ExtraRow D K.free.points) :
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
    exact C00F3Proof_W012Ordinary.colorAt_mem D K.root i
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
  have hon : (ordinaryList R).Nodup := List.nodup_ofFn_ofInjective (C00F3Proof_W012Ordinary.rows_injective R)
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

end C00F3Proof_W012Finish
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
open C00F3Proof_W012Finish (nodup_append_colors)

namespace C00F3Proof_GeneralDistinct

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
      C00F3Proof_ListGrouping.Separate c l r := fun x hx y hy => by rw [hl x hx, hr y hy]; exact hne
  have sepO {l : List ↑(Triples (Circumstances.M D))} {cl : I}
      (hl : ∀ x ∈ l, c x = cl) (hne : ∀ y ∈ O D, cl ≠ y) :
      C00F3Proof_ListGrouping.Separate c l o := fun x hx y hy => by rw [hl x hx]; exact hne _ (ho y hy)
  have hPairwise : [a, b, d, [Tx, E], o].Pairwise (C00F3Proof_ListGrouping.Separate c) := by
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
    C00F3Proof_ListGrouping.ordered_rows_nodup c a b d o Tx E hPairwise hInd

end C00F3Proof_GeneralDistinct
end


section
/- Apply the F3-quad certificate to the original thirteen-block family. -/

open Finset E19H4Absorb7Pd9
open C00F3Proof_EncodedFamily C00F3Proof_NormalizedCertificate C00F3Proof_W012Extra C00F3Proof_F3Rows
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.labels
  Circumstances.valid oneQuadThirteen finalSubcases colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private F W W34 O i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
open C00F3Proof_NormalizeGeometry (outerW outerW_mem rootedW pairsInColor)
open C00F3Proof_W012Labels (rootedOuter)
open C00F3Proof_W34Geometry (W_separated_from_W34)
open C00F3Proof_NormalizedCertificate (block mkState unionEdges xEdges)
open C00F3Proof_W012Assembly (maskOf)
open C00F3Proof_W012Finish (linear_original_order nodup_append_colors)

open C00F3Proof_SharedF3 (checkWordWindow)

namespace C00F3Proof_F3Finish

private theorem opt_assigned (D : Circumstances) {root : Fin 3} {f : I}
    (C : C00F3Proof_OrdinarySlotRows.Slots D root f) (p : C00F3Proof_LabelParts.Parts V)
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
  let ju := optionalPair p K.free.secondSlots.pair
  let w := p.W (Fin.castAdd 2 K.crossIndex)
  let ea : B := {w, p.W K.outerIndex}
  let eb : B := (W D).erase w
  let ja := ju.map (fun e => (e, K.j))
  let L := ja ++ [(ea, c), (eb, c)]
  have hA (e) (he : e ∈ L) : e ∈ Circumstances.A D := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      exact opt_assigned D K.free.secondSlots p K.free.points_W v hv
    · have he' : e ∈ pairsInColor D c := by
        rw [K.pair_shapes]
        change e ∈ ({(ea, c), (eb, c)} : Finset (B × I))
        simpa using he
      exact (mem_filter.mp he').1
  have hopt (j : C00F3Proof_OutsideRaw.PairChoice) :
      ((optionalPair p j).map fun e => (e, K.j)).Nodup := by
    rcases j with _ | ⟨u, v⟩ <;> simp [optionalPair]
  have hjn : ja.Nodup := hopt K.free.secondSlots.pair
  have h34 : p.W K.outerIndex ∈ W34 D := by
    rcases K.outer_ok with he | he
    · rw [he, K.free.points_W]
      change rootedW D K.root (Fin.natAdd 3 (0 : Fin 2)) ∈ _
      rw [rootedOuter]
      exact outerW_mem D 0
    · rw [he, K.free.points_W]
      change rootedW D K.root (Fin.natAdd 3 (1 : Fin 2)) ∈ _
      rw [rootedOuter]
      exact outerW_mem D 1
  have heDiff : ea ≠ eb := by
    intro he
    have hIn : p.W K.outerIndex ∈ ea := by simp [ea]
    rw [he] at hIn
    exact disjoint_left.mp (W_separated_from_W34 D) (mem_erase.mp hIn).2 h34
  have hEnds : ([(ea, c), (eb, c)] : List (B × I)).Nodup := by simp [heDiff]
  have hN : L.Nodup := nodup_append_colors Prod.snd hjn hEnds (by
    intro u hu v hv
    have hvC : v.2 = c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    rw [hvC]
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
    exact K.j_ne_f)
  have hMap : L.map Prod.fst = freePairs K := by
    simp [L, ja, freePairs, ju, List.map_map, Function.comp_def, p, w, ea, eb]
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
theorem no_f3_quad (hcheck : checkWordWindow 0 468 = true) (D : Circumstances) (hc : colorSize D = 2) (h : finalSubcases D)
    (hcounts : oneQuadThirteen D) (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q ∈ F D) (hQ3 : csz (Circumstances.c D) (Circumstances.c D Q) = 3) :
    False := by
  obtain ⟨K⟩ := C00F3Proof_F3Quad.extract D hc h hcounts Q hq hQf hQ3
  let P := K.free.points
  let R := K.ordinary
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  obtain ⟨E⟩ := extra_encoding D hc h K.root P K.free.points_W K.free.points_x
  let S := List.ofFn R.blockAt ++ [E.T]
  let actual := fixedRows K ++ S
  have hN : actual.Nodup := by
    simpa [actual, S, fixedRows, firstRows, secondRows, Tx, List.append_assoc] using
      C00F3Proof_GeneralDistinct.ordered_rows_distinct D (Circumstances.c D Q) K.j K.f
      hQf K.j_free K.f_free K.quad_ne_j K.quad_ne_f K.j_ne_f
      (fun i => (K.free.matchings.first i).1) (fun i => (K.free.matchings.second i).1) R.blockAt
      (fun _ _ he => K.free.matchings.first.injective (Subtype.ext he))
      (fun _ _ he => K.free.matchings.second.injective (Subtype.ext he))
      (C00F3Proof_W012Ordinary.rows_injective R)
      (fun i => (mem_filter.mp (K.free.matchings.first i).2).2)
      (fun i => (mem_filter.mp (K.free.matchings.second i).2).2)
      (fun i => (R.colors i).symm ▸ C00F3Proof_W012Ordinary.colorAt_mem D K.root i)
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
  have hlin := C00F3Proof_F3FixedEdges.add_x_edges (raw K) (raw_mem K) suf hbound hlNum'
  obtain ⟨state, hstate, hAdm⟩ := C00F3Proof_MaskBridge.admissible_w012_of_linear (raw K) a b c d
    (triple_of_encoding (henc 0) (R.size 0) (hbnd 0))
    (triple_of_encoding (henc 1) (R.size 1) (hbnd 1))
    (triple_of_encoding (henc 2) (R.size 2) (hbnd 2))
    (triple_of_encoding hed E.size E.below)
    (havoid 0) (havoid 1) (havoid 2) E.avoidsThree E.avoidsFour
    E.present E.absent E.hasPresent E.lacksAbsent hlin
  let encoded := ((((state.fixed.push (block a).vertices).push (block b).vertices).push
    (block c).vertices).push (block d).vertices)
  have hstateFixed : state.fixed = ((raw K).1.map block |>.map Block.vertices).toArray := by
    change (unionEdges ((raw K).1.map block ++ ((raw K).2 ++ xEdges).map block)).map
      (fun f => ⟨((raw K).1.map block |>.map Block.vertices).toArray, f, false⟩) =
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
  exact C00F3Proof_GeneralTransport.contradiction_of_colored_list D hcounts.2 (label P)
    actual hlen hN encoded hfit (C00F3Proof_SharedF3.normalized_mode_color hcheck (raw_mem K) hstate hAdm)

end C00F3Proof_F3Finish
end

section
open C00F3Proof_SharedF3 (checkWordWindow appendWindows)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_0_4 : checkWordWindow 0 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_4_4 : checkWordWindow 4 4 = true := by
  decide +kernel

private theorem wordWindow_0_8 : checkWordWindow 0 8 = true :=
  appendWindows (start := 0) (a := 4) (b := 4) wordWindow_0_4 wordWindow_4_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_8_4 : checkWordWindow 8 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_12_4 : checkWordWindow 12 4 = true := by
  decide +kernel

private theorem wordWindow_8_8 : checkWordWindow 8 8 = true :=
  appendWindows (start := 8) (a := 4) (b := 4) wordWindow_8_4 wordWindow_12_4

private theorem wordWindow_0_16 : checkWordWindow 0 16 = true :=
  appendWindows (start := 0) (a := 8) (b := 8) wordWindow_0_8 wordWindow_8_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_16_4 : checkWordWindow 16 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_20_4 : checkWordWindow 20 4 = true := by
  decide +kernel

private theorem wordWindow_16_8 : checkWordWindow 16 8 = true :=
  appendWindows (start := 16) (a := 4) (b := 4) wordWindow_16_4 wordWindow_20_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_24_4 : checkWordWindow 24 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_28_4 : checkWordWindow 28 4 = true := by
  decide +kernel

private theorem wordWindow_24_8 : checkWordWindow 24 8 = true :=
  appendWindows (start := 24) (a := 4) (b := 4) wordWindow_24_4 wordWindow_28_4

private theorem wordWindow_16_16 : checkWordWindow 16 16 = true :=
  appendWindows (start := 16) (a := 8) (b := 8) wordWindow_16_8 wordWindow_24_8

private theorem wordWindow_0_32 : checkWordWindow 0 32 = true :=
  appendWindows (start := 0) (a := 16) (b := 16) wordWindow_0_16 wordWindow_16_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_32_4 : checkWordWindow 32 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_36_4 : checkWordWindow 36 4 = true := by
  decide +kernel

private theorem wordWindow_32_8 : checkWordWindow 32 8 = true :=
  appendWindows (start := 32) (a := 4) (b := 4) wordWindow_32_4 wordWindow_36_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_40_4 : checkWordWindow 40 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_44_4 : checkWordWindow 44 4 = true := by
  decide +kernel

private theorem wordWindow_40_8 : checkWordWindow 40 8 = true :=
  appendWindows (start := 40) (a := 4) (b := 4) wordWindow_40_4 wordWindow_44_4

private theorem wordWindow_32_16 : checkWordWindow 32 16 = true :=
  appendWindows (start := 32) (a := 8) (b := 8) wordWindow_32_8 wordWindow_40_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_48_4 : checkWordWindow 48 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_52_4 : checkWordWindow 52 4 = true := by
  decide +kernel

private theorem wordWindow_48_8 : checkWordWindow 48 8 = true :=
  appendWindows (start := 48) (a := 4) (b := 4) wordWindow_48_4 wordWindow_52_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_56_4 : checkWordWindow 56 4 = true := by
  decide +kernel

private theorem wordWindow_48_12 : checkWordWindow 48 12 = true :=
  appendWindows (start := 48) (a := 8) (b := 4) wordWindow_48_8 wordWindow_56_4

private theorem wordWindow_32_28 : checkWordWindow 32 28 = true :=
  appendWindows (start := 32) (a := 16) (b := 12) wordWindow_32_16 wordWindow_48_12

private theorem wordWindow_0_60 : checkWordWindow 0 60 = true :=
  appendWindows (start := 0) (a := 32) (b := 28) wordWindow_0_32 wordWindow_32_28

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_60_4 : checkWordWindow 60 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_64_4 : checkWordWindow 64 4 = true := by
  decide +kernel

private theorem wordWindow_60_8 : checkWordWindow 60 8 = true :=
  appendWindows (start := 60) (a := 4) (b := 4) wordWindow_60_4 wordWindow_64_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_68_4 : checkWordWindow 68 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_72_4 : checkWordWindow 72 4 = true := by
  decide +kernel

private theorem wordWindow_68_8 : checkWordWindow 68 8 = true :=
  appendWindows (start := 68) (a := 4) (b := 4) wordWindow_68_4 wordWindow_72_4

private theorem wordWindow_60_16 : checkWordWindow 60 16 = true :=
  appendWindows (start := 60) (a := 8) (b := 8) wordWindow_60_8 wordWindow_68_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_76_4 : checkWordWindow 76 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_80_4 : checkWordWindow 80 4 = true := by
  decide +kernel

private theorem wordWindow_76_8 : checkWordWindow 76 8 = true :=
  appendWindows (start := 76) (a := 4) (b := 4) wordWindow_76_4 wordWindow_80_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_84_4 : checkWordWindow 84 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_88_4 : checkWordWindow 88 4 = true := by
  decide +kernel

private theorem wordWindow_84_8 : checkWordWindow 84 8 = true :=
  appendWindows (start := 84) (a := 4) (b := 4) wordWindow_84_4 wordWindow_88_4

private theorem wordWindow_76_16 : checkWordWindow 76 16 = true :=
  appendWindows (start := 76) (a := 8) (b := 8) wordWindow_76_8 wordWindow_84_8

private theorem wordWindow_60_32 : checkWordWindow 60 32 = true :=
  appendWindows (start := 60) (a := 16) (b := 16) wordWindow_60_16 wordWindow_76_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_92_4 : checkWordWindow 92 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_96_4 : checkWordWindow 96 4 = true := by
  decide +kernel

private theorem wordWindow_92_8 : checkWordWindow 92 8 = true :=
  appendWindows (start := 92) (a := 4) (b := 4) wordWindow_92_4 wordWindow_96_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_100_4 : checkWordWindow 100 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_104_4 : checkWordWindow 104 4 = true := by
  decide +kernel

private theorem wordWindow_100_8 : checkWordWindow 100 8 = true :=
  appendWindows (start := 100) (a := 4) (b := 4) wordWindow_100_4 wordWindow_104_4

private theorem wordWindow_92_16 : checkWordWindow 92 16 = true :=
  appendWindows (start := 92) (a := 8) (b := 8) wordWindow_92_8 wordWindow_100_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_108_4 : checkWordWindow 108 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_112_4 : checkWordWindow 112 4 = true := by
  decide +kernel

private theorem wordWindow_108_8 : checkWordWindow 108 8 = true :=
  appendWindows (start := 108) (a := 4) (b := 4) wordWindow_108_4 wordWindow_112_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_116_4 : checkWordWindow 116 4 = true := by
  decide +kernel

private theorem wordWindow_108_12 : checkWordWindow 108 12 = true :=
  appendWindows (start := 108) (a := 8) (b := 4) wordWindow_108_8 wordWindow_116_4

private theorem wordWindow_92_28 : checkWordWindow 92 28 = true :=
  appendWindows (start := 92) (a := 16) (b := 12) wordWindow_92_16 wordWindow_108_12

private theorem wordWindow_60_60 : checkWordWindow 60 60 = true :=
  appendWindows (start := 60) (a := 32) (b := 28) wordWindow_60_32 wordWindow_92_28

private theorem wordWindow_0_120 : checkWordWindow 0 120 = true :=
  appendWindows (start := 0) (a := 60) (b := 60) wordWindow_0_60 wordWindow_60_60

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_120_4 : checkWordWindow 120 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_124_4 : checkWordWindow 124 4 = true := by
  decide +kernel

private theorem wordWindow_120_8 : checkWordWindow 120 8 = true :=
  appendWindows (start := 120) (a := 4) (b := 4) wordWindow_120_4 wordWindow_124_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_128_4 : checkWordWindow 128 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_132_4 : checkWordWindow 132 4 = true := by
  decide +kernel

private theorem wordWindow_128_8 : checkWordWindow 128 8 = true :=
  appendWindows (start := 128) (a := 4) (b := 4) wordWindow_128_4 wordWindow_132_4

private theorem wordWindow_120_16 : checkWordWindow 120 16 = true :=
  appendWindows (start := 120) (a := 8) (b := 8) wordWindow_120_8 wordWindow_128_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_136_4 : checkWordWindow 136 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_140_4 : checkWordWindow 140 4 = true := by
  decide +kernel

private theorem wordWindow_136_8 : checkWordWindow 136 8 = true :=
  appendWindows (start := 136) (a := 4) (b := 4) wordWindow_136_4 wordWindow_140_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_144_4 : checkWordWindow 144 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_148_4 : checkWordWindow 148 4 = true := by
  decide +kernel

private theorem wordWindow_144_8 : checkWordWindow 144 8 = true :=
  appendWindows (start := 144) (a := 4) (b := 4) wordWindow_144_4 wordWindow_148_4

private theorem wordWindow_136_16 : checkWordWindow 136 16 = true :=
  appendWindows (start := 136) (a := 8) (b := 8) wordWindow_136_8 wordWindow_144_8

private theorem wordWindow_120_32 : checkWordWindow 120 32 = true :=
  appendWindows (start := 120) (a := 16) (b := 16) wordWindow_120_16 wordWindow_136_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_152_4 : checkWordWindow 152 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_156_4 : checkWordWindow 156 4 = true := by
  decide +kernel

private theorem wordWindow_152_8 : checkWordWindow 152 8 = true :=
  appendWindows (start := 152) (a := 4) (b := 4) wordWindow_152_4 wordWindow_156_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_160_4 : checkWordWindow 160 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_164_4 : checkWordWindow 164 4 = true := by
  decide +kernel

private theorem wordWindow_160_8 : checkWordWindow 160 8 = true :=
  appendWindows (start := 160) (a := 4) (b := 4) wordWindow_160_4 wordWindow_164_4

private theorem wordWindow_152_16 : checkWordWindow 152 16 = true :=
  appendWindows (start := 152) (a := 8) (b := 8) wordWindow_152_8 wordWindow_160_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_168_4 : checkWordWindow 168 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_172_4 : checkWordWindow 172 4 = true := by
  decide +kernel

private theorem wordWindow_168_8 : checkWordWindow 168 8 = true :=
  appendWindows (start := 168) (a := 4) (b := 4) wordWindow_168_4 wordWindow_172_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_176_4 : checkWordWindow 176 4 = true := by
  decide +kernel

private theorem wordWindow_168_12 : checkWordWindow 168 12 = true :=
  appendWindows (start := 168) (a := 8) (b := 4) wordWindow_168_8 wordWindow_176_4

private theorem wordWindow_152_28 : checkWordWindow 152 28 = true :=
  appendWindows (start := 152) (a := 16) (b := 12) wordWindow_152_16 wordWindow_168_12

private theorem wordWindow_120_60 : checkWordWindow 120 60 = true :=
  appendWindows (start := 120) (a := 32) (b := 28) wordWindow_120_32 wordWindow_152_28

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_180_4 : checkWordWindow 180 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_184_4 : checkWordWindow 184 4 = true := by
  decide +kernel

private theorem wordWindow_180_8 : checkWordWindow 180 8 = true :=
  appendWindows (start := 180) (a := 4) (b := 4) wordWindow_180_4 wordWindow_184_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_188_4 : checkWordWindow 188 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_192_4 : checkWordWindow 192 4 = true := by
  decide +kernel

private theorem wordWindow_188_8 : checkWordWindow 188 8 = true :=
  appendWindows (start := 188) (a := 4) (b := 4) wordWindow_188_4 wordWindow_192_4

private theorem wordWindow_180_16 : checkWordWindow 180 16 = true :=
  appendWindows (start := 180) (a := 8) (b := 8) wordWindow_180_8 wordWindow_188_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_196_4 : checkWordWindow 196 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_200_4 : checkWordWindow 200 4 = true := by
  decide +kernel

private theorem wordWindow_196_8 : checkWordWindow 196 8 = true :=
  appendWindows (start := 196) (a := 4) (b := 4) wordWindow_196_4 wordWindow_200_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_204_4 : checkWordWindow 204 4 = true := by
  decide +kernel

private theorem wordWindow_196_12 : checkWordWindow 196 12 = true :=
  appendWindows (start := 196) (a := 8) (b := 4) wordWindow_196_8 wordWindow_204_4

private theorem wordWindow_180_28 : checkWordWindow 180 28 = true :=
  appendWindows (start := 180) (a := 16) (b := 12) wordWindow_180_16 wordWindow_196_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_208_4 : checkWordWindow 208 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_212_4 : checkWordWindow 212 4 = true := by
  decide +kernel

private theorem wordWindow_208_8 : checkWordWindow 208 8 = true :=
  appendWindows (start := 208) (a := 4) (b := 4) wordWindow_208_4 wordWindow_212_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_216_4 : checkWordWindow 216 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_220_4 : checkWordWindow 220 4 = true := by
  decide +kernel

private theorem wordWindow_216_8 : checkWordWindow 216 8 = true :=
  appendWindows (start := 216) (a := 4) (b := 4) wordWindow_216_4 wordWindow_220_4

private theorem wordWindow_208_16 : checkWordWindow 208 16 = true :=
  appendWindows (start := 208) (a := 8) (b := 8) wordWindow_208_8 wordWindow_216_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_224_4 : checkWordWindow 224 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_228_4 : checkWordWindow 228 4 = true := by
  decide +kernel

private theorem wordWindow_224_8 : checkWordWindow 224 8 = true :=
  appendWindows (start := 224) (a := 4) (b := 4) wordWindow_224_4 wordWindow_228_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_232_4 : checkWordWindow 232 4 = true := by
  decide +kernel

private theorem wordWindow_224_12 : checkWordWindow 224 12 = true :=
  appendWindows (start := 224) (a := 8) (b := 4) wordWindow_224_8 wordWindow_232_4

private theorem wordWindow_208_28 : checkWordWindow 208 28 = true :=
  appendWindows (start := 208) (a := 16) (b := 12) wordWindow_208_16 wordWindow_224_12

private theorem wordWindow_180_56 : checkWordWindow 180 56 = true :=
  appendWindows (start := 180) (a := 28) (b := 28) wordWindow_180_28 wordWindow_208_28

private theorem wordWindow_120_116 : checkWordWindow 120 116 = true :=
  appendWindows (start := 120) (a := 60) (b := 56) wordWindow_120_60 wordWindow_180_56

private theorem wordWindow_0_236 : checkWordWindow 0 236 = true :=
  appendWindows (start := 0) (a := 120) (b := 116) wordWindow_0_120 wordWindow_120_116

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_236_4 : checkWordWindow 236 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_240_4 : checkWordWindow 240 4 = true := by
  decide +kernel

private theorem wordWindow_236_8 : checkWordWindow 236 8 = true :=
  appendWindows (start := 236) (a := 4) (b := 4) wordWindow_236_4 wordWindow_240_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_244_4 : checkWordWindow 244 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_248_4 : checkWordWindow 248 4 = true := by
  decide +kernel

private theorem wordWindow_244_8 : checkWordWindow 244 8 = true :=
  appendWindows (start := 244) (a := 4) (b := 4) wordWindow_244_4 wordWindow_248_4

private theorem wordWindow_236_16 : checkWordWindow 236 16 = true :=
  appendWindows (start := 236) (a := 8) (b := 8) wordWindow_236_8 wordWindow_244_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_252_4 : checkWordWindow 252 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_256_4 : checkWordWindow 256 4 = true := by
  decide +kernel

private theorem wordWindow_252_8 : checkWordWindow 252 8 = true :=
  appendWindows (start := 252) (a := 4) (b := 4) wordWindow_252_4 wordWindow_256_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_260_4 : checkWordWindow 260 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_264_4 : checkWordWindow 264 4 = true := by
  decide +kernel

private theorem wordWindow_260_8 : checkWordWindow 260 8 = true :=
  appendWindows (start := 260) (a := 4) (b := 4) wordWindow_260_4 wordWindow_264_4

private theorem wordWindow_252_16 : checkWordWindow 252 16 = true :=
  appendWindows (start := 252) (a := 8) (b := 8) wordWindow_252_8 wordWindow_260_8

private theorem wordWindow_236_32 : checkWordWindow 236 32 = true :=
  appendWindows (start := 236) (a := 16) (b := 16) wordWindow_236_16 wordWindow_252_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_268_4 : checkWordWindow 268 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_272_4 : checkWordWindow 272 4 = true := by
  decide +kernel

private theorem wordWindow_268_8 : checkWordWindow 268 8 = true :=
  appendWindows (start := 268) (a := 4) (b := 4) wordWindow_268_4 wordWindow_272_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_276_4 : checkWordWindow 276 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_280_4 : checkWordWindow 280 4 = true := by
  decide +kernel

private theorem wordWindow_276_8 : checkWordWindow 276 8 = true :=
  appendWindows (start := 276) (a := 4) (b := 4) wordWindow_276_4 wordWindow_280_4

private theorem wordWindow_268_16 : checkWordWindow 268 16 = true :=
  appendWindows (start := 268) (a := 8) (b := 8) wordWindow_268_8 wordWindow_276_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_284_4 : checkWordWindow 284 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_288_4 : checkWordWindow 288 4 = true := by
  decide +kernel

private theorem wordWindow_284_8 : checkWordWindow 284 8 = true :=
  appendWindows (start := 284) (a := 4) (b := 4) wordWindow_284_4 wordWindow_288_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_292_4 : checkWordWindow 292 4 = true := by
  decide +kernel

private theorem wordWindow_284_12 : checkWordWindow 284 12 = true :=
  appendWindows (start := 284) (a := 8) (b := 4) wordWindow_284_8 wordWindow_292_4

private theorem wordWindow_268_28 : checkWordWindow 268 28 = true :=
  appendWindows (start := 268) (a := 16) (b := 12) wordWindow_268_16 wordWindow_284_12

private theorem wordWindow_236_60 : checkWordWindow 236 60 = true :=
  appendWindows (start := 236) (a := 32) (b := 28) wordWindow_236_32 wordWindow_268_28

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_296_4 : checkWordWindow 296 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_300_4 : checkWordWindow 300 4 = true := by
  decide +kernel

private theorem wordWindow_296_8 : checkWordWindow 296 8 = true :=
  appendWindows (start := 296) (a := 4) (b := 4) wordWindow_296_4 wordWindow_300_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_304_4 : checkWordWindow 304 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_308_4 : checkWordWindow 308 4 = true := by
  decide +kernel

private theorem wordWindow_304_8 : checkWordWindow 304 8 = true :=
  appendWindows (start := 304) (a := 4) (b := 4) wordWindow_304_4 wordWindow_308_4

private theorem wordWindow_296_16 : checkWordWindow 296 16 = true :=
  appendWindows (start := 296) (a := 8) (b := 8) wordWindow_296_8 wordWindow_304_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_312_4 : checkWordWindow 312 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_316_4 : checkWordWindow 316 4 = true := by
  decide +kernel

private theorem wordWindow_312_8 : checkWordWindow 312 8 = true :=
  appendWindows (start := 312) (a := 4) (b := 4) wordWindow_312_4 wordWindow_316_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_320_4 : checkWordWindow 320 4 = true := by
  decide +kernel

private theorem wordWindow_312_12 : checkWordWindow 312 12 = true :=
  appendWindows (start := 312) (a := 8) (b := 4) wordWindow_312_8 wordWindow_320_4

private theorem wordWindow_296_28 : checkWordWindow 296 28 = true :=
  appendWindows (start := 296) (a := 16) (b := 12) wordWindow_296_16 wordWindow_312_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_324_4 : checkWordWindow 324 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_328_4 : checkWordWindow 328 4 = true := by
  decide +kernel

private theorem wordWindow_324_8 : checkWordWindow 324 8 = true :=
  appendWindows (start := 324) (a := 4) (b := 4) wordWindow_324_4 wordWindow_328_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_332_4 : checkWordWindow 332 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_336_4 : checkWordWindow 336 4 = true := by
  decide +kernel

private theorem wordWindow_332_8 : checkWordWindow 332 8 = true :=
  appendWindows (start := 332) (a := 4) (b := 4) wordWindow_332_4 wordWindow_336_4

private theorem wordWindow_324_16 : checkWordWindow 324 16 = true :=
  appendWindows (start := 324) (a := 8) (b := 8) wordWindow_324_8 wordWindow_332_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_340_4 : checkWordWindow 340 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_344_4 : checkWordWindow 344 4 = true := by
  decide +kernel

private theorem wordWindow_340_8 : checkWordWindow 340 8 = true :=
  appendWindows (start := 340) (a := 4) (b := 4) wordWindow_340_4 wordWindow_344_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_348_4 : checkWordWindow 348 4 = true := by
  decide +kernel

private theorem wordWindow_340_12 : checkWordWindow 340 12 = true :=
  appendWindows (start := 340) (a := 8) (b := 4) wordWindow_340_8 wordWindow_348_4

private theorem wordWindow_324_28 : checkWordWindow 324 28 = true :=
  appendWindows (start := 324) (a := 16) (b := 12) wordWindow_324_16 wordWindow_340_12

private theorem wordWindow_296_56 : checkWordWindow 296 56 = true :=
  appendWindows (start := 296) (a := 28) (b := 28) wordWindow_296_28 wordWindow_324_28

private theorem wordWindow_236_116 : checkWordWindow 236 116 = true :=
  appendWindows (start := 236) (a := 60) (b := 56) wordWindow_236_60 wordWindow_296_56

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_352_4 : checkWordWindow 352 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_356_4 : checkWordWindow 356 4 = true := by
  decide +kernel

private theorem wordWindow_352_8 : checkWordWindow 352 8 = true :=
  appendWindows (start := 352) (a := 4) (b := 4) wordWindow_352_4 wordWindow_356_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_360_4 : checkWordWindow 360 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_364_4 : checkWordWindow 364 4 = true := by
  decide +kernel

private theorem wordWindow_360_8 : checkWordWindow 360 8 = true :=
  appendWindows (start := 360) (a := 4) (b := 4) wordWindow_360_4 wordWindow_364_4

private theorem wordWindow_352_16 : checkWordWindow 352 16 = true :=
  appendWindows (start := 352) (a := 8) (b := 8) wordWindow_352_8 wordWindow_360_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_368_4 : checkWordWindow 368 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_372_4 : checkWordWindow 372 4 = true := by
  decide +kernel

private theorem wordWindow_368_8 : checkWordWindow 368 8 = true :=
  appendWindows (start := 368) (a := 4) (b := 4) wordWindow_368_4 wordWindow_372_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_376_4 : checkWordWindow 376 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_380_4 : checkWordWindow 380 4 = true := by
  decide +kernel

private theorem wordWindow_376_8 : checkWordWindow 376 8 = true :=
  appendWindows (start := 376) (a := 4) (b := 4) wordWindow_376_4 wordWindow_380_4

private theorem wordWindow_368_16 : checkWordWindow 368 16 = true :=
  appendWindows (start := 368) (a := 8) (b := 8) wordWindow_368_8 wordWindow_376_8

private theorem wordWindow_352_32 : checkWordWindow 352 32 = true :=
  appendWindows (start := 352) (a := 16) (b := 16) wordWindow_352_16 wordWindow_368_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_384_4 : checkWordWindow 384 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_388_4 : checkWordWindow 388 4 = true := by
  decide +kernel

private theorem wordWindow_384_8 : checkWordWindow 384 8 = true :=
  appendWindows (start := 384) (a := 4) (b := 4) wordWindow_384_4 wordWindow_388_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_392_4 : checkWordWindow 392 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_396_4 : checkWordWindow 396 4 = true := by
  decide +kernel

private theorem wordWindow_392_8 : checkWordWindow 392 8 = true :=
  appendWindows (start := 392) (a := 4) (b := 4) wordWindow_392_4 wordWindow_396_4

private theorem wordWindow_384_16 : checkWordWindow 384 16 = true :=
  appendWindows (start := 384) (a := 8) (b := 8) wordWindow_384_8 wordWindow_392_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_400_4 : checkWordWindow 400 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_404_4 : checkWordWindow 404 4 = true := by
  decide +kernel

private theorem wordWindow_400_8 : checkWordWindow 400 8 = true :=
  appendWindows (start := 400) (a := 4) (b := 4) wordWindow_400_4 wordWindow_404_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_408_4 : checkWordWindow 408 4 = true := by
  decide +kernel

private theorem wordWindow_400_12 : checkWordWindow 400 12 = true :=
  appendWindows (start := 400) (a := 8) (b := 4) wordWindow_400_8 wordWindow_408_4

private theorem wordWindow_384_28 : checkWordWindow 384 28 = true :=
  appendWindows (start := 384) (a := 16) (b := 12) wordWindow_384_16 wordWindow_400_12

private theorem wordWindow_352_60 : checkWordWindow 352 60 = true :=
  appendWindows (start := 352) (a := 32) (b := 28) wordWindow_352_32 wordWindow_384_28

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_412_4 : checkWordWindow 412 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_416_4 : checkWordWindow 416 4 = true := by
  decide +kernel

private theorem wordWindow_412_8 : checkWordWindow 412 8 = true :=
  appendWindows (start := 412) (a := 4) (b := 4) wordWindow_412_4 wordWindow_416_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_420_4 : checkWordWindow 420 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_424_4 : checkWordWindow 424 4 = true := by
  decide +kernel

private theorem wordWindow_420_8 : checkWordWindow 420 8 = true :=
  appendWindows (start := 420) (a := 4) (b := 4) wordWindow_420_4 wordWindow_424_4

private theorem wordWindow_412_16 : checkWordWindow 412 16 = true :=
  appendWindows (start := 412) (a := 8) (b := 8) wordWindow_412_8 wordWindow_420_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_428_4 : checkWordWindow 428 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_432_4 : checkWordWindow 432 4 = true := by
  decide +kernel

private theorem wordWindow_428_8 : checkWordWindow 428 8 = true :=
  appendWindows (start := 428) (a := 4) (b := 4) wordWindow_428_4 wordWindow_432_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_436_4 : checkWordWindow 436 4 = true := by
  decide +kernel

private theorem wordWindow_428_12 : checkWordWindow 428 12 = true :=
  appendWindows (start := 428) (a := 8) (b := 4) wordWindow_428_8 wordWindow_436_4

private theorem wordWindow_412_28 : checkWordWindow 412 28 = true :=
  appendWindows (start := 412) (a := 16) (b := 12) wordWindow_412_16 wordWindow_428_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_440_4 : checkWordWindow 440 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_444_4 : checkWordWindow 444 4 = true := by
  decide +kernel

private theorem wordWindow_440_8 : checkWordWindow 440 8 = true :=
  appendWindows (start := 440) (a := 4) (b := 4) wordWindow_440_4 wordWindow_444_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_448_4 : checkWordWindow 448 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_452_4 : checkWordWindow 452 4 = true := by
  decide +kernel

private theorem wordWindow_448_8 : checkWordWindow 448 8 = true :=
  appendWindows (start := 448) (a := 4) (b := 4) wordWindow_448_4 wordWindow_452_4

private theorem wordWindow_440_16 : checkWordWindow 440 16 = true :=
  appendWindows (start := 440) (a := 8) (b := 8) wordWindow_440_8 wordWindow_448_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_456_4 : checkWordWindow 456 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_460_4 : checkWordWindow 460 4 = true := by
  decide +kernel

private theorem wordWindow_456_8 : checkWordWindow 456 8 = true :=
  appendWindows (start := 456) (a := 4) (b := 4) wordWindow_456_4 wordWindow_460_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_464_4 : checkWordWindow 464 4 = true := by
  decide +kernel

private theorem wordWindow_456_12 : checkWordWindow 456 12 = true :=
  appendWindows (start := 456) (a := 8) (b := 4) wordWindow_456_8 wordWindow_464_4

private theorem wordWindow_440_28 : checkWordWindow 440 28 = true :=
  appendWindows (start := 440) (a := 16) (b := 12) wordWindow_440_16 wordWindow_456_12

private theorem wordWindow_412_56 : checkWordWindow 412 56 = true :=
  appendWindows (start := 412) (a := 28) (b := 28) wordWindow_412_28 wordWindow_440_28

private theorem wordWindow_352_116 : checkWordWindow 352 116 = true :=
  appendWindows (start := 352) (a := 60) (b := 56) wordWindow_352_60 wordWindow_412_56

private theorem wordWindow_236_232 : checkWordWindow 236 232 = true :=
  appendWindows (start := 236) (a := 116) (b := 116) wordWindow_236_116 wordWindow_352_116

private theorem wordWindow_0_468 : checkWordWindow 0 468 = true :=
  appendWindows (start := 0) (a := 236) (b := 232) wordWindow_0_236 wordWindow_236_232


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro D hc hcounts hfinal _ _ Q hq hf hsize
  exact C00F3Proof_F3Finish.no_f3_quad wordWindow_0_468 D hc hfinal hcounts Q hq hf hsize

end

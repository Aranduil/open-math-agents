import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

/-! Exclude the extreme coverage case without a free-color pair on Y. -/

section
/- Two perfect matchings on a three-by-three set cannot meet each
other in one edge and both meet a third matching of size at least
two in one edge each. -/

open Finset

namespace C00H3MatchingObstruction

private abbrev Edge := Fin 3 × Fin 3

private def Matching (s : Finset Edge) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (a.1 = b.1 ∨ a.2 = b.2) → a = b

private def full : List (Finset Edge) :=
  [{(0,0),(1,1),(2,2)}, {(0,0),(1,2),(2,1)}, {(0,1),(1,0),(2,2)},
    {(0,1),(1,2),(2,0)}, {(0,2),(1,0),(2,1)}, {(0,2),(1,1),(2,0)}]

private def points : List Edge :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => (a,b)

private def partialMatchings : List (Finset Edge) :=
  full ++ points.flatMap fun a =>
    ((points.filter fun b => a.1 != b.1 && a.2 != b.2).map fun b => {a,b})

private theorem full_cases :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ({(0,a),(1,b),(2,c)} : Finset Edge) ∈ full := by
  decide +kernel

private theorem first_injective {s : Finset Edge} (hm : Matching s) :
    Set.InjOn Prod.fst (s : Set Edge) :=
  fun _ ha _ hb he => hm _ ha _ hb (Or.inl he)

private theorem maximum {s : Finset Edge} (hm : Matching s) : s.card ≤ 3 := by
  rw [← card_image_of_injOn (first_injective hm)]
  exact (card_le_card (subset_univ _)).trans (by decide)

private theorem full_mem {s : Finset Edge} (hm : Matching s) (hs : s.card = 3) : s ∈ full := by
  have him : s.image Prod.fst = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (first_injective hm), hs]
    decide
  have get (i : Fin 3) : ∃ j : Fin 3, (i,j) ∈ s := by
    have hi : i ∈ s.image Prod.fst := him.symm ▸ mem_univ i
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp hi
    change a = i at he
    exact ⟨b,he ▸ hp⟩
  obtain ⟨a,ha⟩ := get 0
  obtain ⟨b,hb⟩ := get 1
  obtain ⟨c,hc⟩ := get 2
  have distinct (i j : Fin 3) (hij : i ≠ j) (u v : Fin 3) (hu : (i,u) ∈ s) (hv : (j,v) ∈ s) :
      u ≠ v := fun he => hij (congrArg Prod.fst (hm _ hu _ hv (Or.inr he)))
  have hset : ({(0,a),(1,b),(2,c)} : Finset Edge) = s := by
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    · rw [hs]
      simp
  rw [← hset]
  exact full_cases _ _ _ (distinct 0 1 (by decide) _ _ ha hb)
    (distinct 0 2 (by decide) _ _ ha hc) (distinct 1 2 (by decide) _ _ hb hc)

private theorem in_points (a : Edge) : a ∈ points := by
  exact List.mem_flatMap.mpr ⟨a.1, List.mem_finRange _, List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩⟩

private theorem partial_mem {s : Finset Edge} (hm : Matching s) (hs : 2 ≤ s.card) :
    s ∈ partialMatchings := by
  have hmax := maximum hm
  by_cases h : s.card = 3
  · exact List.mem_append_left _ (full_mem hm h)
  have h2 : s.card = 2 := by omega
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  have ha : a ∈ ({a,b} : Finset Edge) := by simp
  have hb : b ∈ ({a,b} : Finset Edge) := by simp
  have hf : a.1 ≠ b.1 := fun e => hab (hm a ha b hb (Or.inl e))
  have hs : a.2 ≠ b.2 := fun e => hab (hm a ha b hb (Or.inr e))
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨a,in_points a,List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨in_points b,by simp [hf,hs]⟩,rfl⟩⟩

private def misses (a b c : Finset Edge) : Bool :=
  (a ∩ b).card != 1 || (a ∩ c).card != 1 || (b ∩ c).card != 1

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
private theorem finite : full.all (fun a => full.all (fun b => partialMatchings.all (misses a b))) = true := by
  decide +kernel

theorem impossible {a b c : Finset Edge}
    (ha : Matching a) (hb : Matching b) (hc : Matching c)
    (ha3 : a.card = 3) (hb3 : b.card = 3) (hc2 : 2 ≤ c.card)
    (hab : (a ∩ b).card = 1) (hac : (a ∩ c).card = 1) (hbc : (b ∩ c).card = 1) : False := by
  have ha' := List.all_eq_true.mp finite a (full_mem ha ha3)
  have hb' := List.all_eq_true.mp ha' b (full_mem hb hb3)
  have hc' := List.all_eq_true.mp hb' c (partial_mem hc hc2)
  simp [misses, hab, hac, hbc] at hc'

end C00H3MatchingObstruction
end


section
/- Intersections of two linear color classes encode partial matchings.
A triple meeting all six rows encodes a perfect matching. -/

open Finset
open scoped Classical
open C00H3MatchingObstruction

namespace C00H3TwoColorGrid

private structure Grid (X : Type) [DecidableEq X] where
  left : Fin 3 → Finset X
  right : Fin 3 → Finset X
  sepLeft : ∀ i j, i ≠ j → Disjoint (left i) (left j)
  sepRight : ∀ i j, i ≠ j → Disjoint (right i) (right j)
  linear : ∀ i j, (left i ∩ right j).card ≤ 1

variable {X : Type} [DecidableEq X]

private def union (rows : Fin 3 → Finset X) : Finset X := univ.biUnion rows

private def common (G : Grid X) : Finset X := union G.left ∩ union G.right

private theorem left_exists (G : Grid X) (v : common G) :
    ∃ i, v.1 ∈ G.left i := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_inter.mp v.2).1
  exact ⟨i,hi⟩

private theorem right_exists (G : Grid X) (v : common G) :
    ∃ i, v.1 ∈ G.right i := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_inter.mp v.2).2
  exact ⟨i,hi⟩

private noncomputable def code (G : Grid X) (v : common G) : Edge :=
  ⟨(left_exists G v).choose,(right_exists G v).choose⟩

private theorem code_left (G : Grid X) (v : common G) : v.1 ∈ G.left (code G v).1 :=
  (left_exists G v).choose_spec

private theorem code_right (G : Grid X) (v : common G) : v.1 ∈ G.right (code G v).2 :=
  (right_exists G v).choose_spec

private theorem code_injective (G : Grid X) : Function.Injective (code G) := by
  intro u v he
  apply Subtype.ext
  have hvl := code_left G v
  have hvr := code_right G v
  rw [← he] at hvl hvr
  exact card_le_one.mp (G.linear (code G u).1 (code G u).2) _ (mem_inter.mpr ⟨code_left G u,code_right G u⟩)
    _ (mem_inter.mpr ⟨hvl,hvr⟩)

private noncomputable def pattern (G : Grid X) (T : Finset X) : Finset Edge :=
  (T ∩ common G).attach.image fun v => code G ⟨v.1,(mem_inter.mp v.2).2⟩

private theorem mem_pattern (G : Grid X) (T : Finset X) (p : Edge) :
    p ∈ pattern G T ↔ ∃ v : common G, v.1 ∈ T ∧ code G v = p := by
  rw [pattern,mem_image]
  constructor
  · rintro ⟨v,_,hv⟩
    exact ⟨⟨v.1,(mem_inter.mp v.2).2⟩,(mem_inter.mp v.2).1,hv⟩
  · rintro ⟨v,hm,hp⟩
    exact ⟨⟨v.1,mem_inter.mpr ⟨hm,v.2⟩⟩,mem_attach _ _,hp⟩

private theorem pattern_card (G : Grid X) (T : Finset X) :
    (pattern G T).card = (T ∩ common G).card := by
  unfold pattern
  rw [card_image_of_injective,card_attach]
  intro v w he
  exact Subtype.ext (congrArg (fun p : common G => p.1) (code_injective G he))

private theorem pattern_inter (G : Grid X) (T U : Finset X) :
    pattern G T ∩ pattern G U = pattern G (T ∩ U) := by
  ext p
  rw [mem_inter,mem_pattern,mem_pattern,mem_pattern]
  constructor
  · rintro ⟨⟨v,hv,he⟩,⟨w,hw,he'⟩⟩
    have same := code_injective G (he.trans he'.symm)
    exact ⟨v,mem_inter.mpr ⟨hv,same.symm ▸ hw⟩,he⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨⟨v,(mem_inter.mp hv).1,he⟩,⟨v,(mem_inter.mp hv).2,he⟩⟩

private def Meets (G : Grid X) (T : Finset X) : Prop :=
  (∀ i, (T ∩ G.left i).card = 1) ∧ (∀ i, (T ∩ G.right i).card = 1)

private theorem is_matching (G : Grid X) (T : Finset X) (hT : Meets G T) :
    Matching (pattern G T) := by
  intro p hp q hq he
  obtain ⟨u,hu,rfl⟩ := (mem_pattern G T p).mp hp
  obtain ⟨v,hv,rfl⟩ := (mem_pattern G T q).mp hq
  rcases he with he | he
  · have hvl := code_left G v
    rw [← he] at hvl
    have he' := card_le_one.mp (hT.1 (code G u).1).le _
      (mem_inter.mpr ⟨hu,code_left G u⟩) _ (mem_inter.mpr ⟨hv,hvl⟩)
    exact congrArg (code G) (Subtype.ext he')
  · have hvr := code_right G v
    rw [← he] at hvr
    have he' := card_le_one.mp (hT.2 (code G u).2).le _
      (mem_inter.mpr ⟨hu,code_right G u⟩) _ (mem_inter.mpr ⟨hv,hvr⟩)
    exact congrArg (code G) (Subtype.ext he')

private theorem cover_card (rows : Fin 3 → Finset X) (T : Finset X)
    (hSep : ∀ i j, i ≠ j → Disjoint (rows i) (rows j))
    (hMeet : ∀ i, (T ∩ rows i).card = 1) : (T ∩ union rows).card = 3 := by
  have he : T ∩ union rows = univ.biUnion (fun i => T ∩ rows i) := by
    ext v
    constructor
    · rintro hv
      obtain ⟨hvT,hvU⟩ := mem_inter.mp hv
      obtain ⟨i,hi,hvI⟩ := mem_biUnion.mp hvU
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hvT,hvI⟩⟩
    · intro hv
      obtain ⟨i,hi,hvI⟩ := mem_biUnion.mp hv
      exact mem_inter.mpr ⟨(mem_inter.mp hvI).1,mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hvI).2⟩⟩
  rw [he,card_biUnion (fun i _ j _ hij => (hSep i j hij).mono inter_subset_right inter_subset_right),
    sum_const_nat (fun i _ => hMeet i),mul_one,card_univ,Fintype.card_fin]

private theorem triple_cover (G : Grid X) (T : Finset X) (hT : Meets G T)
    (hcard : T.card = 3) : T ⊆ common G := by
  have left : T ∩ union G.left = T := eq_of_subset_of_card_le inter_subset_left (by
    rw [cover_card G.left T G.sepLeft hT.1,hcard])
  have right : T ∩ union G.right = T := eq_of_subset_of_card_le inter_subset_left (by
    rw [cover_card G.right T G.sepRight hT.2,hcard])
  intro v hv
  exact mem_inter.mpr ⟨(mem_inter.mp (left.symm ▸ hv)).2,(mem_inter.mp (right.symm ▸ hv)).2⟩

private theorem quad_cover (G : Grid X) (T : Finset X) (hT : Meets G T)
    (hc : T.card ≤ 4) : 2 ≤ (T ∩ common G).card := by
  have h := card_union_add_card_inter (T ∩ union G.left) (T ∩ union G.right)
  have hle := card_le_card (union_subset inter_subset_left inter_subset_left :
    (T ∩ union G.left) ∪ (T ∩ union G.right) ⊆ T)
  have hi : (T ∩ union G.left) ∩ (T ∩ union G.right) = T ∩ common G := by
    ext v
    simp only [mem_inter,common]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  rw [cover_card G.left T G.sepLeft hT.1,cover_card G.right T G.sepRight hT.2,hi] at h
  omega

set_option maxHeartbeats 1200000 in
theorem impossible (G : Grid X) (A B C : Finset X)
    (ha : Meets G A) (hb : Meets G B) (hc : Meets G C)
    (ha3 : A.card = 3) (hb3 : B.card = 3) (hc4 : C.card ≤ 4)
    (hab : (A ∩ B).card = 1) (hac : (A ∩ C).card = 1) (hbc : (B ∩ C).card = 1) : False := by
  have hA := triple_cover G A ha ha3
  have hB := triple_cover G B hb hb3
  apply C00H3MatchingObstruction.impossible
    (is_matching G A ha) (is_matching G B hb) (is_matching G C hc)
  · rw [pattern_card,inter_eq_left.mpr hA,ha3]
  · rw [pattern_card,inter_eq_left.mpr hB,hb3]
  · rw [pattern_card]
    exact quad_cover G C hc hc4
  · rw [pattern_inter,pattern_card,inter_eq_left.mpr (inter_subset_left.trans hA),hab]
  · rw [pattern_inter,pattern_card,inter_eq_left.mpr (inter_subset_left.trans hA),hac]
  · rw [pattern_inter,pattern_card,inter_eq_left.mpr (inter_subset_left.trans hB),hbc]

end C00H3TwoColorGrid
end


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

open private F O Y W W34 w0 w1 w2 wCount yCount use0 i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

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
/- If no free-color pair touches Y, a two-block distinguished color
forces thirteen large blocks and exactly one quad. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz used ac td rdeg pd remaining nb from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.hWeq SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12
  SubA2Frame.hi13 SubA2Frame.hi23 SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  suba2_f_pair_rdeg_ge5 suba2_used_x suba2_full_Y uFOf suba2_sum_I_split suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.core Circumstances.frame Circumstances.nonemptyColors Circumstances.valid Circumstances.residualSix
  Circumstances.A Circumstances.minimal Circumstances.proper
  Circumstances.assignedThree Circumstances.oneLarge oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F O i0 i1 i2 i3 w0 w1 w2 wCount yCount use0 low
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
namespace C00YPairRequirement

private def noFreePairOnY (D : Circumstances) : Prop :=
  ∀ f ∈ F D, ∀ y z : V, y ∈ Y D → (({y, z} : B), f) ∈ Circumstances.A D → False

private lemma yLargeCover_any (D : Circumstances) (h : noFreePairOnY D) {f : I} (hf : f ∈ F D)
    {y : V} (hy : y ∈ Y D) :
    ∃ T ∈ cblk (Circumstances.c D) f, y ∈ T.1 := by
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hu := suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
    (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
    (Circumstances.labels D) hy hf'
  rcases mem_union.mp hu with ht | hp
  · obtain ⟨T, hyT, hc⟩ := mem_tc.mp ht
    exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hc⟩, hyT⟩
  · obtain ⟨p, hpA, hyp, hpf⟩ := mem_pc.mp hp
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (pair2 ((Circumstances.valid D).1 _ hpA).1)
    have hy' : y = a ∨ y = b := by simpa [he] using hyp
    have hp' : (({a, b} : B), f) ∈ Circumstances.A D :=
      (show p = (({a, b} : B), f) from Prod.ext he hpf) ▸ hpA
    rcases hy' with rfl | rfl
    · exact (h f hf y _ hy hp').elim
    · have hp'' : (({y, a} : B), f) ∈ Circumstances.A D := by
        rw [Finset.pair_comm y a]
        exact hp'
      exact (h f hf y _ hy hp'').elim

private lemma freeColorLower_any (D : Circumstances) (h : noFreePairOnY D) :
    ∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f := by
  intro f hf
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hsub : Y D ⊆ (cblk (Circumstances.c D) f).biUnion (fun T => T.1) := by
    intro y hy
    exact mem_biUnion.mpr (yLargeCover_any D h hf hy)
  have hcard := (card_le_card hsub).trans card_biUnion_le
  rw [hy] at hcard
  have hupper : ∑ T ∈ cblk (Circumstances.c D) f, T.1.card ≤
      4 * csz (Circumstances.c D) f := by
    calc
      _ ≤ ∑ _T ∈ cblk (Circumstances.c D) f, 4 := by
        apply sum_le_sum
        intro T _
        exact QuadFrame.maxSize (Circumstances.frame D) T.1
          (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
      _ = _ := by simp [csz, Nat.mul_comm]
  omega


private lemma not_two_free_classes_any (D : Circumstances) (h : noFreePairOnY D) {f g : I} (hf : f ∈ F D) (hg : g ∈ F D)
    (hfg : f ≠ g) (hf2 : csz (Circumstances.c D) f = 2)
    (hg2 : csz (Circumstances.c D) g = 2) : False := by
  obtain ⟨P, Q, _, hPQ⟩ := card_eq_two.mp hf2
  have hsubY : Y D ⊆ P.1 ∪ Q.1 := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := yLargeCover_any D h hf hy
    rw [hPQ, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact mem_union_left _ hyT
    · exact mem_union_right _ hyT
  have hP : Circumstances.c D P = f := (mem_filter.mp
    (show P ∈ cblk (Circumstances.c D) f by rw [hPQ]; simp)).2
  have hQ : Circumstances.c D Q = f := (mem_filter.mp
    (show Q ∈ cblk (Circumstances.c D) f by rw [hPQ]; simp)).2
  let C := cblk (Circumstances.c D) g
  have hm (T : ↑(Triples (Circumstances.M D))) :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
  have hcap (T) (ht : T ∈ C) : (T.1 ∩ Y D).card ≤ 2 := by
    have hTc : Circumstances.c D T = g := (mem_filter.mp ht).2
    have hTP : T.1 ≠ P.1 := fun he => hfg (hP.symm.trans
      ((show T = P from Subtype.ext he) ▸ hTc))
    have hTQ : T.1 ≠ Q.1 := fun he => hfg (hQ.symm.trans
      ((show T = Q from Subtype.ext he) ▸ hTc))
    calc
      _ ≤ (T.1 ∩ P.1 ∪ T.1 ∩ Q.1).card := by
        apply card_le_card
        intro v hv
        obtain ⟨hvT, hvY⟩ := mem_inter.mp hv
        rcases mem_union.mp (hsubY hvY) with hvP | hvQ
        · exact mem_union_left _ (mem_inter.mpr ⟨hvT, hvP⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hvT, hvQ⟩)
      _ ≤ (T.1 ∩ P.1).card + (T.1 ∩ Q.1).card := card_union_le _ _
      _ ≤ 2 := Nat.add_le_add
        (QuadFrame.linear (Circumstances.frame D) _ (hm T) _ (hm P) hTP)
        (QuadFrame.linear (Circumstances.frame D) _ (hm T) _ (hm Q) hTQ)
  have hcover : Y D ⊆ C.biUnion (fun T => T.1 ∩ Y D) := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := yLargeCover_any D h hg hy
    exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hyT, hy⟩⟩
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hbound := (card_le_card hcover).trans card_biUnion_le
  have hupper : ∑ T ∈ C, (T.1 ∩ Y D).card ≤ 4 := by
    calc
      _ ≤ ∑ _T ∈ C, 2 := sum_le_sum hcap
      _ = _ := by rw [sum_const, smul_eq_mul]; change csz (Circumstances.c D) g * 2 = 4; rw [hg2]
  omega

end C00YPairRequirement
end


section
/- Large-block shapes when no assigned free-color pair meets Y. -/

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

open private F O Y W W34 w0 w1 w2 wCount yCount use0 i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (proper_disjoint)

open C00YPairRequirement (noFreePairOnY freeColorLower_any not_two_free_classes_any yLargeCover_any)

namespace C00NoFreeGeometry

private def Geometry (D : Circumstances) : Prop :=
  noFreePairOnY D ∧ ((F D).filter fun g => csz (Circumstances.c D) g = 3).card = 2 ∧
    (∀ g ∈ O D, csz (Circumstances.c D) g = 1) ∧
    ∃ f ∈ F D, csz (Circumstances.c D) f = 2

set_option maxHeartbeats 800000 in
theorem of_no_free_pair (D : Circumstances) (hc : colorSize D = 2) (hcounts : oneQuadThirteen D)
    (hno : noFreePairOnY D) : Geometry D := by
  have hlo := freeColorLower_any D hno
  have h01 : i0 D ≠ i1 D := SubA2Frame.hi01 (Circumstances.labels D)
  have h02 : i0 D ≠ i2 D := SubA2Frame.hi02 (Circumstances.labels D)
  have h12 : i1 D ≠ i2 D := SubA2Frame.hi12 (Circumstances.labels D)
  have h30 : i3 D ≠ i0 D := (SubA2Frame.hi03 (Circumstances.labels D)).symm
  have h31 : i3 D ≠ i1 D := (SubA2Frame.hi13 (Circumstances.labels D)).symm
  have h32 : i3 D ≠ i2 D := (SubA2Frame.hi23 (Circumstances.labels D)).symm
  have hO : (O D).card = 3 := by
    change ({i0 D, i1 D, i2 D} : Finset I).card = 3
    simp [h01, h02, h12]
  have hF : (F D).card = 3 := by
    have h4 : ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4 := by
      simp [h01, h02, h12, h30, h31, h32]
    change (univ \ {i3 D, i0 D, i1 D, i2 D} : Finset I).card = 3
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hsum : ∑ i : I, csz (Circumstances.c D) i = 13 := by
    have hcard : (Triples (Circumstances.M D)).card = 13 := hcounts.2
    simpa only [csz, cblk, card_attach, hcard] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hFset : F D = (univ \ {i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    ext i
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
      or_comm, or_left_comm]
  have hsp : 13 = (∑ i ∈ F D, csz (Circumstances.c D) i) +
      (∑ i ∈ O D, csz (Circumstances.c D) i) + 2 := by
    rw [hFset, ← hsum, ← show csz (Circumstances.c D) (i3 D) = 2 from hc]
    exact suba2_sum_I_split (Circumstances.labels D) (csz (Circumstances.c D))
  have hOlo : 3 ≤ ∑ i ∈ O D, csz (Circumstances.c D) i := by
    calc
      3 = ∑ _i ∈ O D, 1 := by rw [sum_const, smul_eq_mul, mul_one, hO]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have hex : ∃ f ∈ F D, csz (Circumstances.c D) f = 2 := by
    by_contra hn
    push Not at hn
    have hFbig : 9 ≤ ∑ i ∈ F D, csz (Circumstances.c D) i := by
      calc
        9 = ∑ _i ∈ F D, 3 := by rw [sum_const, smul_eq_mul, hF]
        _ ≤ _ := sum_le_sum fun i hi => by have := hlo i hi; have := hn i hi; omega
    omega
  obtain ⟨f, hf, hf2⟩ := hex
  let S := (F D).erase f
  have hS : S.card = 2 := by simp [S, hf, hF]
  have h3 (g) (hg : g ∈ S) : 3 ≤ csz (Circumstances.c D) g := by
    obtain ⟨hgf, hgfF⟩ := mem_erase.mp hg
    have hgl := hlo g hgfF
    by_contra hn
    exact not_two_free_classes_any D hno hf hgfF hgf.symm hf2 (by omega)
  have hsumS : 6 ≤ ∑ i ∈ S, csz (Circumstances.c D) i := by
    calc
      6 = ∑ _i ∈ S, 3 := by rw [sum_const, smul_eq_mul, hS]
      _ ≤ _ := sum_le_sum h3
  have hsplit : (∑ i ∈ F D, csz (Circumstances.c D) i) = 2 + ∑ i ∈ S, csz (Circumstances.c D) i := by
    rw [← add_sum_erase _ _ hf, hf2]
  rw [hsplit] at hsp
  have hforce (g) (hg : g ∈ S) : csz (Circumstances.c D) g = 3 := by
    have hgl := h3 g hg
    by_contra hn
    have hgt : (∑ _i ∈ S, 3) < ∑ i ∈ S, csz (Circumstances.c D) i :=
      sum_lt_sum h3 ⟨g, hg, by omega⟩
    rw [sum_const, smul_eq_mul, hS] at hgt
    omega
  have hthree : ((F D).filter fun i => csz (Circumstances.c D) i = 3) = S := by
    ext g
    constructor
    · intro hg
      have hge := (mem_filter.mp hg).2
      exact mem_erase.mpr ⟨fun he => by rw [he, hf2] at hge; omega, (mem_filter.mp hg).1⟩
    · intro hg
      exact mem_filter.mpr ⟨(mem_erase.mp hg).2, hforce g hg⟩
  have hOrd (g : I) (hg : g ∈ O D) : csz (Circumstances.c D) g = 1 := by
    by_contra he
    have hp := Circumstances.nonemptyColors D g
    have hb : (∑ _i ∈ O D, 1) < ∑ i ∈ O D, csz (Circumstances.c D) i :=
      sum_lt_sum (fun i _ => Circumstances.nonemptyColors D i) ⟨g, hg, by omega⟩
    rw [sum_const, smul_eq_mul, mul_one, hO] at hb
    omega
  exact ⟨hno, by rw [hthree]; exact hS, hOrd, f, hf, hf2⟩

private theorem free_three_classes (D : Circumstances) (h : Geometry D) :
    ∃ g ∈ F D, ∃ j ∈ F D, g ≠ j ∧
      csz (Circumstances.c D) g = 3 ∧ csz (Circumstances.c D) j = 3 := by
  let S := (F D).filter fun t => csz (Circumstances.c D) t = 3
  have hS : S.card = 2 := h.2.1
  obtain ⟨g, j, hgj, hset⟩ := card_eq_two.mp hS
  have hg : g ∈ S := by rw [hset]; simp
  have hj : j ∈ S := by rw [hset]; simp
  exact ⟨g, (mem_filter.mp hg).1, j, (mem_filter.mp hj).1, hgj,
    (mem_filter.mp hg).2, (mem_filter.mp hj).2⟩


end C00NoFreeGeometry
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


end C00EightColoring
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


end C00DoubleIntoSingletons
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
open private i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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


end C00EightCliques
end


section
/- If free pairs avoid Y, the two free three-block colors and the
ordinary singleton colors cannot occur in a thirteen-block core. -/

open Finset
open scoped Classical
open private V B I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi12 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private F O i0 i1 i2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (linear large_max)
open C00NormalizeGeometry (proper_disjoint)
open C00YPairRequirement (noFreePairOnY)
open C00NoFreeGeometry (free_three_classes)

namespace C00H3NoFreeGridFinish

set_option maxHeartbeats 1500000 in
theorem impossible (D : Circumstances) (hc : colorSize D = 2) (h13 : oneQuadThirteen D)
    (hn : noFreePairOnY D) : False := by
  let c := Circumstances.c D
  let L := Circumstances.labels D
  have h := C00NoFreeGeometry.of_no_free_pair D hc h13 hn
  obtain ⟨g,hg,j,hj,hgj,hg3,hj3⟩ := free_three_classes D h
  let G : Fin 3 ≃ ↥(cblk c g) := (equivFinOfCardEq hg3).symm
  let H : Fin 3 ≃ ↥(cblk c j) := (equivFinOfCardEq hj3).symm
  have distinct (a b : Fin 3) : (G a).1 ≠ (H b).1 := by
    intro he
    have hgColor := (mem_filter.mp (G a).2).2
    have hjColor := (mem_filter.mp (H b).2).2
    exact hgj (hgColor.symm.trans ((congrArg c he).trans hjColor))
  let grid : C00H3TwoColorGrid.Grid V :=
    ⟨fun i => (G i).1.1, fun i => (H i).1.1,
      fun a b hn => proper_disjoint D (G a).2 (G b).2 (fun he => hn (G.injective (Subtype.ext he))),
      fun a b hn => proper_disjoint D (H a).2 (H b).2 (fun he => hn (H.injective (Subtype.ext he))),
      fun a b => linear D (distinct a b)⟩
  have hO : (O D).card = 3 := by
    simp [O,i0,i1,i2,L,SubA2Frame.hi01 L,SubA2Frame.hi02 L,SubA2Frame.hi12 L]
  let idO : Fin 3 ≃ ↥(O D) := (equivFinOfCardEq hO).symm
  have slots (i : Fin 3) : ∃ T : Large D, cblk c (idO i).1 = {T} :=
    card_eq_one.mp (h.2.2.1 (idO i).1 (idO i).2)
  choose ord hord using slots
  have ordColor (i) : c (ord i) = (idO i).1 := (mem_filter.mp
    (show ord i ∈ cblk c (idO i).1 by rw [hord i]; simp)).2
  have ordInjective : Function.Injective ord := by
    intro a b he
    exact idO.injective (Subtype.ext ((ordColor a).symm.trans ((congrArg c he).trans (ordColor b))))
  have hs (i) : csz c (c (ord i)) = 1 := by
    rw [ordColor]
    exact h.2.2.1 _ (idO i).2
  have ordMem (i) : c (ord i) ∈ O D := (ordColor i).symm ▸ (idO i).2
  have ordDistinct (f : I) (hf : f ∈ F D) (i : Fin 3) : c (ord i) ≠ f := by
    intro he
    exact (mem_sdiff.mp hf).2 (mem_insert_of_mem (he ▸ ordMem i))
  have meetings (i : Fin 3) : C00H3TwoColorGrid.Meets grid (ord i).1 := by
    constructor <;> intro z
    · have hi : ord i ≠ (G z).1 := fun he => ordDistinct g hg i
        ((congrArg c he).trans (mem_filter.mp (G z).2).2)
      have hle := linear D hi
      have hpos : 0 < ((ord i).1 ∩ (G z).1.1).card := card_pos.mpr (by
        rw [inter_comm]
        exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
          hg3 (hs i) (G z).2 (mem_filter.mpr ⟨mem_attach _ _,rfl⟩))
      change ((ord i).1 ∩ (G z).1.1).card = 1
      omega
    · have hi : ord i ≠ (H z).1 := fun he => ordDistinct j hj i
        ((congrArg c he).trans (mem_filter.mp (H z).2).2)
      have hle := linear D hi
      have hpos : 0 < ((ord i).1 ∩ (H z).1.1).card := card_pos.mpr (by
        rw [inter_comm]
        exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
          hj3 (hs i) (H z).2 (mem_filter.mpr ⟨mem_attach _ _,rfl⟩))
      change ((ord i).1 ∩ (H z).1.1).card = 1
      omega
  have meetOrd (a b : Fin 3) (hne : a ≠ b) : ((ord a).1 ∩ (ord b).1).card = 1 := by
    have hn' : ord a ≠ ord b := fun he => hne (ordInjective he)
    have hle := linear D hn'
    have hpos : 0 < ((ord a).1 ∩ (ord b).1).card := by
      apply card_pos.mpr
      by_contra hempty
      exact C00DoubleIntoSingletons.merge_singletons D (ord a) (ord b) hn' (hs a) (hs b)
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hempty))
    omega
  have splitSize (a : Fin 3) : (ord a).1.card = 3 ∨ (ord a).1.card = 4 := by
    have hmin := (mem_filter.mp (ord a).2).2
    have hmax := large_max D (ord a)
    omega
  have oneQuad (a b : Fin 3) (hne : a ≠ b) (ha : (ord a).1.card = 4) (hb : (ord b).1.card = 4) :
      False := by
    let Q := (Triples (Circumstances.M D)).filter fun t => t.card = 4
    have hcard : Q.card = 1 := h13.1
    have he := card_le_one.mp hcard.le _ (mem_filter.mpr ⟨(ord a).2,ha⟩) _
      (mem_filter.mpr ⟨(ord b).2,hb⟩)
    exact hne (ordInjective (Subtype.ext he))
  have reject (a b z : Fin 3) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
      (ha : (ord a).1.card = 3) (hb : (ord b).1.card = 3) : False :=
    C00H3TwoColorGrid.impossible grid _ _ _ (meetings a) (meetings b) (meetings z) ha hb
      (large_max D (ord z)) (meetOrd a b hab) (meetOrd a z haz) (meetOrd b z hbz)
  rcases splitSize 0 with ha | ha
  · rcases splitSize 1 with hb | hb
    · exact reject 0 1 2 (by decide) (by decide) (by decide) ha hb
    · rcases splitSize 2 with hz | hz
      · exact reject 0 2 1 (by decide) (by decide) (by decide) ha hz
      · exact oneQuad 1 2 (by decide) hb hz
  · rcases splitSize 1 with hb | hb
    · rcases splitSize 2 with hz | hz
      · exact reject 1 2 0 (by decide) (by decide) (by decide) hb hz
      · exact oneQuad 0 2 (by decide) ha hz
    · exact oneQuad 0 1 (by decide) ha hb

end C00H3NoFreeGridFinish
end

section
open Finset
open private V B I from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.A Circumstances.c colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private coverageSize wCount yCount low F Y from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00YPairRequirement (noFreePairOnY)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  wCount D = 0 → yCount D = 3 → ¬ low D →
  (∃ f ∈ F D, ∃ y ∈ Y D, ∃ z ∈ Y D, (({y, z} : B), f) ∈ Circumstances.A D) → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  wCount D = 0 → yCount D = 3 → ¬ low D →
  (∃ f ∈ F D, ∃ y ∈ Y D, ∃ z ∉ Y D, (({y, z} : B), f) ∈ Circumstances.A D) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 D hc hn hcoverage hw hy hhigh
  by_cases hno : noFreePairOnY D
  · exact C00H3NoFreeGridFinish.impossible D hc hn hno
  apply hno
  intro f hf y z hy' hp
  by_cases hz : z ∈ Y D
  · exact h1 D hc hn hcoverage hw hy hhigh ⟨f, hf, y, hy', z, hz, hp⟩
  · exact h2 D hc hn hcoverage hw hy hhigh ⟨f, hf, y, hy', z, hz, hp⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
end

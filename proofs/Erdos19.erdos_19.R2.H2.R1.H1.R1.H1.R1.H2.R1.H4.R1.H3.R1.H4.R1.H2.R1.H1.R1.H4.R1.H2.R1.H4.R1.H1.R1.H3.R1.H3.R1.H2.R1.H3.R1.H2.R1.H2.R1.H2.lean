import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

/-! Exclude the case where x is the only vertex of pair degree nine. -/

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
open private C00NormalizeGeometry.proper_disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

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
open private F W W34 Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace C00W34Geometry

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


end C00W34Geometry
end

section
/- Restrict the endpoints of a free-color pair in the full ordinary coverage case. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz used ac td rdeg pd remaining nb from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hWeq SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12
  SubA2Frame.hi13 SubA2Frame.hi23 SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  suba2_f_pair_rdeg_ge5 suba2_used_x suba2_full_W012 suba2_yy_f_pair_props
  suba2_w34_y_f_false used_card_eq_ac_add_td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.core Circumstances.frame Circumstances.nonemptyColors Circumstances.valid Circumstances.residualSix
  Circumstances.A Circumstances.minimal Circumstances.proper
  Circumstances.assignedThree Circumstances.oneLarge oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F O i0 i1 i2 i3 w0 w1 w2 wCount yCount use0 low
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
namespace C00H3FullHighPairs

private theorem avoids_color0 (D : Circumstances) (hy0 : yCount D = 0) {v : V} (hv : v ∈ Y D) :
    ¬ use0 D v := by
  intro he
  have hpos : 0 < yCount D := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, he⟩⟩
  omega

private theorem uses_color0 (D : Circumstances) (hw3 : wCount D = 3) {v : V} (hv : v ∈ W D) :
    use0 D v := by
  have hw : (W D).card = 3 := by
    change ({w0 D, w1 D, w2 D} : B).card = 3
    simp [SubA2Frame.hw01 (Circumstances.labels D), SubA2Frame.hw02 (Circumstances.labels D),
      SubA2Frame.hw12 (Circumstances.labels D)]
  have hEq : (W D).filter (use0 D) = W D := eq_of_subset_of_card_le (filter_subset _ _) (by
    change (W D).card ≤ wCount D
    omega)
  exact (mem_filter.mp (hEq.symm ▸ hv)).2

set_option maxHeartbeats 1500000 in
theorem restrict_partner (D : Circumstances) (hw3 : wCount D = 3) (hy0 : yCount D = 0)
    {f : I} (hf : f ∈ F D) {y z : V} (hy : y ∈ Y D)
    (hp : (({y, z} : B), f) ∈ Circumstances.A D) :
    (z ∈ W D ∧ rdeg (Circumstances.M D) (Circumstances.A D) z = 5 ∧
      ac (Circumstances.A D) z = 4 ∧ td (Circumstances.M D) z = 1) ∨
    (z ∈ W34 D ∧ td (Circumstances.M D) z ≤ 2) := by
  let x := Circumstances.x D
  let c := Circumstances.c D
  let A := Circumstances.A D
  let M := Circumstances.M D
  let L := Circumstances.labels D
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hfx : f ∉ used c A x := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) L]
    exact hf'
  have hzx : z ≠ x := fun h => hfx (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  have hyz : y ≠ z := mem_pair_ne ((Circumstances.valid D).1 _ hp).1
  have hxy : ({x, y} : B) ∈ remaining M A := mem_nb.mp hy
  have hrd : 5 ≤ rdeg M A z := suba2_f_pair_rdeg_ge5 (Circumstances.valid D) (Circumstances.minimal D)
    hzx.symm (Circumstances.residualSix D) hxy hp hfx
  have hzY : z ∉ Y D := by
    intro hz
    have hh := suba2_yy_f_pair_props (Circumstances.frame D) (Circumstances.core D) (Circumstances.proper D)
      (Circumstances.valid D) (Circumstances.minimal D) (Circumstances.residualSix D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) L hy hz hyz hf' hp
    exact (avoids_color0 D hy0 hy) (hh.2.2.2.2.2.2.1.mpr (avoids_color0 D hy0 hz))
  have hzW : z ∈ W D ∪ W34 D := by
    have h' : z ∈ univ \ insert x (Y D) := mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hzY]⟩
    rw [SubA2Frame.hWeq L] at h'
    simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at h' ⊢
    tauto
  rcases mem_union.mp hzW with hzW | hz34
  · have hF : (F D).card = 3 := by
      have hn : ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4 := by
        change ({SubA2Frame.i3 L, SubA2Frame.i0 L, SubA2Frame.i1 L, SubA2Frame.i2 L} : Finset I).card = 4
        simp [SubA2Frame.hi01 L, SubA2Frame.hi02 L, SubA2Frame.hi12 L,
          (SubA2Frame.hi03 L).symm, (SubA2Frame.hi13 L).symm, (SubA2Frame.hi23 L).symm]
      change (univ \ {i3 D, i0 D, i1 D, i2 D}).card = 3
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hn]
    obtain ⟨g, hg, hgz⟩ : ∃ g ∈ O D, g ∈ used c A z := by
      rcases (show z = w0 D ∨ z = w1 D ∨ z = w2 D from by simpa only [W, mem_insert, mem_singleton] using hzW)
        with rfl | rfl | rfl
      · exact ⟨i0 D, by simp [O], mem_union_right _ (mem_pc.mpr ⟨_, SubA2Frame.hp0 L, mem_insert_of_mem (mem_singleton_self _), rfl⟩)⟩
      · exact ⟨i1 D, by simp [O], mem_union_right _ (mem_pc.mpr ⟨_, SubA2Frame.hp1 L, mem_insert_of_mem (mem_singleton_self _), rfl⟩)⟩
      · exact ⟨i2 D, by simp [O], mem_union_right _ (mem_pc.mpr ⟨_, SubA2Frame.hp2 L, mem_insert_of_mem (mem_singleton_self _), rfl⟩)⟩
    have hgi : g ≠ i3 D := by
      simp only [O, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact SubA2Frame.hi03 L
      · exact SubA2Frame.hi13 L
      · exact SubA2Frame.hi23 L
    have hNew := card_le_card (show insert (i3 D) (insert g (F D)) ⊆ used c A z by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact uses_color0 D hw3 hzW
      rcases mem_insert.mp hj with rfl | hj
      · exact hgz
      have hm : j ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
        simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hj ⊢
        tauto
      exact suba2_full_W012 (Circumstances.proper D) (Circumstances.valid D) (Circumstances.minimal D)
        (Circumstances.coverage D) (Circumstances.residualSix D) (Circumstances.assignedThree D)
        (Circumstances.oneLarge D) L hzW hm)
    have hgF : g ∉ F D := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hg)
    have hiF : i3 D ∉ F D := by simp [F]
    rw [card_insert_of_notMem (by simp [hgi.symm, hiF]), card_insert_of_notMem hgF, hF,
      used_card_eq_ac_add_td (Circumstances.valid D) (Circumstances.proper D)] at hNew
    have hB := d_bound (Circumstances.core D) z
    have hP := pd_le_nine (Circumstances.core D) z
    have hS := residual_split (Circumstances.valid D) z
    change rdeg M A z + ac A z = pd M z at hS
    change pd M z + 2 * td M z ≤ 11 at hB
    change pd M z ≤ 9 at hP
    change 5 ≤ ac A z + td M z at hNew
    change 5 ≤ rdeg M A z at hrd
    change (z ∈ W D ∧ rdeg M A z = 5 ∧ ac A z = 4 ∧ td M z = 1) ∨ _
    exact Or.inl ⟨hzW, by omega, by omega, by omega⟩
  · right
    refine ⟨hz34, ?_⟩
    by_contra! he
    exact suba2_w34_y_f_false (Circumstances.core D) (Circumstances.valid D) (Circumstances.minimal D)
      hzx.symm (Circumstances.residualSix D) (by omega) hxy hp hfx

end C00H3FullHighPairs
end

section
/- In the full-W012 single-high case, a free-color pair has exactly
one endpoint in W012 plus Y and one endpoint in W34. -/

open Finset E19H4Absorb7Pd9 E19H4Absorb7Pd9H1
open private V B I Entry Triples pd ac nb used cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.A Circumstances.c Circumstances.x
  Circumstances.valid Circumstances.proper Circumstances.core Circumstances.frame Circumstances.labels
  Circumstances.coverage Circumstances.minimal Circumstances.assignedThree Circumstances.residualSix
  Circumstances.oneLarge Circumstances.nonemptyColors oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hWeq SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hw34
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi12 SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23
  suba2_used_x suba2_full_Y suba2_full_W012 suba2_color_used_card suba2_sum_I_split
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W W34 Y F O w0 w1 w2 i0 i1 i2 i3 wCount yCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00W34Geometry (W_separated_from_W34)
open private C00NormalizeGeometry.classUpper from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00EightCliques (large_max)

namespace C00H3SingleHighPalette

private abbrev Inside (D : Circumstances) : B := W D ∪ Y D

private def pairs (D : Circumstances) (f : I) : Finset Entry :=
  (Circumstances.A D).filter fun p => p.2 = f

private def single (D : Circumstances) : Prop :=
  ¬ ∃ z : V, z ≠ Circumstances.x D ∧ pd (Circumstances.M D) z = 9

private theorem partition (D : Circumstances) :
    univ \ {Circumstances.x D} = Inside D ∪ W34 D := by
  have h := SubA2Frame.hWeq (Circumstances.labels D)
  change univ \ insert (Circumstances.x D) (Y D) = _ at h
  ext v
  have hh := Finset.ext_iff.mp h v
  simp only [Inside, W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton,
    mem_sdiff, mem_univ, true_and] at hh ⊢
  by_cases hy : v ∈ Y D
  · have hn : v ≠ Circumstances.x D := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1).symm
    tauto
  · tauto

private theorem separated (D : Circumstances) : Disjoint (Inside D) (W34 D) := by
  apply disjoint_left.mpr
  intro v hv hk
  rcases mem_union.mp hv with hw | hy
  · exact disjoint_left.mp (W_separated_from_W34 D) hw hk
  have h : v ∈ univ \ insert (Circumstances.x D) (Y D) := by
    rw [SubA2Frame.hWeq (Circumstances.labels D)]
    simp only [W34, mem_insert, mem_singleton] at hk ⊢
    tauto
  exact (mem_sdiff.mp h).2 (mem_insert_of_mem hy)

private theorem outside_card (D : Circumstances) : (W34 D).card = 2 :=
  card_pair (SubA2Frame.hw34 (Circumstances.labels D))

private theorem inside_card (D : Circumstances) : (Inside D).card = 9 := by
  have h := card_union_of_disjoint (separated D)
  rw [← partition D, ← erase_eq, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, outside_card] at h
  omega

private theorem free_not_x (D : Circumstances) {f : I} (hf : f ∈ F D) :
    f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
  rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D) (Circumstances.assignedThree D)
    (Circumstances.oneLarge D) (Circumstances.labels D)]
  simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
  tauto

private theorem free_on_inside (D : Circumstances) {f : I} (hf : f ∈ F D) {v : V} (hv : v ∈ Inside D) :
    f ∈ used (Circumstances.c D) (Circumstances.A D) v := by
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  rcases mem_union.mp hv with hw | hy
  · exact suba2_full_W012 (Circumstances.proper D) (Circumstances.valid D) (Circumstances.minimal D)
      (Circumstances.coverage D) (Circumstances.residualSix D) (Circumstances.assignedThree D)
      (Circumstances.oneLarge D) (Circumstances.labels D) hw hf'
  · exact suba2_full_Y (Circumstances.proper D) (Circumstances.valid D) (Circumstances.minimal D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D) hy hf'

set_option maxHeartbeats 1800000 in
theorem crosses (D : Circumstances) (hc : colorSize D = 2) (hw3 : wCount D = 3) (hy0 : yCount D = 0)
    (hSingle : single D) {f : I} (hf : f ∈ F D) {p : Entry} (hp : p ∈ pairs D f) :
    ∃ u ∈ Inside D, ∃ v ∈ W34 D, p.1 = {u, v} := by
  let A := Circumstances.A D
  let x := Circumstances.x D
  let M := Circumstances.M D
  let L := Circumstances.labels D
  have hpA : p ∈ A ∧ p.2 = f := mem_filter.mp hp
  have hp2 := pair2 ((Circumstances.valid D).1 p hpA.1).1
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp hp2
  have in_blocks {w : V} (hw : w ∈ p.1) : w ∈ Inside D ∪ W34 D := by
    rw [← partition]
    refine mem_sdiff.mpr ⟨mem_univ _, fun he => ?_⟩
    have h : w = Circumstances.x D := mem_singleton.mp he
    have hx : Circumstances.x D ∈ p.1 := h ▸ hw
    exact free_not_x D hf (mem_union_right _ (mem_pc.mpr ⟨p, hpA.1, hx, hpA.2⟩))
  have hp' : (({u, v} : B), f) ∈ A :=
    (show p = (({u, v} : B), f) from Prod.ext he hpA.2) ▸ hpA.1
  have hu := in_blocks (show u ∈ p.1 from he.symm ▸ mem_insert_self _ _)
  have hv := in_blocks (show v ∈ p.1 from he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have other_of_y {y z : V} (hy : y ∈ Y D) (hAssigned : (({y, z} : B), f) ∈ A) : z ∈ W34 D := by
    rcases C00H3FullHighPairs.restrict_partner D hw3 hy0 hf hy hAssigned with h | h
    · have h9 : pd M z = 9 := by
        have hs := residual_split (Circumstances.valid D) z
        rw [h.2.1, h.2.2.1] at hs
        exact hs.symm
      have hz : z ≠ Circumstances.x D := by
        intro he
        have hx : Circumstances.x D ∈ ({y,z} : B) := he ▸ mem_insert_of_mem (mem_singleton_self _)
        exact free_not_x D hf (mem_union_right _ (mem_pc.mpr ⟨(({y,z} : B), f), hAssigned, hx, rfl⟩))
      exact (hSingle ⟨z, hz, h9⟩).elim
    · exact h.1
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · rcases mem_union.mp hu with hw | hy
    · rcases mem_union.mp hv with hw' | hy'
      · obtain ⟨T, _, _, heq⟩ :=
          C00H3LowNoW.full_ordinary_block D hc (by omega) hy0
        exact (E19H4Absorb7Pd9.lin_disj_pair_triple (Circumstances.frame D) (Circumstances.core D)
          (T := T) huv (heq.symm ▸ hw) (heq.symm ▸ hw') ((Circumstances.valid D).1 _ hp').1).elim
      · have h := other_of_y hy' (by rw [Finset.pair_comm]; exact hp')
        exact (disjoint_left.mp (separated D) hu h).elim
    · exact (disjoint_left.mp (separated D) hv (other_of_y hy hp')).elim
  · exact ⟨u, hu, v, hv, he⟩
  · exact ⟨v, hv, u, hu, he.trans (Finset.pair_comm _ _)⟩
  · have hU : u ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; exact mem_insert_of_mem hu
    have hV : v ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; exact mem_insert_of_mem hv
    exact (E19H4Absorb7Pd9.lin_disj_pair_triple (Circumstances.frame D) (Circumstances.core D)
      (T := SubA2Frame.Tx L) huv hU hV ((Circumstances.valid D).1 _ hp').1).elim

private theorem area_of_crosses (D : Circumstances) {f : I} (hf : f ∈ F D)
    (hCross : ∀ p ∈ pairs D f, ∃ u ∈ Inside D, ∃ v ∈ W34 D, p.1 = {u,v}) :
    9 = (∑ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ Inside D).card) + (pairs D f).card ∧
    (pairs D f).card + (∑ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ W34 D).card) ≤ 2 := by
  let c := Circumstances.c D
  let hA := Circumstances.valid D
  let Ts := cblk c f
  let Ps := pairs D f
  have fA (p : Entry) (hp : p ∈ Ps) : p ∈ Circumstances.A D ∧ p.2 = f := mem_filter.mp hp
  have fT (T : Large D) (hT : T ∈ Ts) : c T = f := (mem_filter.mp hT).2
  have he (p : Entry) (hp : p ∈ Ps) :
      (p.1 ∩ Inside D).card = 1 ∧ (p.1 ∩ W34 D).card = 1 := by
    obtain ⟨u, hu, v, hv, he⟩ := hCross p hp
    have hu' : u ∉ W34 D := fun h => disjoint_left.mp (separated D) hu h
    have hv' : v ∉ Inside D := fun h => disjoint_left.mp (separated D) h hv
    have hI : p.1 ∩ Inside D = {u} := by
      ext w
      rw [he]
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    have hO : p.1 ∩ W34 D = {v} := by
      ext w
      rw [he]
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    rw [hI, hO]
    simp only [card_singleton, and_self]
  have hi := suba2_color_used_card (Circumstances.proper D) hA f (Inside D)
  change ((Inside D).filter fun v => f ∈ used c (Circumstances.A D) v).card =
    (∑ T ∈ Ts, (T.1 ∩ Inside D).card) + (∑ p ∈ Ps, (p.1 ∩ Inside D).card) at hi
  have hfull : (Inside D).filter (fun v => f ∈ used c (Circumstances.A D) v) = Inside D :=
    filter_eq_self.mpr (fun _ hv => free_on_inside D hf hv)
  rw [hfull, inside_card D, sum_congr rfl (fun p hp => (he p hp).1), sum_const, smul_eq_mul, mul_one] at hi
  have ho := suba2_color_used_card (Circumstances.proper D) hA f (W34 D)
  change ((W34 D).filter fun v => f ∈ used c (Circumstances.A D) v).card =
    (∑ T ∈ Ts, (T.1 ∩ W34 D).card) + (∑ p ∈ Ps, (p.1 ∩ W34 D).card) at ho
  have hcard := card_le_card (filter_subset (fun v => f ∈ used c (Circumstances.A D) v) (W34 D))
  rw [ho, sum_congr rfl (fun p hp => (he p hp).2), sum_const, smul_eq_mul, mul_one, outside_card] at hcard
  refine ⟨hi, ?_⟩
  change Ps.card + (∑ T ∈ Ts, (T.1 ∩ W34 D).card) ≤ 2
  omega

private theorem area (D : Circumstances) (hc : colorSize D = 2)
    (hw3 : wCount D = 3) (hy0 : yCount D = 0) (hSingle : single D) {f : I} (hf : f ∈ F D) :
    9 = (∑ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ Inside D).card) + (pairs D f).card ∧
    (pairs D f).card + (∑ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ W34 D).card) ≤ 2 :=
  area_of_crosses D hf (fun _ hp => crosses D hc hw3 hy0 hSingle hf hp)

private theorem has_quad_if_two (D : Circumstances) (hc : colorSize D = 2)
    (hw3 : wCount D = 3) (hy0 : yCount D = 0) (hSingle : single D) {f : I} (hf : f ∈ F D) :
    2 ≤ csz (Circumstances.c D) f ∧
      (csz (Circumstances.c D) f = 2 → ∃ Q ∈ cblk (Circumstances.c D) f, Q.1.card = 4) := by
  let c := Circumstances.c D
  let T := cblk c f
  obtain ⟨ha, hb⟩ := area D hc hw3 hy0 hSingle hf
  change 9 = (∑ S ∈ T, (S.1 ∩ Inside D).card) + (pairs D f).card at ha
  have hP : (pairs D f).card ≤ 2 := hb.trans' (Nat.le_add_right _ _)
  have upper (k : Nat) (hk : ∀ S ∈ T, S.1.card ≤ k) :
      ∑ S ∈ T, (S.1 ∩ Inside D).card ≤ k * csz c f := by
    calc
      _ ≤ ∑ _S ∈ T, k := sum_le_sum fun S hS => (card_le_card inter_subset_left).trans (hk S hS)
      _ = _ := by simp [T, csz, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · have hu := upper 4 (fun S _ => large_max D S)
    change 2 ≤ csz c f
    omega
  · intro hf2
    by_contra! he
    have h := upper 3 (fun S hS =>
      have h4 := large_max D S
      have hn := he S hS
      by omega)
    change csz c f = 2 at hf2
    omega

private structure Palette (D : Circumstances) where
  small : I
  small_free : small ∈ F D
  small_two : csz (Circumstances.c D) small = 2
  quad : Large D
  quad_four : quad.1.card = 4
  quad_small : Circumstances.c D quad = small
  large₁ : I
  large₂ : I
  large₁_free : large₁ ∈ F D
  large₂_free : large₂ ∈ F D
  large₁_three : csz (Circumstances.c D) large₁ = 3
  large₂_three : csz (Circumstances.c D) large₂ = 3
  distinct_large : large₁ ≠ large₂
  ordinary_single : ∀ o ∈ O D, csz (Circumstances.c D) o = 1

set_option maxHeartbeats 2100000 in
theorem palette (D : Circumstances) (hc : colorSize D = 2)
    (h13 : oneQuadThirteen D) (hw3 : wCount D = 3) (hy0 : yCount D = 0)
    (hSingle : single D) : Nonempty (Palette D) := by
  let c := Circumstances.c D
  let L := Circumstances.labels D
  have hO : (O D).card = 3 := by
    simp [O, i0, i1, i2, L, SubA2Frame.hi01 L, SubA2Frame.hi02 L, SubA2Frame.hi12 L]
  have hF : (F D).card = 3 := by
    have h4 : ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4 := by
      simp [i3, i0, i1, i2, L, SubA2Frame.hi01 L, SubA2Frame.hi02 L, SubA2Frame.hi12 L,
        (SubA2Frame.hi03 L).symm, (SubA2Frame.hi13 L).symm, (SubA2Frame.hi23 L).symm]
    change (univ \ {i3 D, i0 D, i1 D, i2 D} : Finset I).card = 3
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hsum : ∑ i : I, csz c i = 13 := by
    have hcard : (Triples (Circumstances.M D)).card = 13 := h13.2
    simpa only [csz, cblk, card_attach, hcard] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := c) (fun _ _ => mem_univ _)).symm
  have hFset : F D = (univ \ {i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    ext i
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    tauto
  have hsp : 13 = (∑ i ∈ F D, csz c i) + (∑ i ∈ O D, csz c i) + 2 := by
    rw [hFset, ← hsum, ← show csz c (i3 D) = 2 from hc]
    exact suba2_sum_I_split L (csz c)
  have hOlo : 3 ≤ ∑ i ∈ O D, csz c i := by
    calc
      3 = ∑ _i ∈ O D, 1 := by simp [hO]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have hlow (f) (hf : f ∈ F D) : 2 ≤ csz c f :=
    (has_quad_if_two D hc hw3 hy0 hSingle hf).1
  have hex : ∃ f ∈ F D, csz c f = 2 := by
    by_contra! hn
    have hFbig : 9 ≤ ∑ i ∈ F D, csz c i := by
      calc
        9 = ∑ _i ∈ F D, 3 := by simp [hF]
        _ ≤ _ := sum_le_sum fun i hi => by have := hlow i hi; have := hn i hi; omega
    omega
  obtain ⟨f, hf, hf2⟩ := hex
  obtain ⟨Q, hQ, hQ4⟩ := (has_quad_if_two D hc hw3 hy0 hSingle hf).2 hf2
  let R := (F D).erase f
  have hR : R.card = 2 := by simp [R, hf, hF]
  have hQf : c Q = f := (mem_filter.mp hQ).2
  have h3 (g : I) (hg : g ∈ R) : 3 ≤ csz c g := by
    obtain ⟨hgf, hgF⟩ := mem_erase.mp hg
    have hh := hlow g hgF
    by_contra! hn
    have h2 : csz c g = 2 := by omega
    obtain ⟨T, hT, hT4⟩ := (has_quad_if_two D hc hw3 hy0 hSingle hgF).2 h2
    let Sq := (Triples (Circumstances.M D)).filter fun T => T.card = 4
    have hSq : Sq.card ≤ 1 := h13.1.le
    have he := card_le_one.mp hSq Q.1 (mem_filter.mpr ⟨Q.2, hQ4⟩)
      T.1 (mem_filter.mpr ⟨T.2, hT4⟩)
    have hec := congrArg c (Subtype.ext he : Q = T)
    exact hgf ((mem_filter.mp hT).2.symm.trans (hec.symm.trans hQf))
  have hRsum : 6 ≤ ∑ j ∈ R, csz c j := by
    calc
      6 = ∑ _j ∈ R, 3 := by simp [hR]
      _ ≤ _ := sum_le_sum h3
  have hsplit : (∑ j ∈ F D, csz c j) = 2 + ∑ j ∈ R, csz c j := by
    rw [← add_sum_erase _ _ hf, hf2]
  rw [hsplit] at hsp
  have hRexact (g : I) (hg : g ∈ R) : csz c g = 3 := by
    have hge := h3 g hg
    by_contra hn
    have hh := sum_lt_sum h3 ⟨g, hg, by omega⟩
    rw [sum_const, smul_eq_mul, hR] at hh
    omega
  have hOexact (o : I) (ho : o ∈ O D) : csz c o = 1 := by
    have hge : 1 ≤ csz c o := Circumstances.nonemptyColors D o
    by_contra hn
    have hh := sum_lt_sum (fun j (_ : j ∈ O D) => (show 1 ≤ csz c j from Circumstances.nonemptyColors D j))
      ⟨o, ho, by omega⟩
    rw [sum_const, smul_eq_mul, hO] at hh
    change 3 * 1 < ∑ j ∈ O D, csz c j at hh
    omega
  obtain ⟨g, j, hgj, hr⟩ := card_eq_two.mp hR
  have hg : g ∈ R := by rw [hr]; simp
  have hj : j ∈ R := by rw [hr]; simp
  exact ⟨⟨f, hf, hf2, Q, hQ4, hQf, g, j, (mem_erase.mp hg).2,
    (mem_erase.mp hj).2, hRexact g hg, hRexact j hj, hgj, hOexact⟩⟩

end C00H3SingleHighPalette
end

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
/- Two three-block colors exclude three singleton colors when two
of the singleton blocks are triples. -/

open Finset
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.balanced
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (linear large_max)
open private C00NormalizeGeometry.proper_disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

namespace C00ThreeSingletonGrid

set_option maxHeartbeats 1400000 in
theorem impossible (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (A B C : Large D) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : csz (Circumstances.c D) (Circumstances.c D A) = 1)
    (hB : csz (Circumstances.c D) (Circumstances.c D B) = 1)
    (hC : csz (Circumstances.c D) (Circumstances.c D C) = 1)
    (hA3 : A.1.card = 3) (hB3 : B.1.card = 3) : False := by
  let c := Circumstances.c D
  let G : Fin 3 ≃ ↥(cblk c g) := (equivFinOfCardEq hg3).symm
  let H : Fin 3 ≃ ↥(cblk c j) := (equivFinOfCardEq hj3).symm
  have color (f : I) (T : Large D) (hT : T ∈ cblk c f) : c T = f := (mem_filter.mp hT).2
  have different (a b : Fin 3) : (G a).1 ≠ (H b).1 := by
    intro he
    exact hgj ((color g _ (G a).2).symm.trans ((congrArg c he).trans (color j _ (H b).2)))
  let grid : C00H3TwoColorGrid.Grid V :=
    ⟨fun i => (G i).1.1, fun i => (H i).1.1,
      fun a b h => C00NormalizeGeometry.proper_disjoint D (G a).2 (G b).2 (fun he => h (G.injective (Subtype.ext he))),
      fun a b h => C00NormalizeGeometry.proper_disjoint D (H a).2 (H b).2 (fun he => h (H.injective (Subtype.ext he))),
      fun a b => linear D (different a b)⟩
  have each (f : I) (hf : csz c f = 3) (T S : Large D) (hT : T ∈ cblk c f)
      (hS : csz c (c S) = 1) : (S.1 ∩ T.1).card = 1 := by
    have hne : S ≠ T := by
      intro he
      have e : c S = f := he.symm ▸ color f T hT
      rw [e, hf] at hS
      omega
    have hle := linear D hne
    have hpos : 0 < (S.1 ∩ T.1).card := card_pos.mpr (by
      rw [inter_comm]
      exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
        hf hS hT (mem_filter.mpr ⟨mem_attach _ _,rfl⟩))
    omega
  have meets (S : Large D) (hs : csz c (c S) = 1) : C00H3TwoColorGrid.Meets grid S.1 :=
    ⟨fun i => each g hg3 (G i).1 S (G i).2 hs, fun i => each j hj3 (H i).1 S (H i).2 hs⟩
  have meetSingleton (S T : Large D) (hne : S ≠ T)
      (hs : csz c (c S) = 1) (ht : csz c (c T) = 1) : (S.1 ∩ T.1).card = 1 := by
    have hle := linear D hne
    have hpos : 0 < (S.1 ∩ T.1).card := by
      apply card_pos.mpr
      by_contra he
      exact C00DoubleIntoSingletons.merge_singletons D S T hne hs ht
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp he))
    omega
  exact C00H3TwoColorGrid.impossible grid A.1 B.1 C.1 (meets A hA) (meets B hB) (meets C hC)
    hA3 hB3 (large_max D C) (meetSingleton A B hAB hA hB)
    (meetSingleton A C hAC hA hC) (meetSingleton B C hBC hB hC)

theorem at_most_one_quad (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (hQ : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (A B C : Large D) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : csz (Circumstances.c D) (Circumstances.c D A) = 1)
    (hB : csz (Circumstances.c D) (Circumstances.c D B) = 1)
    (hC : csz (Circumstances.c D) (Circumstances.c D C) = 1) : False := by
  have sizes (T : Large D) : T.1.card = 3 ∨ T.1.card = 4 := by
    have hmin := (mem_filter.mp T.2).2
    have hmax := large_max D T
    omega
  have twoQuad (S T : Large D) (hne : S ≠ T) (hs : S.1.card = 4) (ht : T.1.card = 4) : False :=
    hne (Subtype.ext (card_le_one.mp hQ _ (mem_filter.mpr ⟨S.2,hs⟩) _
      (mem_filter.mpr ⟨T.2,ht⟩)))
  rcases sizes A with ha | ha
  · rcases sizes B with hb | hb
    · exact impossible D hgj hg3 hj3 A B C hAB hAC hBC hA hB hC ha hb
    · rcases sizes C with hc | hc
      · exact impossible D hgj hg3 hj3 A C B hAC hAB hBC.symm hA hC hB ha hc
      · exact twoQuad B C hBC hb hc
  · rcases sizes B with hb | hb
    · rcases sizes C with hc | hc
      · exact impossible D hgj hg3 hj3 B C A hBC hAB.symm hAC.symm hB hC hA hb hc
      · exact twoQuad A C hAC ha hc
    · exact twoQuad A B hAB ha hb


end C00ThreeSingletonGrid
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
open private C00NormalizeGeometry.proper_disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

namespace C00ThreeSingletonColors

private def singles (D : Circumstances) : Finset (Large D) :=
  univ.filter fun s => csz (Circumstances.c D) (Circumstances.c D s) = 1


end C00ThreeSingletonColors
end

section
/- Count colors and choose a singleton triple for the smaller-core normalization. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (large_max)
open private C00NormalizeGeometry.classUpper from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
open C00DoubleIntoSingletons (singleton_unique)
open C00ThreeSingletonColors (singles)

namespace C00OtherThreeChoice

private def m (D : Circumstances) : Nat := (Triples (Circumstances.M D)).card
private def colors (D : Circumstances) (n : Nat) : Finset I :=
  univ.filter fun i => csz (Circumstances.c D) i = n

private theorem class_bound (D : Circumstances) (hc : colorSize D = 2) (i : I) :
    csz (Circumstances.c D) i ≤ 3 := by
  by_cases hi : i = SubA2Frame.i3 (Circumstances.labels D)
  · subst i
    exact (show csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 2 from hc).le.trans (by decide)
  · exact C00NormalizeGeometry.classUpper D hi

private theorem counts (D : Circumstances) (hc : colorSize D = 2) :
    (colors D 1).card + (colors D 2).card + (colors D 3).card = 7 ∧
    (colors D 1).card + 2 * (colors D 2).card + 3 * (colors D 3).card = m D := by
  let c := Circumstances.c D
  let A := colors D 1
  let B := colors D 2
  let C := colors D 3
  have h (n : Nat) (i : I) : i ∈ colors D n ↔ csz c i = n := by simp [colors, c]
  have hu : A ∪ B ∪ C = univ := by
    ext i
    simp only [A, B, C, mem_union, h, mem_univ, iff_true]
    have h₁ := Circumstances.nonemptyColors D i
    have h₃ := class_bound D hc i
    change 1 ≤ csz c i at h₁
    change csz c i ≤ 3 at h₃
    omega
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    have h1 := (h 1 i).mp hi
    have h2 := (h 2 i).mp hj
    omega
  have hd' : Disjoint (A ∪ B) C := disjoint_left.mpr fun i hi hj => by
    have h3 := (h 3 i).mp hj
    rcases mem_union.mp hi with h1 | h2
    · have hh := (h 1 i).mp h1
      omega
    · have hh := (h 2 i).mp h2
      omega
  have hcard : A.card + B.card + C.card = 7 := by
    rw [← card_union_of_disjoint hd, ← card_union_of_disjoint hd', hu, card_univ]
    rfl
  have hcount (n : Nat) : (∑ i ∈ colors D n, csz c i) = n * (colors D n).card := by
    rw [sum_congr rfl (fun i hi => (h n i).mp hi), sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum : (∑ i : I, csz c i) = m D := by
    simpa only [csz, cblk, card_attach, m, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← hu, sum_union hd', sum_union hd] at hsum
  change ((∑ i ∈ colors D 1, csz c i) + ∑ i ∈ colors D 2, csz c i) +
      ∑ i ∈ colors D 3, csz c i = _ at hsum
  rw [hcount 1, hcount 2, hcount 3] at hsum
  exact ⟨hcard, by omega⟩

private theorem singleton_count (D : Circumstances) : (singles D).card = (colors D 1).card := by
  let c := Circumstances.c D
  have hImage : (singles D).image c = colors D 1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩
    · intro hi
      have h1 : (cblk c i).card = 1 := (mem_filter.mp hi).2
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (cblk c i).card)
      have he : c a = i := (mem_filter.mp ha).2
      have hsize : csz c (c a) = 1 := by rwa [he]
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hsize⟩, he⟩
  rw [← hImage, card_image_of_injOn]
  intro a ha b _ h
  exact (singleton_unique D a (mem_filter.mp ha).2 b h.symm).symm


end C00OtherThreeChoice
end

section
/- A thirteen-block core with a two-block distinguished color has
at most one three-block color. -/

open Finset
open scoped Classical
open private I Triples csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00ThreeSingletonColors (singles)
open C00OtherThreeChoice (colors counts singleton_count)

namespace C00H3PaletteBound

set_option maxHeartbeats 950000 in
theorem at_most_one (D : Circumstances) (hc : colorSize D = 2) (h13 : oneQuadThirteen D) :
    (colors D 3).card ≤ 1 := by
  by_contra! hMany
  obtain ⟨hColors,hBlocks⟩ := counts D hc
  change (colors D 1).card + 2 * (colors D 2).card + 3 * (colors D 3).card =
    (Triples (Circumstances.M D)).card at hBlocks
  rw [h13.2] at hBlocks
  have h2 : 0 < (colors D 2).card := card_pos.mpr
    ⟨SubA2Frame.i3 (Circumstances.labels D),mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  have hThree : 3 ≤ (singles D).card := by
    rw [singleton_count]
    omega
  obtain ⟨rows,hrows,hSize⟩ := exists_subset_card_eq hThree
  let e : Fin 3 ≃ ↥rows := (equivFinOfCardEq hSize).symm
  let S (i : Fin 3) : Large D := (e i).1
  have hS (i : Fin 3) : csz (Circumstances.c D) (Circumstances.c D (S i)) = 1 :=
    (mem_filter.mp (hrows (e i).2)).2
  have hinj : Function.Injective S := fun _ _ he => e.injective (Subtype.ext he)
  obtain ⟨pair,hpair,hPair⟩ := exists_subset_card_eq (show 2 ≤ (colors D 3).card by omega)
  obtain ⟨g,j,hgj,hEq⟩ := card_eq_two.mp hPair
  have hg : csz (Circumstances.c D) g = 3 := (mem_filter.mp (hpair (hEq.symm ▸ mem_insert_self _ _))).2
  have hj : csz (Circumstances.c D) j = 3 :=
    (mem_filter.mp (hpair (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))).2
  exact C00ThreeSingletonGrid.at_most_one_quad D hgj hg hj h13.1.le (S 0) (S 1) (S 2)
    (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he))
    (fun he => (by decide : (0 : Fin 3) ≠ 2) (hinj he))
    (fun he => (by decide : (1 : Fin 3) ≠ 2) (hinj he))
    (hS 0) (hS 1) (hS 2)

theorem distinct_three_impossible (D : Circumstances) (hc : colorSize D = 2) (h13 : oneQuadThirteen D)
    {g j : I} (hne : g ≠ j) (hg : csz (Circumstances.c D) g = 3)
    (hj : csz (Circumstances.c D) j = 3) : False :=
  hne (card_le_one.mp (at_most_one D hc h13) g (mem_filter.mpr ⟨mem_univ _,hg⟩)
    j (mem_filter.mpr ⟨mem_univ _,hj⟩))

end C00H3PaletteBound
end

section
/- The single-high full-W012 palette has two three-block colors. -/

open private Circumstances colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private wCount yCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00H3SingleHighPalette (single)

namespace C00H3SingleHighGrid

theorem impossible (D : Circumstances) (hc : colorSize D = 2) (h13 : oneQuadThirteen D)
    (hw3 : wCount D = 3) (hy0 : yCount D = 0) (hSingle : single D) : False := by
  obtain ⟨P⟩ := C00H3SingleHighPalette.palette D hc h13 hw3 hy0 hSingle
  exact C00H3PaletteBound.distinct_three_impossible D hc h13
    P.distinct_large P.large₁_three P.large₂_three

end C00H3SingleHighGrid
end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro D hc h13 _ hw hy _ hx
  exact C00H3SingleHighGrid.impossible D hc h13 hw hy hx

import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

/-! Reduce the two-high case to a degree-nine vertex in W012. -/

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
  ∀ z ∈ W D, pd (Circumstances.M D) z ≠ 9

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
      exact (hSingle z h.1 h9).elim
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
/- If W012 has no degree-nine vertex, the palette has two three-block colors. -/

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

section
/- With eight large blocks, either two disjoint pairs of blocks or a
disjoint triple of blocks extends to a proper six-coloring. -/

open Finset
open scoped Classical
open private V B Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00TwoHighProof_EightColoring

private abbrev Large (D : Circumstances) := ↑(Triples (Circumstances.M D))

end C00TwoHighProof_EightColoring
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
open C00TwoHighProof_EightColoring (Large)

namespace C00TwoHighProof_EightCliques

private theorem linear (D : Circumstances) {a b : Large D} (hne : a ≠ b) :
    (a.1 ∩ b.1).card ≤ 1 :=
  QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp a.2).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp b.2).1)
    (fun he => hne (Subtype.ext he))

private theorem large_max (D : Circumstances) (T : Large D) : T.1.card ≤ 4 :=
  QuadFrame.maxSize (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)

end C00TwoHighProof_EightCliques
end

section
/- A one-quad thirteen-block core contains the unique large triple at
each of its degree-nine vertices. -/

open Finset E19QuadTight
open private QuadFrame.budget QuadFrame.hasQuad QuadCore.subset pairDegree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V Triples PairDegree Pairs pd td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.frame Circumstances.core
  oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoHighProof_EightColoring (Large)

namespace C00TwoHighProof_TwoHighFrame

private theorem same_large (D : Circumstances) (h13 : oneQuadThirteen D) :
    Triples (Circumstances.M D) = Triples (Circumstances.L D) := by
  let M := Circumstances.M D
  let L := Circumstances.L D
  have hs : Triples M ⊆ Triples L := fun _ he =>
    mem_filter.mpr ⟨QuadCore.subset (Circumstances.core D) (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  obtain ⟨q, hq, hq4⟩ := QuadFrame.hasQuad (Circumstances.frame D)
  have hpos : 1 ≤ (L.filter fun e => e.card = 4).card :=
    card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hq4⟩⟩
  have hb : 2 * (Triples L).card + 3 * (L.filter fun e => e.card = 4).card ≤ 30 :=
    QuadFrame.budget (Circumstances.frame D)
  have hm : (Triples M).card = 13 := h13.2
  apply eq_of_subset_of_card_le hs
  change (Triples L).card ≤ (Triples M).card
  omega

theorem unique_triple (D : Circumstances) (h13 : oneQuadThirteen D)
    (v : V) (h9 : pd (Circumstances.M D) v = 9) :
    ∃ T : Large D, T.1.card = 3 ∧ v ∈ T.1 ∧
      ∀ S : Large D, v ∈ S.1 → S = T := by
  let M := Circumstances.M D
  let L := Circumstances.L D
  have he : pd M v = pairDegree M v := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hpm : pairDegree M v = 9 := he.symm.trans h9
  have hv : 8 ≤ pairDegree (Circumstances.M D) v := by
    change 8 ≤ pairDegree M v
    omega
  obtain ⟨T, hT, hvt, huniq, hall⟩ :=
    unique_large_of_high (Circumstances.frame D) (Circumstances.core D) v hv
  have hsub : (M.filter fun b => b.card = 2 ∧ v ∈ b) ⊆ L.filter fun b => b.card = 2 ∧ v ∈ b :=
    filter_subset_filter _ (QuadCore.subset (Circumstances.core D))
  have hle : pairDegree M v ≤ pairDegree L v := card_le_card hsub
  have hTm : T ∈ Triples M := (same_large D h13).symm ▸ hT
  have hTmin := (mem_filter.mp hTm).2
  have hTsum : pairDegree L v + T.card = 12 := hall
  have hT3 : T.card = 3 := by omega
  refine ⟨⟨T, hTm⟩, hT3, hvt, fun S hs => Subtype.ext (huniq S.1 ?_ hs)⟩
  have hS : S.1 ∈ Triples M := S.2
  rw [same_large D h13] at hS
  exact hS

end C00TwoHighProof_TwoHighFrame
end

section
/- The cardinalities of the intersections of three sets determine a
common labeling, with the two distinguished vertices fixed separately. -/

open Finset
open scoped Classical

namespace C00TwoHighProof_TwoHighProfiles

variable {V : Type} [Fintype V] [DecidableEq V]

private def profile (x z : V) (A B Q : Finset V) (v : V) : Fin 10 :=
  if v = x then 8 else if v = z then 9 else
    ⟨(if v ∈ A then 1 else 0) + (if v ∈ B then 2 else 0) + (if v ∈ Q then 4 else 0),
      by split <;> split <;> split <;> decide⟩

private def fiber (p : V → Fin 10) (i : Fin 10) : Finset V := univ.filter fun v => p v = i

private def amount (p : V → Fin 10) (i : Fin 10) : Nat := (fiber p i).card

private theorem fiber_mem {p : V → Fin 10} {i : Fin 10} {v : V} : v ∈ fiber p i ↔ p v = i := by
  simp [fiber]

private theorem label_equiv {p q : V → Fin 10}
    (h : ∀ i, amount p i = amount q i) : ∃ e : V ≃ V, ∀ v, q (e v) = p v := by
  let perFiber (i : Fin 10) : (fiber p i) ≃ (fiber q i) :=
    ((fiber p i).equivFinOfCardEq rfl).trans ((fiber q i).equivFinOfCardEq (h i).symm).symm
  let map (v : V) : V := (perFiber (p v) ⟨v, fiber_mem.mpr rfl⟩).1
  have hp (v : V) : q (map v) = p v := fiber_mem.mp (perFiber (p v) ⟨v, fiber_mem.mpr rfl⟩).2
  have hi : Function.Injective map := by
    intro v w he
    have hh : p v = p w := (hp v).symm.trans ((congrArg q he).trans (hp w))
    have hv : v ∈ fiber p (p w) := fiber_mem.mpr hh
    have same (i j : Fin 10) (hi : v ∈ fiber p i) (hj : v ∈ fiber p j) (e : i = j) :
        (perFiber i ⟨v, hi⟩).1 = (perFiber j ⟨v, hj⟩).1 := by
      cases e
      rfl
    have hmap : map v = (perFiber (p w) ⟨v, hv⟩).1 := same _ _ _ _ hh
    exact congrArg Subtype.val ((perFiber (p w)).injective (Subtype.ext (hmap.symm.trans he)))
  let e := Equiv.ofBijective map ((Fintype.bijective_iff_injective_and_card map).mpr ⟨hi, rfl⟩)
  exact ⟨e, hp⟩

private structure Shape (x z : V) (A B Q : Finset V) where
  distinct : x ≠ z
  excludes_x : x ∉ A ∪ B ∪ Q
  excludes_z : z ∉ A ∪ B ∪ Q

private theorem profile_facts {x z : V} {A B Q : Finset V} (h : Shape x z A B Q) (v : V) :
    (v ∈ A ↔ profile x z A B Q v ∈ ({1, 3, 5, 7} : Finset (Fin 10))) ∧
    (v ∈ B ↔ profile x z A B Q v ∈ ({2, 3, 6, 7} : Finset (Fin 10))) ∧
    (v ∈ Q ↔ profile x z A B Q v ∈ ({4, 5, 6, 7} : Finset (Fin 10))) ∧
    (v = x ↔ profile x z A B Q v = 8) ∧ (v = z ↔ profile x z A B Q v = 9) := by
  by_cases hx : v = x
  · subst v
    have hA : x ∉ A := fun hm => h.excludes_x (mem_union_left _ (mem_union_left _ hm))
    have hB : x ∉ B := fun hm => h.excludes_x (mem_union_left _ (mem_union_right _ hm))
    have hQ : x ∉ Q := fun hm => h.excludes_x (mem_union_right _ hm)
    simp [profile, hA, hB, hQ, h.distinct]
  by_cases hz : v = z
  · subst v
    have hA : z ∉ A := fun hm => h.excludes_z (mem_union_left _ (mem_union_left _ hm))
    have hB : z ∉ B := fun hm => h.excludes_z (mem_union_left _ (mem_union_right _ hm))
    have hQ : z ∉ Q := fun hm => h.excludes_z (mem_union_right _ hm)
    simp [profile, hA, hB, hQ, h.distinct.symm]
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> by_cases hQ : v ∈ Q <;>
    simp [profile, hx, hz, hA, hB, hQ]

private theorem sum_cells {p : V → Fin 10} (S : Finset V) (I : Finset (Fin 10))
    (h : ∀ v, v ∈ S ↔ p v ∈ I) : ∑ i ∈ I, amount p i = S.card := by
  symm
  rw [card_eq_sum_card_fiberwise (s := S) (t := I) (f := p) (fun v hv => (h v).mp hv)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext v
  simp only [mem_filter, fiber_mem]
  exact ⟨fun hv => hv.2, fun he => ⟨(h v).mpr (he.symm ▸ hi), he⟩⟩

private theorem profile_sums {x z : V} {A B Q : Finset V} (h : Shape x z A B Q) :
    let p := profile x z A B Q
    (amount p 1 + amount p 3 + amount p 5 + amount p 7 = A.card) ∧
    (amount p 2 + amount p 3 + amount p 6 + amount p 7 = B.card) ∧
    (amount p 4 + amount p 5 + amount p 6 + amount p 7 = Q.card) ∧
    (amount p 3 + amount p 7 = (A ∩ B).card) ∧
    (amount p 5 + amount p 7 = (A ∩ Q).card) ∧
    (amount p 6 + amount p 7 = (B ∩ Q).card) ∧
    amount p 7 = (A ∩ B ∩ Q).card ∧ amount p 8 = 1 ∧ amount p 9 = 1 := by
  let p := profile x z A B Q
  have ha (v : V) := (profile_facts h v).1
  have hb (v : V) := (profile_facts h v).2.1
  have hq (v : V) := (profile_facts h v).2.2.1
  have hab : ∀ v, v ∈ A ∩ B ↔ p v ∈ ({3, 7} : Finset (Fin 10)) := by
    intro v
    rw [mem_inter, ha, hb, ← mem_inter,
      show ({1, 3, 5, 7} : Finset (Fin 10)) ∩ {2, 3, 6, 7} = {3, 7} by decide]
  have haq : ∀ v, v ∈ A ∩ Q ↔ p v ∈ ({5, 7} : Finset (Fin 10)) := by
    intro v
    rw [mem_inter, ha, hq, ← mem_inter,
      show ({1, 3, 5, 7} : Finset (Fin 10)) ∩ {4, 5, 6, 7} = {5, 7} by decide]
  have hbq : ∀ v, v ∈ B ∩ Q ↔ p v ∈ ({6, 7} : Finset (Fin 10)) := by
    intro v
    rw [mem_inter, hb, hq, ← mem_inter,
      show ({2, 3, 6, 7} : Finset (Fin 10)) ∩ {4, 5, 6, 7} = {6, 7} by decide]
  have habq : ∀ v, v ∈ A ∩ B ∩ Q ↔ p v ∈ ({7} : Finset (Fin 10)) := by
    intro v
    rw [mem_inter, hab, hq, ← mem_inter,
      show ({3, 7} : Finset (Fin 10)) ∩ {4, 5, 6, 7} = {7} by decide]
  have hx (v : V) : v ∈ ({x} : Finset V) ↔ p v ∈ ({8} : Finset (Fin 10)) := by
    simpa only [mem_singleton] using (profile_facts h v).2.2.2.1
  have hz (v : V) : v ∈ ({z} : Finset V) ↔ p v ∈ ({9} : Finset (Fin 10)) := by
    simpa only [mem_singleton] using (profile_facts h v).2.2.2.2
  have four (f : Fin 10 → Nat) (a b c d : Fin 10) (hab : a ≠ b) (hac : a ≠ c)
      (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      ∑ i ∈ ({a, b, c, d} : Finset (Fin 10)), f i = f a + f b + f c + f d := by
    simp [sum_insert, hab, hac, had, hbc, hbd, hcd, Nat.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA : (∑ i ∈ ({1, 3, 5, 7} : Finset (Fin 10)), amount p i) = A.card := sum_cells A _ ha
    rw [four (amount p) 1 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hA
    exact hA
  · have hB : (∑ i ∈ ({2, 3, 6, 7} : Finset (Fin 10)), amount p i) = B.card := sum_cells B _ hb
    rw [four (amount p) 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hB
    exact hB
  · have hQ : (∑ i ∈ ({4, 5, 6, 7} : Finset (Fin 10)), amount p i) = Q.card := sum_cells Q _ hq
    rw [four (amount p) 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hQ
    exact hQ
  · simpa [sum_pair (by decide : (3 : Fin 10) ≠ 7)] using sum_cells (A ∩ B) _ hab
  · simpa [sum_pair (by decide : (5 : Fin 10) ≠ 7)] using sum_cells (A ∩ Q) _ haq
  · simpa [sum_pair (by decide : (6 : Fin 10) ≠ 7)] using sum_cells (B ∩ Q) _ hbq
  · simpa using sum_cells (A ∩ B ∩ Q) _ habq
  · simpa using sum_cells {x} _ hx
  · simpa using sum_cells {z} _ hz

private structure SizesMatch (A B Q A' B' Q' : Finset V) where
  a : A.card = A'.card
  b : B.card = B'.card
  q : Q.card = Q'.card
  ab : (A ∩ B).card = (A' ∩ B').card
  aq : (A ∩ Q).card = (A' ∩ Q').card
  bq : (B ∩ Q).card = (B' ∩ Q').card
  abq : (A ∩ B ∩ Q).card = (A' ∩ B' ∩ Q').card

set_option maxHeartbeats 1800000 in
theorem match_shapes {x z x' z' : V} {A B Q A' B' Q' : Finset V}
    (h : Shape x z A B Q) (h' : Shape x' z' A' B' Q') (hm : SizesMatch A B Q A' B' Q') :
    ∃ e : V ≃ V, ∀ v, profile x' z' A' B' Q' (e v) = profile x z A B Q v := by
  let p := profile x z A B Q
  let q := profile x' z' A' B' Q'
  obtain ⟨hp1, hp2, hp4, hp3, hp5, hp6, hp7, hp8, hp9⟩ := profile_sums h
  obtain ⟨hq1, hq2, hq4, hq3, hq5, hq6, hq7, hq8, hq9⟩ := profile_sums h'
  have hrest (f : V → Fin 10) :
      amount f 0 + amount f 1 + amount f 2 + amount f 3 + amount f 4 +
      amount f 5 + amount f 6 + amount f 7 + amount f 8 + amount f 9 = Fintype.card V := by
    have hh := sum_cells univ univ (fun _ => by simp : ∀ v : V, v ∈ univ ↔ f v ∈ univ)
    simpa [Fin.sum_univ_succ, add_assoc] using hh
  have hp0 := hrest p
  have hq0 := hrest q
  dsimp [p, q] at hp0 hq0
  have hA := hm.a
  have hB := hm.b
  have hQ := hm.q
  have hAB := hm.ab
  have hAQ := hm.aq
  have hBQ := hm.bq
  have hABQ := hm.abq
  apply label_equiv
  intro i
  fin_cases i <;> dsimp [p, q] <;> omega

theorem normalize_sets {x z x' z' : V} {A B Q A' B' Q' : Finset V}
    (h : Shape x z A B Q) (h' : Shape x' z' A' B' Q') (hm : SizesMatch A B Q A' B' Q') :
    ∃ e : V ≃ V, e x = x' ∧ e z = z' ∧
      A.map e.toEmbedding = A' ∧ B.map e.toEmbedding = B' ∧ Q.map e.toEmbedding = Q' := by
  obtain ⟨e, he⟩ := match_shapes h h' hm
  have ha (v : V) : v ∈ A ↔ e v ∈ A' := by
    rw [(profile_facts h v).1, (profile_facts h' (e v)).1, he]
  have hb (v : V) : v ∈ B ↔ e v ∈ B' := by
    rw [(profile_facts h v).2.1, (profile_facts h' (e v)).2.1, he]
  have hq (v : V) : v ∈ Q ↔ e v ∈ Q' := by
    rw [(profile_facts h v).2.2.1, (profile_facts h' (e v)).2.2.1, he]
  have hmap (s t : Finset V) (h : ∀ v, v ∈ s ↔ e v ∈ t) : s.map e.toEmbedding = t := by
    ext v
    rw [mem_map]
    exact ⟨fun ⟨u, hu, hv⟩ => hv ▸ (h u).mp hu,
      fun hv => ⟨e.symm v, (h (e.symm v)).mpr (by simpa using hv), e.apply_symm_apply v⟩⟩
  exact ⟨e,
    (profile_facts h' (e x)).2.2.2.1.mpr ((he x).trans ((profile_facts h x).2.2.2.1.mp rfl)),
    (profile_facts h' (e z)).2.2.2.2.mpr ((he z).trans ((profile_facts h z).2.2.2.2.mp rfl)),
    hmap A A' ha, hmap B B' hb, hmap Q Q' hq⟩

end C00TwoHighProof_TwoHighProfiles
end

section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00TwoHighProof_NormalizedCertificate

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

end C00TwoHighProof_NormalizedCertificate
end

section
/- The two vertices with just one large triple leave a ten-point
triangle decomposition problem. This checker searches that problem. -/

namespace C00TwoHighProof_TwoHighGeometryKernel

private def bits (width word : Nat) : List Nat :=
  (List.range width).filter word.testBit

private def edgeIndex (a b : Nat) : Nat :=
  a * (19 - a) / 2 + (b - a - 1)

private def edge (a b : Nat) : Nat := 1 <<< edgeIndex a b

private def fullEdges : Nat := (1 <<< 45) - 1

private def conflicts (a b : Nat) : Bool := a &&& b != 0

private def subsetBits (a b : Nat) : Bool := (a &&& b) == a

private def rowEdges (row : Nat) : Nat :=
  let pts := bits 10 row
  pts.foldl (fun acc a => (pts.filter (a < ·)).foldl (fun word b => word ||| edge a b) acc) 0

private def reserved (common : Nat) : Nat :=
  if common = 3 then 0
  else edge 0 1 ||| (if common = 0 then edge 2 3 else edge 1 2)

private def fixedRows (common quad : Nat) : List Nat :=
  if common = 3 then [3073, quad]
  else [1027, if common = 0 then 2060 else 2054, quad]

private def initialEdges (common quad : Nat) : Nat :=
  fullEdges ^^^ (reserved common ||| rowEdges quad)

private def outgoing (i : Nat) (source : Nat) : List (Nat × Nat) :=
  ((List.range' (i + 1) (9 - i)).map fun j => (edge i j, (1 <<< i) ||| (1 <<< j))).filter
    fun e => subsetBits e.1 source

private def allEdges : List (Nat × Nat) :=
  (List.range 10).flatMap fun i => (List.range' (i + 1) (9 - i)).map fun j => (i, j)

private def degreeParity (source : Nat) : Nat :=
  allEdges.foldl (fun parity (i, j) =>
    if source.testBit (edgeIndex i j) then parity ^^^ ((1 <<< i) ||| (1 <<< j)) else parity) 0

private structure Removal where
  mask : Nat
  ends : Nat
  count : Nat
  deriving Inhabited

private def getRemovals : List (Nat × Nat) → List Removal
  | [] => [⟨0, 0, 0⟩]
  | e :: es =>
    let rest := getRemovals es
    rest ++ rest.map fun r => ⟨r.mask ||| e.1, r.ends ^^^ e.2, r.count + 1⟩

private def leavesAt (source i parity left : Nat) : List Removal :=
  (getRemovals (outgoing i source)).filter fun r =>
    decide (r.count ≤ left) && ((r.ends.testBit i) == (parity.testBit i))

private structure Triangle where
  points : Nat
  edges : Nat

private def triangleBlock (a b c : Nat) : Triangle :=
  ⟨(1 <<< a) ||| (1 <<< b) ||| (1 <<< c), edge a b ||| edge a c ||| edge b c⟩

private def triangles : List Triangle :=
  (List.range 10).flatMap fun a =>
    (List.range' (a + 1) (9 - a)).flatMap fun b =>
      (List.range' (b + 1) (9 - b)).map fun c => triangleBlock a b c

private def atEdge : Array (List Triangle) :=
  ((List.range 45).map fun e => triangles.filter fun t => t.edges.testBit e).toArray

private def candidatesAt (remaining e : Nat) : List Triangle :=
  (atEdge[e]!).filter fun t => subsetBits t.edges remaining

private def bestEdge (remaining : Nat) : List Triangle :=
  match bits 45 remaining with
  | [] => []
  | e :: es =>
    es.foldl (fun best i =>
      let choices := candidatesAt remaining i
      if choices.length < best.length then choices else best) (candidatesAt remaining e)

private def updateColor (covers : Array Nat) (c row : Nat) : Array Nat :=
  covers.set! c (covers[c]! ||| row)

private def usedColors (covers : Array Nat) (row : Nat) : Nat :=
  (List.range 6).foldl (fun acc i => if conflicts covers[i]! row then acc ||| (1 <<< i) else acc) 0

private def orderedRows (covers : Array Nat) (rows : List Nat) : List (Nat × Nat) :=
  rows.map (fun r => (r, usedColors covers r))

private def hardest (rows : List (Nat × Nat)) : Nat × Nat :=
  match rows with
  | [] => (0, 0)
  | first :: rest =>
    rest.foldl (fun best row =>
      if (bits 6 best.2).length < (bits 6 row.2).length then row else best) first

private def color (covers : Array Nat) (maxColor : Nat) : Nat → List Nat → Option (List (Nat × Nat))
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, first :: rest =>
    let best := hardest (orderedRows covers (first :: rest))
    (List.range (min 6 (maxColor + 1))).findSome? fun i =>
      if best.2.testBit i then none else
        (color (updateColor covers i best.1) (max maxColor (i + 1)) fuel
          ((first :: rest).erase best.1)).map ((best.1, i) :: ·)

private def validEntry (p q : Nat × Nat) : Bool :=
  p.2 != q.2 || !conflicts p.1 q.1

private def checkPaint (rows : List Nat) (entries : List (Nat × Nat)) : Bool :=
  (rows.all fun row => entries.any fun p => p.1 == row && decide (p.2 < 6)) &&
    decide (entries.Pairwise (fun p q => validEntry p q = true))

private def hasColor (rows : List Nat) : Bool :=
  match color #[0, 0, 0, 0, 0, 0] 0 13 rows with
  | none => false
  | some entries => checkPaint rows entries

private def checkTriangles : Nat → Nat → List Nat → Bool
  | 0, remaining, rows => remaining != 0 || hasColor rows
  | fuel + 1, remaining, rows =>
    if remaining = 0 then true else
      (bestEdge remaining).all fun t => checkTriangles fuel (remaining ^^^ t.edges) (t.points :: rows)

private def checkLeave (rows : List Nat) (triangleCount source : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, left, parity, mask =>
    if left = 0 && parity = 0 then checkTriangles triangleCount (source ^^^ mask) rows else true
  | fuel + 1, i, left, parity, mask =>
    (leavesAt source i parity left).all fun r =>
      checkLeave rows triangleCount source fuel (i + 1) (left - r.count) (parity ^^^ r.ends) (mask ||| r.mask)

private def checkFirst (common quad : Nat) (r : Removal) : Bool :=
  let source := initialEdges common quad
  let rows := fixedRows common quad
  let left := if common = 3 then 6 else 7
  checkLeave rows (13 - rows.length) source 9 1 (left - r.count)
    (degreeParity source ^^^ r.ends) r.mask

private def checkWindow (common quad start count : Nat) : Bool :=
  let source := initialEdges common quad
  let left := if common = 3 then 6 else 7
  let options := leavesAt source 0 (degreeParity source) left
  (List.range' start count).all fun i =>
    if i < options.length then checkFirst common quad options[i]! else true

theorem appendWindows {common quad start a b : Nat}
    (ha : checkWindow common quad start a = true)
    (hb : checkWindow common quad (start + a) b = true) :
    checkWindow common quad start (a + b) = true := by
  unfold checkWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]


theorem color_sound {rows : List Nat} (h : hasColor rows = true) :
    ∃ entries : List (Nat × Nat),
      (∀ row ∈ rows, ∃ p ∈ entries, p.1 = row ∧ p.2 < 6) ∧
      entries.Pairwise (fun p q => validEntry p q = true) := by
  unfold hasColor at h
  split at h
  · contradiction
  · rename_i entries _
    simp only [checkPaint, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    refine ⟨entries, ?_, h.2⟩
    intro row hrow
    obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 row hrow)
    simp only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at hh
    exact ⟨p, hp, hh.1, hh.2⟩

end C00TwoHighProof_TwoHighGeometryKernel
end

section
/- Canonical representatives of the two triples and the quad. -/

open Finset C00TwoHighProof_TwoHighProfiles

namespace C00TwoHighProof_TwoHighShapes

private def points (word : Nat) : Finset (Fin 12) := univ.filter fun v => word.testBit v.val

private def first (common : Nat) : Finset (Fin 12) := points (if common = 3 then 1 else 3)

private def second (common : Nat) : Finset (Fin 12) :=
  points (if common = 3 then 0 else if common = 0 then 12 else 6)

private def templates : List (Nat × Nat) :=
  [(0, 240), (0, 116), (0, 113), (0, 53),
    (1, 120), (1, 57), (1, 60), (1, 29), (1, 58),
    (3, 30), (3, 15)]

private def matchesProfile (a b ab aq bq abq : Nat) (layout : Nat × Nat) : Bool :=
  let A := first layout.1
  let B := second layout.1
  let Q := points layout.2
  decide (A.card = a ∧ B.card = b ∧ Q.card = 4 ∧
    (A ∩ B).card = ab ∧ (A ∩ Q).card = aq ∧ (B ∩ Q).card = bq ∧ (A ∩ B ∩ Q).card = abq)

private theorem shared_covered :
    ∀ aq : Fin 2, templates.any (matchesProfile 1 0 0 aq.val 0 0) = true := by decide +kernel

private theorem distinct_covered :
    ∀ ab aq bq abq : Fin 2,
      abq.val ≤ ab.val → abq.val ≤ aq.val → abq.val ≤ bq.val →
      templates.any (matchesProfile 2 2 ab.val aq.val bq.val abq.val) = true := by decide +kernel

theorem standard_shape {A B Q : Finset (Fin 12)} (hq : Q.card = 4)
    (hcases : (A.card = 1 ∧ B = ∅) ∨ (A.card = 2 ∧ B.card = 2))
    (hab : (A ∩ B).card ≤ 1) (haq : (A ∩ Q).card ≤ 1) (hbq : (B ∩ Q).card ≤ 1) :
    ∃ ty ∈ templates, SizesMatch A B Q (first ty.1) (second ty.1) (points ty.2) := by
  let ab := (A ∩ B).card
  let aq := (A ∩ Q).card
  let bq := (B ∩ Q).card
  let abq := (A ∩ B ∩ Q).card
  have leAB : abq ≤ ab := card_le_card inter_subset_left
  have leAQ : abq ≤ aq := card_le_card (by
    intro v hv
    have hh := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_inter.mp hh.1).1, hh.2⟩)
  have leBQ : abq ≤ bq := card_le_card (by
    intro v hv
    have hh := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_inter.mp hh.1).2, hh.2⟩)
  have hx : templates.any (matchesProfile A.card B.card ab aq bq abq) = true := by
    rcases hcases with ⟨hA, rfl⟩ | ⟨hA, hB⟩
    · simpa only [hA, card_empty, ab, bq, abq, inter_empty, empty_inter] using
        shared_covered ⟨aq, Nat.lt_succ_of_le haq⟩
    · rw [hA, hB]
      exact distinct_covered ⟨ab, Nat.lt_succ_of_le hab⟩ ⟨aq, Nat.lt_succ_of_le haq⟩
        ⟨bq, Nat.lt_succ_of_le hbq⟩ ⟨abq, Nat.lt_succ_of_le (leAB.trans hab)⟩ leAB leAQ leBQ
  obtain ⟨ty, ht, hmatch⟩ := List.any_eq_true.mp hx
  have hh := of_decide_eq_true hmatch
  exact ⟨ty, ht, ⟨hh.1.symm, hh.2.1.symm, hq.trans hh.2.2.1.symm,
    hh.2.2.2.1.symm, hh.2.2.2.2.1.symm, hh.2.2.2.2.2.1.symm, hh.2.2.2.2.2.2.symm⟩⟩

private theorem canonical_shape_checked :
    templates.all (fun ty => decide ((10 : Fin 12) ∉ first ty.1 ∪ second ty.1 ∪ points ty.2 ∧
      (11 : Fin 12) ∉ first ty.1 ∪ second ty.1 ∪ points ty.2)) = true := by decide +kernel

theorem canonical_shape {ty : Nat × Nat} (ht : ty ∈ templates) :
    Shape (10 : Fin 12) 11 (first ty.1) (second ty.1) (points ty.2) := by
  have hs := of_decide_eq_true (List.all_eq_true.mp canonical_shape_checked ty ht)
  exact ⟨by decide, hs.1, hs.2⟩

end C00TwoHighProof_TwoHighShapes
end

section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00TwoHighProof_NormalizedCertificate
open C00TwoHighProof_NormalizedCertificate (block edge_test fold_vertices_test)

namespace C00TwoHighProof_MaskBridge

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

end C00TwoHighProof_MaskBridge
end

section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00TwoHighProof_NormalizedCertificate C00TwoHighProof_MaskBridge
open C00TwoHighProof_NormalizedCertificate (block)

namespace C00TwoHighProof_EncodedFamily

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

end C00TwoHighProof_EncodedFamily
end

section
/- A checked assignment to the numeric rows gives a proper six-coloring. -/

open Finset C00TwoHighProof_EncodedFamily C00TwoHighProof_NormalizedCertificate
open scoped Classical
open private V Triples Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoHighProof_EightColoring (Large)
open C00TwoHighProof_NormalizedCertificate (block fold_vertices_test)
open C00TwoHighProof_TwoHighGeometryKernel (hasColor validEntry conflicts)

namespace C00TwoHighProof_TwoHighGeometryDecode

private noncomputable def mask (l : V ↪ Fin 12) {D : Circumstances} (T : Large D) : Nat :=
  (block (enumerate l T.1)).vertices

private theorem mask_bit (l : V ↪ Fin 12) {D : Circumstances} (T : Large D) (v : V) :
    (mask l T).testBit (l v).val = true ↔ v ∈ T.1 := by
  have h : (l v).val ∈ enumerate l T.1 ↔ v ∈ T.1 := by
    rw [enumerate_encodes]
    exact ⟨fun ⟨u, hu, he⟩ => l.injective (Fin.ext he) ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
  simp [mask, block, fold_vertices_test, h]

private theorem compatible_entries {entries : List (Nat × Nat)}
    (h : entries.Pairwise (fun p q => validEntry p q = true))
    {p q : Nat × Nat} (hp : p ∈ entries) (hq : q ∈ entries) (hne : p ≠ q) :
    validEntry p q = true := by
  induction entries with
  | nil => simp at hp
  | cons a tail ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hpa | hp
    · subst p
      exact hh _ ((List.mem_cons.mp hq).resolve_left (fun he => hne he.symm))
    · rcases List.mem_cons.mp hq with hqa | hq
      · subst q
        by_cases he : a.2 = p.2
        · simpa [validEntry, conflicts, he, Nat.and_comm] using hh p hp
        · simp [validEntry, Ne.symm he]
      · exact ih ht hp hq

theorem contradiction (D : Circumstances) (l : V ↪ Fin 12) (rows : List Nat)
    (hrows : ∀ T : Large D, mask l T ∈ rows) (hcolor : hasColor rows = true) : False := by
  obtain ⟨entries, hmem, hpair⟩ := C00TwoHighProof_TwoHighGeometryKernel.color_sound hcolor
  let entry (T : Large D) := Classical.choose (hmem _ (hrows T))
  have hp (T : Large D) : entry T ∈ entries ∧ (entry T).1 = mask l T ∧ (entry T).2 < 6 :=
    Classical.choose_spec (hmem _ (hrows T))
  let c (T : Large D) : Fin 6 := ⟨(entry T).2, (hp T).2.2⟩
  apply Circumstances.noSix D
  refine ⟨c, ?_⟩
  intro A B hne hmeet hcol
  have hneq : entry A ≠ entry B := by
    intro he
    have hsame : mask l A = mask l B := (hp A).2.1.symm.trans ((congrArg Prod.fst he).trans (hp B).2.1)
    apply hne
    apply Subtype.ext
    ext v
    rw [← mask_bit l A v, ← mask_bit l B v, hsame]
  have hh := compatible_entries hpair (hp A).1 (hp B).1 hneq
  have hcolValue : (entry A).2 = (entry B).2 := congrArg Fin.val hcol
  have hm : mask l A &&& mask l B = 0 := by
    simpa [validEntry, conflicts, hcolValue, (hp A).2.1, (hp B).2.1] using hh
  obtain ⟨v, hv⟩ := hmeet
  have ha := (mask_bit l A v).mpr (mem_inter.mp hv).1
  have hb := (mask_bit l B v).mpr (mem_inter.mp hv).2
  have hbit := congrArg (fun n : Nat => n.testBit (l v).val) hm
  simp [Nat.testBit_and, ha, hb] at hbit

end C00TwoHighProof_TwoHighGeometryDecode
end

section
/- Normalize the unique large triples of two pair-degree-nine vertices. -/

open Finset C00TwoHighProof_TwoHighProfiles C00TwoHighProof_TwoHighShapes C00TwoHighProof_EncodedFamily C00TwoHighProof_NormalizedCertificate
open scoped Classical
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples pd
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.core Circumstances.frame
  oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoHighProof_EightColoring (Large)
open C00TwoHighProof_EightCliques (linear large_max)
open C00TwoHighProof_NormalizedCertificate (block fold_vertices_test)
open C00TwoHighProof_TwoHighGeometryKernel (fixedRows)

namespace C00TwoHighProof_TwoHighNormalize

variable {D : Circumstances}

private structure Normalized (D : Circumstances) (x z : V) where
  label : V ≃ V
  first_high : label x = 10
  second_high : label z = 11
  ty : Nat × Nat
  template : ty ∈ templates
  U : Large D
  T : Large D
  Q : Large D
  Q_card : Q.1.card = 4
  U_card : U.1.card = 3
  T_card : T.1.card = 3
  x_in : x ∈ U.1
  z_in : z ∈ T.1
  U_only : ∀ S : Large D, x ∈ S.1 → S = U
  T_only : ∀ S : Large D, z ∈ S.1 → S = T
  Q_only : ∀ S : Large D, S.1.card = 4 → S = Q
  same_triple : U = T ↔ ty.1 = 3
  U_label : U.1.map label.toEmbedding = points (if ty.1 = 3 then 3073 else 1027)
  T_label : T.1.map label.toEmbedding = points (if ty.1 = 3 then 3073 else if ty.1 = 0 then 2060 else 2054)
  Q_label : Q.1.map label.toEmbedding = points ty.2

private theorem fixed_inserts :
    templates.all (fun ty =>
      if ty.1 = 3 then decide (insert (10 : V) (insert 11 (first ty.1)) = points 3073)
      else decide (insert (10 : V) (first ty.1) = points 1027 ∧
        insert (11 : V) (second ty.1) = points (if ty.1 = 0 then 2060 else 2054))) = true := by
  decide +kernel

private theorem first_card_shape :
    templates.all (fun ty => decide ((first ty.1).card = if ty.1 = 3 then 1 else 2)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem normalize (D : Circumstances) (h13 : oneQuadThirteen D)
    {x z : V} (hxz : x ≠ z) (hx : pd (Circumstances.M D) x = 9)
    (hz : pd (Circumstances.M D) z = 9) : Nonempty (Normalized D x z) := by
  obtain ⟨U, hu3, xu, hu⟩ := C00TwoHighProof_TwoHighFrame.unique_triple D h13 x hx
  obtain ⟨T, ht3, zt, ht⟩ := C00TwoHighProof_TwoHighFrame.unique_triple D h13 z hz
  let S := (Triples (Circumstances.M D)).filter fun b => b.card = 4
  obtain ⟨q, hq⟩ := card_eq_one.mp (show S.card = 1 from h13.1)
  have hqm : q ∈ S := hq.symm ▸ mem_singleton_self _
  let Q : Large D := ⟨q, (mem_filter.mp hqm).1⟩
  have hq4 : Q.1.card = 4 := (mem_filter.mp hqm).2
  have hQonly (S' : Large D) (hs4 : S'.1.card = 4) : S' = Q := by
    apply Subtype.ext
    exact mem_singleton.mp (hq ▸ (show S'.1 ∈ S from mem_filter.mpr ⟨S'.2, hs4⟩))
  have hxQ : x ∉ Q.1 := fun h => by
    have he := congrArg (fun T : Large D => T.1.card) (hu Q h)
    omega
  have hzQ : z ∉ Q.1 := fun h => by
    have he := congrArg (fun T : Large D => T.1.card) (ht Q h)
    omega
  let A := (U.1.erase x).erase z
  let B := if U = T then ∅ else T.1.erase z
  have hAQ : (A ∩ Q.1).card ≤ 1 := by
    have hne : U ≠ Q := fun h => by rw [h] at hu3; omega
    exact (card_le_card (inter_subset_inter (erase_subset _ _ |>.trans (erase_subset _ _)) Subset.rfl)).trans (linear D hne)
  by_cases hsame : U = T
  · have hA : A.card = 1 := by
      have zu : z ∈ U.1 := hsame.symm ▸ zt
      rw [show A = (U.1.erase x).erase z by rfl, card_erase_of_mem (mem_erase.mpr ⟨hxz.symm, zu⟩),
        card_erase_of_mem xu, hu3]
    have hB : B = ∅ := by simp [B, hsame]
    obtain ⟨ty, hty, hSizes⟩ := standard_shape hq4 (Or.inl ⟨hA, hB⟩)
      (by simp [hB]) hAQ (by simp [hB])
    have hty3 : ty.1 = 3 := by
      have hd := of_decide_eq_true (List.all_eq_true.mp first_card_shape ty hty)
      have he := hSizes.a
      rw [hA, hd] at he
      by_contra hn
      simp [hn] at he
    let shape : Shape x z A B Q.1 := ⟨hxz, by simp [A, hB, hxz, hxQ], by simp [A, hB, hzQ]⟩
    obtain ⟨e, hex, hez, hea, heb, heq⟩ :=
      normalize_sets shape (canonical_shape hty) hSizes
    have hU : U.1 = insert x (insert z A) := by
      rw [show A = (U.1.erase x).erase z by rfl,
        insert_erase (mem_erase.mpr ⟨hxz.symm, hsame.symm ▸ zt⟩), insert_erase xu]
    have hf := List.all_eq_true.mp fixed_inserts ty hty
    rw [if_pos hty3] at hf
    have hU' : U.1.map e.toEmbedding = points 3073 := by
      rw [hU, map_insert, map_insert, hea, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, hex, hez]
      exact of_decide_eq_true hf
    have hT' : T.1.map e.toEmbedding = points 3073 := hsame ▸ hU'
    exact ⟨⟨e, hex, hez, ty, hty, U, T, Q, hq4, hu3, ht3, xu, zt, hu, ht, hQonly,
      ⟨fun _ => hty3, fun _ => hsame⟩,
      by simpa [hty3] using hU', by simpa [hty3] using hT', heq⟩⟩
  · have hxT : x ∉ T.1 := fun h => hsame (hu T h).symm
    have hzU : z ∉ U.1 := fun h => hsame (ht U h)
    have hAeq : A = U.1.erase x := erase_eq_of_notMem fun h => hzU (mem_erase.mp h).2
    have hBeq : B = T.1.erase z := if_neg hsame
    have hA : A.card = 2 := by rw [hAeq, card_erase_of_mem xu, hu3]
    have hB : B.card = 2 := by rw [hBeq, card_erase_of_mem zt, ht3]
    have hAB : (A ∩ B).card ≤ 1 := by
      rw [hAeq, hBeq]
      exact (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans (linear D hsame)
    have hBQ : (B ∩ Q.1).card ≤ 1 := by
      have hne : T ≠ Q := fun h => by rw [h] at ht3; omega
      rw [hBeq]
      exact (card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)).trans (linear D hne)
    obtain ⟨ty, hty, hSizes⟩ := standard_shape hq4 (Or.inr ⟨hA, hB⟩) hAB hAQ hBQ
    have hty3 : ty.1 ≠ 3 := by
      have hd := of_decide_eq_true (List.all_eq_true.mp first_card_shape ty hty)
      have he := hSizes.a
      rw [hA, hd] at he
      intro he'
      simp [he'] at he
    let shape : Shape x z A B Q.1 := ⟨hxz, by simp [hAeq, hBeq, hxT, hxQ],
      by simp [hAeq, hBeq, hzU, hzQ]⟩
    obtain ⟨e, hex, hez, hea, heb, heq⟩ :=
      normalize_sets shape (canonical_shape hty) hSizes
    have hf := List.all_eq_true.mp fixed_inserts ty hty
    rw [if_neg hty3] at hf
    have hpair := of_decide_eq_true hf
    refine ⟨⟨e, hex, hez, ty, hty, U, T, Q, hq4, hu3, ht3, xu, zt, hu, ht, hQonly,
      ⟨fun h => (hsame h).elim, fun h => (hty3 h).elim⟩, ?_, ?_, heq⟩⟩
    · rw [← insert_erase xu, ← hAeq, map_insert, hea, Equiv.toEmbedding_apply, hex, if_neg hty3]
      exact hpair.1
    · rw [← insert_erase zt, ← hBeq, map_insert, heb, Equiv.toEmbedding_apply, hez, if_neg hty3]
      exact hpair.2

end C00TwoHighProof_TwoHighNormalize
end

section
/- The triangle checker includes every decomposition of the available pairs. -/

open C00TwoHighProof_TwoHighGeometryKernel (Triangle)
open C00TwoHighProof_TwoHighGeometryKernel (triangles bits subsetBits atEdge candidatesAt bestEdge checkTriangles hasColor)

namespace C00TwoHighProof_TwoHighTriangleComplete

private def edges : List Triangle → Nat
  | [] => 0
  | t :: rest => t.edges ||| edges rest

private theorem has_bit (items : List Triangle) (i : Nat) :
    (edges items).testBit i = true ↔ ∃ t ∈ items, t.edges.testBit i = true := by
  induction items with
  | nil => simp [edges]
  | cons t rest ih =>
    simp only [edges, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    grind

private theorem perm_edges {items other : List Triangle} (h : items.Perm other) :
    edges items = edges other := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hp : (edges items).testBit i = true ↔ (edges other).testBit i = true := by
    rw [has_bit, has_bit]
    simp only [h.mem_iff]
  cases ha : (edges items).testBit i <;> cases hb : (edges other).testBit i <;> simp_all

private theorem triangle_edge_range :
    triangles.all (fun t => decide (t.edges < 2 ^ 45 ∧ t.edges ≠ 0)) = true := by decide +kernel

private theorem triangle_bounds {t : Triangle} (ht : t ∈ triangles) :
    t.edges < 2 ^ 45 ∧ t.edges ≠ 0 :=
  of_decide_eq_true (List.all_eq_true.mp triangle_edge_range _ ht)

private theorem all_edges_bound {items : List Triangle} (h : items ⊆ triangles) :
    edges items < 2 ^ 45 := by
  induction items with
  | nil => decide
  | cons t rest ih =>
    exact Nat.or_lt_two_pow (triangle_bounds (h (List.mem_cons_self ..))).1
      (ih (fun _ hr => h (List.mem_cons_of_mem _ hr)))

private theorem union_subset {items : List Triangle} {t : Triangle} (ht : t ∈ items) :
    subsetBits t.edges (edges items) = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases he : t.edges.testBit i
  · rfl
  · have hs := (has_bit items i).mpr ⟨t, ht, he⟩
    simp [hs]

private theorem xor_remove {t : Triangle} {items : List Triangle}
    (h : ∀ s ∈ items, t.edges &&& s.edges = 0) :
    edges (t :: items) ^^^ t.edges = edges items := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [edges, Nat.testBit_xor, Nat.testBit_or]
  cases ht : t.edges.testBit i
  · simp
  · have hi : (edges items).testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨s, hs, hbit⟩ := (has_bit items i).mp he
      have hs' := congrArg (fun n : Nat => n.testBit i) (h s hs)
      simp [Nat.testBit_and, ht, hbit] at hs'
    simp [hi]

private theorem candidate (remaining i : Nat) {t : Triangle}
    (hi : i < 45) (ht : t ∈ triangles) (hbit : t.edges.testBit i = true)
    (hsub : subsetBits t.edges remaining = true) :
    t ∈ candidatesAt remaining i := by
  unfold candidatesAt atEdge
  have hb : i < ((List.range 45).map fun e => triangles.filter fun s => s.edges.testBit e).toArray.size := by
    simpa using hi
  rw [getElem!_pos ((List.range 45).map fun e => triangles.filter fun s => s.edges.testBit e).toArray i hb]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht, hbit⟩, hsub⟩

private theorem best_source {remaining : Nat}
    (hpos : remaining ≠ 0) (hbound : remaining < 2 ^ 45) :
    ∃ i < 45, remaining.testBit i = true ∧ bestEdge remaining = candidatesAt remaining i := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hpos
  have hb : i < 45 := by
    by_contra! hn
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (hbound.trans_le (Nat.pow_le_pow_right (by decide) hn))).symm.trans hi)
  have hm : i ∈ bits 45 remaining := List.mem_filter.mpr ⟨List.mem_range.mpr hb, hi⟩
  unfold bestEdge
  split
  next he =>
    rw [he] at hm
    simp at hm
  next first rest he =>
    have hfold (tail : List Nat) (current : Nat)
        (hc : current ∈ bits 45 remaining) (ht : tail ⊆ bits 45 remaining) :
        ∃ j ∈ bits 45 remaining,
          tail.foldl (fun best k =>
            if (candidatesAt remaining k).length < best.length then candidatesAt remaining k else best)
            (candidatesAt remaining current) = candidatesAt remaining j := by
      induction tail generalizing current with
      | nil => exact ⟨current, hc, rfl⟩
      | cons i is ih =>
        rw [List.foldl_cons]
        have hs : is ⊆ bits 45 remaining := fun _ hm => ht (List.mem_cons_of_mem _ hm)
        split
        · exact ih i (ht (List.mem_cons_self ..)) hs
        · exact ih current hc hs
    obtain ⟨j, hj, heq⟩ := hfold rest first (by rw [he]; simp) (by rw [he]; exact fun _ hw => List.mem_cons_of_mem _ hw)
    exact ⟨j, List.mem_range.mp (List.mem_filter.mp hj).1, (List.mem_filter.mp hj).2, heq⟩

set_option maxHeartbeats 1700000 in
theorem complete (fuel : Nat) {remaining : Nat} {items : List Triangle} {fixed : List Nat}
    (hh : checkTriangles fuel remaining fixed = true) (hn : items.length = fuel)
    (hr : remaining = edges items) (hm : items ⊆ triangles)
    (hd : items.Pairwise fun a b => a.edges &&& b.edges = 0) :
    ∃ colored : List Nat, colored.Perm (items.map Triangle.points ++ fixed) ∧ hasColor colored = true := by
  induction fuel generalizing remaining items fixed with
  | zero =>
    have hn' : items = [] := List.length_eq_zero_iff.mp hn
    subst items
    subst remaining
    exact ⟨fixed, List.Perm.refl _, by simpa [checkTriangles, edges] using hh⟩
  | succ fuel ih =>
    have hne : remaining ≠ 0 := by
      cases items with
      | nil => simp at hn
      | cons t rest =>
        rw [hr, edges]
        exact fun he => (triangle_bounds (hm (List.mem_cons_self ..))).2 (Nat.or_eq_zero_iff.mp he).1
    obtain ⟨i, hi, hbit, hBest⟩ := best_source hne (hr.symm ▸ all_edges_bound hm)
    obtain ⟨t, ht, hb⟩ := (has_bit items i).mp (hr ▸ hbit)
    have hCand : t ∈ bestEdge remaining := hBest.symm ▸ candidate remaining i hi (hm ht) hb (hr.symm ▸ union_subset ht)
    unfold checkTriangles at hh
    rw [if_neg hne] at hh
    have htCheck := List.all_eq_true.mp hh t hCand
    obtain ⟨pre, post, he⟩ := List.append_of_mem ht
    let rest := pre ++ post
    have hperm : items.Perm (t :: rest) := he.symm ▸ List.perm_middle
    have hNext := (List.pairwise_cons.mp ((hperm.pairwise_iff (by
      intro a b hab
      simpa [Nat.and_comm] using hab)).mp hd))
    have hRest : rest ⊆ triangles := fun _ hIn =>
      hm (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hIn))
    have hlen : rest.length = fuel := by
      have hx := hperm.length_eq
      simp only [List.length_cons] at hx
      omega
    have hxor : remaining ^^^ t.edges = edges rest := by
      rw [hr, perm_edges hperm]
      exact xor_remove hNext.1
    obtain ⟨colored, hColorPerm, hColor⟩ := ih htCheck hlen hxor hRest hNext.2
    refine ⟨colored, hColorPerm.trans (List.perm_middle.trans ?_), hColor⟩
    exact (hperm.symm.map Triangle.points).append_right fixed

end C00TwoHighProof_TwoHighTriangleComplete
end

section
/- The leave checker includes every choice whose edge counts and parities
agree with a triangle decomposition. -/

open C00TwoHighProof_TwoHighGeometryKernel (Removal)
open C00TwoHighProof_TwoHighGeometryKernel (outgoing getRemovals leavesAt checkLeave checkFirst checkTriangles fixedRows initialEdges degreeParity)

namespace C00TwoHighProof_TwoHighLeaveComplete

private def count (rs : List Removal) : Nat := (rs.map Removal.count).sum

private def ends : List Removal → Nat
  | [] => 0
  | r :: rs => r.ends ^^^ ends rs

private def mask : List Removal → Nat
  | [] => 0
  | r :: rs => r.mask ||| mask rs

private theorem ends_test_false {rs : List Removal} {v : Nat}
    (h : ∀ r ∈ rs, r.ends.testBit v = false) : (ends rs).testBit v = false := by
  induction rs with
  | nil => simp [ends]
  | cons r rs ih =>
    simp [ends, h r (List.mem_cons_self ..), ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

private inductive Plan (source : Nat) : Nat → List Removal → Prop
  | nil (i : Nat) : Plan source i []
  | cons {i : Nat} {r : Removal} {rest : List Removal}
      (selection : r ∈ getRemovals (outgoing i source))
      (future : ∀ s ∈ rest, s.ends.testBit i = false)
      (tail : Plan source (i + 1) rest) : Plan source i (r :: rest)

private theorem mem_choices {source i : Nat} {r : Removal} {rest : List Removal}
    (hsel : r ∈ getRemovals (outgoing i source)) (hfuture : ∀ s ∈ rest, s.ends.testBit i = false) :
    r ∈ leavesAt source i (ends (r :: rest)) (count (r :: rest)) := by
  apply List.mem_filter.mpr
  refine ⟨hsel, ?_⟩
  simp [count, ends, ends_test_false hfuture]

private theorem replay {source n i : Nat} {rs : List Removal} {fixed : List Nat} {used : Nat}
    (hplan : Plan source i rs) (h : checkLeave fixed n source rs.length i (count rs) (ends rs) used = true) :
    checkTriangles n (source ^^^ (used ||| mask rs)) fixed = true := by
  induction hplan generalizing used with
  | nil i => simpa [count, ends, mask, checkLeave] using h
  | @cons i r rest hsel hfuture htail ih =>
    unfold checkLeave at h
    have hp := List.all_eq_true.mp h r (mem_choices hsel hfuture)
    have hc : count (r :: rest) - r.count = count rest := by simp [count]
    have he : ends (r :: rest) ^^^ r.ends = ends rest := by
      simp only [ends, Nat.xor_comm r.ends (ends rest), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hc, he] at hp
    simpa only [mask, Nat.or_assoc] using ih hp

theorem checked_geometry {common quad limit : Nat} {r : Removal} {rest : List Removal}
    (hcheck : C00TwoHighProof_TwoHighGeometryKernel.checkWindow common quad 0 limit = true)
    (hcount : count (r :: rest) = if common = 3 then 6 else 7)
    (hparity : ends (r :: rest) = degreeParity (initialEdges common quad))
    (hRest : rest.length = 9)
    (hplan : Plan (initialEdges common quad) 0 (r :: rest))
    (hlimit : (leavesAt (initialEdges common quad) 0 (degreeParity (initialEdges common quad))
      (if common = 3 then 6 else 7)).length ≤ limit) :
    checkTriangles (13 - (fixedRows common quad).length)
      (initialEdges common quad ^^^ mask (r :: rest)) (fixedRows common quad) = true := by
  cases hplan with
  | cons hsel hfuture htail =>
    have hr := mem_choices hsel hfuture
    rw [hcount, hparity] at hr
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
    have hiRange : i ∈ List.range' 0 limit :=
      List.mem_range'.mpr ⟨i, hi.trans_le hlimit, by simp⟩
    have hh := List.all_eq_true.mp hcheck i hiRange
    let choices := leavesAt (initialEdges common quad) 0 (degreeParity (initialEdges common quad))
      (if common = 3 then 6 else 7)
    change (if i < choices.length then checkFirst common quad (getElem! choices i) else true) = true at hh
    rw [if_pos hi, getElem!_pos choices i hi, he] at hh
    change checkLeave (fixedRows common quad) _ (initialEdges common quad) 9 1
      ((if common = 3 then 6 else 7) - r.count)
      (degreeParity (initialEdges common quad) ^^^ r.ends) r.mask = true at hh
    have hn : (if common = 3 then 6 else 7) - r.count = count rest := by
      rw [← hcount]
      simp [count]
    have hp : degreeParity (initialEdges common quad) ^^^ r.ends = ends rest := by
      rw [← hparity]
      simp only [ends, Nat.xor_comm r.ends (ends rest), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hn, hp, ← hRest] at hh
    exact replay htail hh

end C00TwoHighProof_TwoHighLeaveComplete
end

section
/- The leave parity is exactly the parity of the available edge set,
because every triangle contributes even degree at every vertex. -/

open C00TwoHighProof_TwoHighGeometryKernel (Triangle)
open C00TwoHighProof_TwoHighGeometryKernel (triangles allEdges edgeIndex edge degreeParity subsetBits)
open C00TwoHighProof_TwoHighTriangleComplete (edges)

namespace C00TwoHighProof_TwoHighParity

private def contribution (source : Nat) (e : Nat × Nat) : Nat :=
  if source.testBit (edgeIndex e.1 e.2) then (1 <<< e.1) ||| (1 <<< e.2) else 0

private def parity (source : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: tail => contribution source e ^^^ parity source tail

private theorem xor_left_swap (a b c : Nat) :
    a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

private theorem degreeParity_eq (source : Nat) : degreeParity source = parity source allEdges := by
  have hf (items : List (Nat × Nat)) (base : Nat) :
      items.foldl (fun acc (i, j) =>
        if source.testBit (edgeIndex i j) then acc ^^^ ((1 <<< i) ||| (1 <<< j)) else acc) base =
        base ^^^ parity source items := by
    induction items generalizing base with
    | nil => simp [parity]
    | cons a tail ih =>
      rcases a with ⟨i, j⟩
      simp only [List.foldl_cons, ih, parity, contribution]
      split <;> simp_all [Nat.xor_assoc]
  simpa only [degreeParity, Nat.zero_xor] using hf allEdges 0

private theorem contribution_xor (a b : Nat) (e : Nat × Nat) :
    contribution (a ^^^ b) e = contribution a e ^^^ contribution b e := by
  unfold contribution
  rw [Nat.testBit_xor]
  cases h₁ : a.testBit (edgeIndex e.1 e.2) <;>
    cases h₂ : b.testBit (edgeIndex e.1 e.2) <;> simp

theorem degreeParity_xor (a b : Nat) :
    degreeParity (a ^^^ b) = degreeParity a ^^^ degreeParity b := by
  simp only [degreeParity_eq]
  induction allEdges with
  | nil => simp [parity]
  | cons e tail ih =>
    simp only [parity, contribution_xor, ih]
    rw [Nat.xor_assoc, xor_left_swap (contribution b e), ← Nat.xor_assoc]

private theorem xor_of_disjoint {a b : Nat} (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n : Nat => n.testBit i) h
  rw [Nat.testBit_and, Nat.zero_testBit] at hi
  rw [Nat.testBit_or, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private theorem edges_disjoint {t : Triangle} {items : List Triangle}
    (h : ∀ s ∈ items, t.edges &&& s.edges = 0) : t.edges &&& edges items = 0 := by
  induction items with
  | nil => simp [edges]
  | cons s tail ih =>
    rw [edges, Nat.and_or_distrib_left, h s (List.mem_cons_self ..), ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    rfl

private theorem triangle_parity :
    triangles.all (fun t => degreeParity t.edges == 0) = true := by decide +kernel

theorem no_triangle_parity {items : List Triangle} (hmem : items ⊆ triangles)
    (hdis : items.Pairwise fun a b => a.edges &&& b.edges = 0) : degreeParity (edges items) = 0 := by
  induction items with
  | nil => decide
  | cons t rest ih =>
    obtain ⟨ht, hr⟩ := List.pairwise_cons.mp hdis
    have hp : degreeParity t.edges = 0 := beq_iff_eq.mp
      (List.all_eq_true.mp triangle_parity _ (hmem (List.mem_cons_self ..)))
    rw [edges, xor_of_disjoint (edges_disjoint ht), degreeParity_xor, hp,
      ih (fun _ he => hmem (List.mem_cons_of_mem _ he)) hr, Nat.zero_xor]

theorem leave_parity {items : List Triangle} {source leave : Nat} (ha : source = leave ^^^ edges items)
    (hmem : items ⊆ triangles) (hdis : items.Pairwise fun a b => a.edges &&& b.edges = 0) :
    degreeParity source = degreeParity leave := by
  rw [ha, degreeParity_xor, no_triangle_parity hmem hdis, Nat.xor_zero]

end C00TwoHighProof_TwoHighParity
end

section
/- Select the omitted pairs at each vertex to build a parity plan. -/

open C00TwoHighProof_TwoHighGeometryKernel (Removal)
open C00TwoHighProof_TwoHighGeometryKernel (edge edgeIndex allEdges outgoing subsetBits getRemovals degreeParity)
open C00TwoHighProof_TwoHighParity (parity contribution degreeParity_eq)
open C00TwoHighProof_TwoHighLeaveComplete (Plan count ends mask)

namespace C00TwoHighProof_TwoHighLeaveBuild

private def summarise : List (Nat × Nat) → Removal
  | [] => ⟨0, 0, 0⟩
  | e :: es =>
    let rest := summarise es
    ⟨rest.mask ||| e.1, rest.ends ^^^ e.2, rest.count + 1⟩

private theorem summarise_mem (allowed : List (Nat × Nat)) (keep : Nat × Nat → Bool) :
    summarise (allowed.filter keep) ∈ getRemovals allowed := by
  induction allowed with
  | nil => simp [summarise, getRemovals]
  | cons e es ih =>
    rw [getRemovals, List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact List.mem_append_left _ ih

private theorem summarise_count (edges : List (Nat × Nat)) :
    (summarise edges).count = edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih => simp [summarise, ih]

private theorem summarise_test_false (edges : List (Nat × Nat)) (i : Nat)
    (h : ∀ e ∈ edges, e.2.testBit i = false) : (summarise edges).ends.testBit i = false := by
  induction edges with
  | nil => simp [summarise]
  | cons e es ih =>
    simp [summarise, h e (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem outgoing_test_false {e : Nat × Nat} {source i j : Nat}
    (he : e ∈ outgoing i source) (hj : j < i) : e.2.testBit j = false := by
  unfold outgoing at he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  have hk' := (List.mem_range'_1.mp hk).1
  have hji : i ≠ j := (ne_of_gt hj)
  have hjk : k ≠ j := by omega
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne hji, Nat.testBit_two_pow_of_ne hjk]

private def choice (source leave i : Nat) : Removal :=
  summarise ((outgoing i source).filter fun e => subsetBits e.1 leave)

private def plan (source leave : Nat) : Nat → Nat → List Removal
  | 0, _ => []
  | n + 1, i => choice source leave i :: plan source leave n (i + 1)

private theorem earlier (source leave fuel i j : Nat) (hj : j < i) :
    ∀ r ∈ plan source leave fuel i, r.ends.testBit j = false := by
  induction fuel generalizing i with
  | zero => simp [plan]
  | succ n ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · apply summarise_test_false
      intro e he
      exact outgoing_test_false (List.mem_filter.mp he).1 hj
    · exact ih (i + 1) (Nat.lt_succ_of_lt hj) r hr

theorem plan_valid (source leave fuel i : Nat) : Plan source i (plan source leave fuel i) := by
  induction fuel generalizing i with
  | zero => exact Plan.nil i
  | succ n ih =>
    exact Plan.cons (summarise_mem _ _) (earlier source leave n (i + 1) i (Nat.lt_succ_self _))
      (ih (i + 1))

theorem plan_length (source leave fuel i : Nat) : (plan source leave fuel i).length = fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih => simp [plan, ih]

private theorem summary_append (a b : List (Nat × Nat)) :
    summarise (a ++ b) =
      ⟨(summarise a).mask ||| (summarise b).mask,
        (summarise a).ends ^^^ (summarise b).ends,
        (summarise a).count + (summarise b).count⟩ := by
  induction a with
  | nil => simp [summarise]
  | cons e a ih =>
    simp only [List.cons_append, summarise, ih]
    congr 1
    · rw [Nat.or_assoc, Nat.or_comm (summarise b).mask e.1, ← Nat.or_assoc]
    · rw [Nat.xor_assoc, Nat.xor_comm (summarise b).ends e.2, ← Nat.xor_assoc]
    · omega

private def selected (source leave : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => ((outgoing i source).filter fun e => subsetBits e.1 leave) ++ selected source leave n (i + 1)

private theorem plan_summary (source leave fuel i : Nat) :
    (⟨mask (plan source leave fuel i), ends (plan source leave fuel i),
      count (plan source leave fuel i)⟩ : Removal) = summarise (selected source leave fuel i) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [selected, summary_append]
    simp only [plan, mask, ends, count, List.map_cons, List.sum_cons]
    have hM := congrArg Removal.mask (ih (i + 1))
    have hE := congrArg Removal.ends (ih (i + 1))
    have hC := congrArg Removal.count (ih (i + 1))
    change mask (plan source leave n (i + 1)) = _ at hM
    change ends (plan source leave n (i + 1)) = _ at hE
    change ((plan source leave n (i + 1)).map Removal.count).sum = _ at hC
    simp only [hM, hE, hC, choice, count]


private def info (e : Nat × Nat) : Nat × Nat :=
  (edge e.1 e.2, (1 <<< e.1) ||| (1 <<< e.2))

private theorem edge_subset_congr (n word : Nat) :
    subsetBits (1 <<< n) word = word.testBit n := by
  unfold subsetBits
  rw [Nat.and_comm, Nat.one_shiftLeft, Nat.and_two_pow]
  cases he : word.testBit n <;> simp [he, (Nat.two_pow_pos n).ne]

private theorem select_range (source leave fuel start : Nat) :
    selected source leave fuel start =
      (List.range' start fuel).flatMap (fun i =>
        ((List.range' (i + 1) (9 - i)).map (fun j => info (i, j))).filter
          (fun e => subsetBits e.1 leave && subsetBits e.1 source)) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [selected, List.range'_succ, Nat.add_one, List.flatMap_cons, ih, outgoing, info, List.filter_filter]

private theorem selected_map (source leave : Nat)
    (hsub : ∀ i, leave.testBit i = true → source.testBit i = true) :
    selected source leave 10 0 =
      (allEdges.filter fun p => leave.testBit (edgeIndex p.1 p.2)).map info := by
  rw [select_range]
  change _ = ((List.range' 0 10).flatMap _ |>.filter _).map info
  simp only [List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  simp only [List.filter_map, List.map_map, Function.comp_apply]
  congr 1
  apply List.filter_congr
  intro j hj
  change (subsetBits (1 <<< edgeIndex i j) leave && subsetBits (1 <<< edgeIndex i j) source) =
    leave.testBit (edgeIndex i j)
  let e := edgeIndex i j
  simp only [edge_subset_congr]
  cases he : leave.testBit e
  · simp [e, he]
  · have hp := hsub e he
    simp [e, he, hp]

private theorem edge_indices : allEdges.map (fun p => edgeIndex p.1 p.2) = List.range 45 := by
  decide +kernel

private theorem mask_of_selection (leave : Nat) (hb : leave < 2 ^ 45) :
    (summarise ((allEdges.filter fun p => leave.testBit (edgeIndex p.1 p.2)).map info)).mask = leave := by
  have hm (ps : List (Nat × Nat)) (i : Nat) :
      (summarise ((ps.filter fun p => leave.testBit (edgeIndex p.1 p.2)).map info)).mask.testBit i = true ↔
        ∃ p ∈ ps, leave.testBit (edgeIndex p.1 p.2) = true ∧ edgeIndex p.1 p.2 = i := by
    induction ps with
    | nil => simp [summarise]
    | cons p rest ih =>
      by_cases hp : leave.testBit (edgeIndex p.1 p.2) = true
      · simp only [List.filter_cons, hp, if_true, List.map_cons, summarise, Nat.testBit_or,
          Bool.or_eq_true, info, edge, Nat.one_shiftLeft, Nat.testBit_two_pow, beq_iff_eq, ih]
        simp only [List.mem_cons]
        grind
      · have hz := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hz, if_false, ih, List.mem_cons]
        grind
  apply Nat.eq_of_testBit_eq
  intro i
  have he : (summarise ((allEdges.filter fun p => leave.testBit (edgeIndex p.1 p.2)).map info)).mask.testBit i = true ↔
      leave.testBit i = true := by
    rw [hm]
    constructor
    · rintro ⟨p, _, hp, rfl⟩
      exact hp
    · intro hi
      have h45 : i < 45 := by
        by_contra! hn
        have hlate := Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hn))
        rw [hlate] at hi
        contradiction
      have hx : i ∈ allEdges.map (fun p => edgeIndex p.1 p.2) := edge_indices.symm ▸ List.mem_range.mpr h45
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
      exact ⟨p, hp, he.symm ▸ hi, he⟩
  apply Bool.eq_iff_iff.mpr he

private theorem ends_of_selection (leave : Nat) :
    (summarise ((allEdges.filter fun p => leave.testBit (edgeIndex p.1 p.2)).map info)).ends =
      degreeParity leave := by
  rw [degreeParity_eq]
  induction allEdges with
  | nil => rfl
  | cons p rest ih =>
    by_cases hp : leave.testBit (edgeIndex p.1 p.2) = true
    · simp [List.filter_cons, hp, summarise, info, parity, contribution, ih, Nat.xor_comm]
    · have hz := Bool.eq_false_iff.mpr hp
      simp [List.filter_cons, hz, parity, contribution, ih]

private theorem count_of_selection (leave : Nat) :
    (summarise ((allEdges.filter fun e => leave.testBit (edgeIndex e.1 e.2)).map info)).count =
      ((List.range 45).filter leave.testBit).length := by
  rw [summarise_count, List.length_map, ← edge_indices, List.filter_map, List.length_map]
  rfl

theorem plan_values {source leave : Nat} (hb : leave < 2 ^ 45)
    (hs : ∀ i, leave.testBit i = true → source.testBit i = true) :
    mask (plan source leave 10 0) = leave ∧
    ends (plan source leave 10 0) = degreeParity leave ∧
    count (plan source leave 10 0) = ((List.range 45).filter leave.testBit).length := by
  have h := plan_summary source leave 10 0
  rw [selected_map source leave hs] at h
  exact ⟨(congrArg Removal.mask h).trans (mask_of_selection leave hb),
    (congrArg Removal.ends h).trans (ends_of_selection leave),
    (congrArg Removal.count h).trans (count_of_selection leave)⟩

end C00TwoHighProof_TwoHighLeaveBuild
end

section
/- A window certificate covers every geometric decomposition of the
selected pair of triples and quad. -/

open Finset
open C00TwoHighProof_TwoHighGeometryKernel (Triangle)
open C00TwoHighProof_TwoHighGeometryKernel (triangles subsetBits fixedRows initialEdges degreeParity leavesAt hasColor)
open C00TwoHighProof_TwoHighTriangleComplete (edges)
open C00TwoHighProof_TwoHighLeaveComplete (count ends mask)
open C00TwoHighProof_TwoHighParity (edges_disjoint)
open C00TwoHighProof_TwoHighTriangleComplete (all_edges_bound)
open C00TwoHighProof_TwoHighLeaveBuild (choice)
open C00TwoHighProof_TwoHighShapes (templates)

namespace C00TwoHighProof_TwoHighGeometryComplete

private def bitsOf (n : Nat) : Finset Nat := (range 45).filter fun i => n.testBit i = true

private theorem bit_card (n : Nat) :
    (bitsOf n).card = ((List.range 45).filter n.testBit).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter n.testBit), bitsOf, List.toFinset_filter,
    List.toFinset_range]

private theorem bit_union (a b : Nat) : bitsOf (a ||| b) = bitsOf a ∪ bitsOf b := by
  ext i
  simp [bitsOf, Nat.testBit_or, Bool.or_eq_true]
  tauto

private theorem bit_disjoint {a b : Nat} (h : a &&& b = 0) : Disjoint (bitsOf a) (bitsOf b) := by
  apply disjoint_left.mpr
  intro i hi hj
  have htest := congrArg (fun n : Nat => n.testBit i) h
  simp [Nat.testBit_and, (mem_filter.mp hi).2, (mem_filter.mp hj).2] at htest

private theorem xor_diff {a b : Nat} (hs : subsetBits b a = true) :
    bitsOf (a ^^^ b) = bitsOf a \ bitsOf b := by
  ext i
  have hb : b.testBit i = true → a.testBit i = true := by
    have he := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp hs)
    rw [Nat.testBit_and] at he
    intro hb
    simpa [hb] using he
  simp only [bitsOf, mem_filter, mem_sdiff, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases ht : b.testBit i <;> simp_all

private theorem triangle_cards :
    triangles.all (fun t => decide ((bitsOf t.edges).card = 3)) = true := by decide +kernel

private theorem triangles_card {ts : List Triangle} (hs : ts ⊆ triangles)
    (hd : ts.Pairwise fun a b => a.edges &&& b.edges = 0) : (bitsOf (edges ts)).card = 3 * ts.length := by
  induction ts with
  | nil => decide
  | cons t rest ih =>
    obtain ⟨ht, hrest⟩ := List.pairwise_cons.mp hd
    have h := of_decide_eq_true (List.all_eq_true.mp triangle_cards t (hs (List.mem_cons_self ..)))
    rw [edges, bit_union, card_union_of_disjoint (bit_disjoint (edges_disjoint ht)),
      h, ih (fun _ hm => hs (List.mem_cons_of_mem _ hm)) hrest, List.length_cons]
    omega

private theorem source_data :
    templates.all (fun t =>
      decide (initialEdges t.1 t.2 < 2 ^ 45 ∧ (bitsOf (initialEdges t.1 t.2)).card =
        3 * (13 - (fixedRows t.1 t.2).length) + (if t.1 = 3 then 6 else 7)) &&
      decide ((leavesAt (initialEdges t.1 t.2) 0 (degreeParity (initialEdges t.1 t.2))
        (if t.1 = 3 then 6 else 7)).length ≤ 256)) = true := by
  decide +kernel

set_option maxHeartbeats 1900000 in
theorem complete {ty : Nat × Nat} (hTy : ty ∈ templates)
    (hc : C00TwoHighProof_TwoHighGeometryKernel.checkWindow ty.1 ty.2 0 256 = true)
    {ts : List Triangle} (hn : ts.length = 13 - (fixedRows ty.1 ty.2).length)
    (hm : ts ⊆ triangles) (hd : ts.Pairwise fun a b => a.edges &&& b.edges = 0)
    (hEdges : subsetBits (edges ts) (initialEdges ty.1 ty.2) = true) :
    ∃ rows, rows.Perm ((ts.map Triangle.points) ++ fixedRows ty.1 ty.2) ∧ hasColor rows = true := by
  let source := initialEdges ty.1 ty.2
  let leave := source ^^^ edges ts
  obtain ⟨hshape, hlimit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp source_data _ hTy)
  obtain ⟨hsB, hsN⟩ := of_decide_eq_true hshape
  have htB := all_edges_bound hm
  have hlB : leave < 2 ^ 45 := Nat.xor_lt_two_pow hsB htB
  have hSource (i : Nat) : leave.testBit i = true → source.testBit i = true := by
    have h := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp hEdges)
    change ((edges ts) &&& source).testBit i = (edges ts).testBit i at h
    rw [Nat.testBit_and] at h
    change (source ^^^ edges ts).testBit i = true → source.testBit i = true
    rw [Nat.testBit_xor]
    cases ha : source.testBit i <;> cases hb : (edges ts).testBit i <;> simp_all
  have hsEq : source = leave ^^^ edges ts := by
    simp [leave, Nat.xor_assoc]
  have hparity : degreeParity source = degreeParity leave :=
    C00TwoHighProof_TwoHighParity.leave_parity hsEq hm hd
  have hcnt : ((List.range 45).filter leave.testBit).length = if ty.1 = 3 then 6 else 7 := by
    rw [← bit_card, show leave = source ^^^ edges ts by rfl, xor_diff hEdges]
    have hsub : bitsOf (edges ts) ⊆ bitsOf source := by
      intro i hi
      have h := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp hEdges)
      simpa [bitsOf, Nat.testBit_and, (mem_filter.mp hi).1, (mem_filter.mp hi).2] using h
    rw [card_sdiff_of_subset hsub, hsN, triangles_card hm hd, hn]
    omega
  let plan := C00TwoHighProof_TwoHighLeaveBuild.plan source leave 10 0
  obtain ⟨hPmask, hPends, hPcount⟩ := C00TwoHighProof_TwoHighLeaveBuild.plan_values hlB hSource
  have hPvalid := C00TwoHighProof_TwoHighLeaveBuild.plan_valid source leave 10 0
  have hPsize := C00TwoHighProof_TwoHighLeaveBuild.plan_length source leave 10 0
  let one := choice source leave 0
  let rest := C00TwoHighProof_TwoHighLeaveBuild.plan source leave 9 1
  have hRlen : rest.length = 9 := C00TwoHighProof_TwoHighLeaveBuild.plan_length source leave 9 1
  have hPdef : plan = one :: rest := rfl
  have ht := C00TwoHighProof_TwoHighLeaveComplete.checked_geometry hc
    (hPcount.trans hcnt) (hPends.trans hparity.symm) hRlen hPvalid (of_decide_eq_true hlimit)
  have hrem : source ^^^ mask (one :: rest) = edges ts := by
    rw [← hPdef, hPmask]
    change source ^^^ (source ^^^ edges ts) = edges ts
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [hrem] at ht
  exact C00TwoHighProof_TwoHighTriangleComplete.complete _ ht hn rfl hm hd

end C00TwoHighProof_TwoHighGeometryComplete
end

section
/- Convert the actual large blocks to the pair and vertex masks used
by the ten-point geometry checker. -/

open Finset C00TwoHighProof_EncodedFamily C00TwoHighProof_TwoHighShapes
open scoped Classical
open private V B Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoHighProof_EightColoring (Large)
open C00TwoHighProof_EightCliques (linear)
open C00TwoHighProof_NormalizedCertificate (fold_or_test fold_vertices_test)
open C00TwoHighProof_NormalizedCertificate (block)
open C00TwoHighProof_TwoHighGeometryKernel (Triangle)
open C00TwoHighProof_TwoHighGeometryKernel (triangles bits rowEdges edge edgeIndex)
open C00TwoHighProof_TwoHighGeometryKernel (triangleBlock)
open C00TwoHighProof_TwoHighGeometryDecode (mask_bit mask)

namespace C00TwoHighProof_TenPointMasks

private theorem pair_indices :
    ∀ a b c d : Fin 10, a < b → c < d → edgeIndex a.val b.val = edgeIndex c.val d.val → a = c ∧ b = d := by
  decide +kernel

private theorem edge_index_range :
    ∀ a b : Fin 10, a < b → edgeIndex a.val b.val < 45 := by decide +kernel

theorem indices_equal {a b c d : Nat} (hab : a < b) (hb : b < 10)
    (hcd : c < d) (hd : d < 10) (he : edgeIndex a b = edgeIndex c d) : a = c ∧ b = d := by
  have hh := pair_indices ⟨a, hab.trans hb⟩ ⟨b, hb⟩ ⟨c, hcd.trans hd⟩ ⟨d, hd⟩ hab hcd he
  exact ⟨congrArg Fin.val hh.1, congrArg Fin.val hh.2⟩

private theorem fold_row (all rows : List Nat) (acc e : Nat) :
    (rows.foldl (fun word a => (all.filter (a < ·)).foldl (fun word' b => word' ||| edge a b) word) acc).testBit e = true ↔
      acc.testBit e = true ∨ ∃ a ∈ rows, ∃ b ∈ all, a < b ∧ edgeIndex a b = e := by
  induction rows generalizing acc with
  | nil => simp
  | cons a tail ih =>
    rw [List.foldl_cons, ih]
    have h (a : Nat) :
        ((all.filter (a < ·)).foldl (fun word b => word ||| edge a b) acc).testBit e = true ↔
          acc.testBit e = true ∨ ∃ b ∈ all, a < b ∧ edgeIndex a b = e := by
      rw [← List.foldl_map, fold_or_test]
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, edge, Nat.one_shiftLeft,
        Nat.testBit_two_pow, beq_iff_eq]
      grind
    rw [h]
    simp only [List.mem_cons]
    grind

theorem edge_bit (row k : Nat) :
    (rowEdges row).testBit k = true ↔
      ∃ a b : Nat, a < b ∧ b < 10 ∧ row.testBit a = true ∧ row.testBit b = true ∧ edgeIndex a b = k := by
  unfold rowEdges
  rw [fold_row]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, bits, List.mem_filter, List.mem_range]
  grind

theorem row_edge_lt (row : Nat) : rowEdges row < 2 ^ 45 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨a, b, hlt, hb, _, _, he⟩ := (edge_bit row i).mp hh
  have h := edge_index_range ⟨a, hlt.trans hb⟩ ⟨b, hb⟩ hlt
  change edgeIndex a b < 45 at h
  omega

theorem row_from_map {D : Circumstances} (l : V ≃ V) (T : Large D) {word : Nat}
    (h : T.1.map l.toEmbedding = points word) (hbound : word < 2 ^ 12) :
    mask l.toEmbedding T = word := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · let v := l.symm ⟨i, hi⟩
    have he : (l v).val = i := congrArg Fin.val (l.apply_symm_apply ⟨i, hi⟩)
    have he' : l.toEmbedding v = ⟨i, hi⟩ := Fin.ext he
    have hm : v ∈ T.1 ↔ word.testBit i = true := by
      have hx : l.toEmbedding v ∈ T.1.map l.toEmbedding ↔ v ∈ T.1 := mem_map' l.toEmbedding
      simp only [h, points, mem_filter, mem_univ, true_and, he'] at hx
      exact hx.symm
    apply Bool.eq_iff_iff.mpr
    simpa only [Equiv.toEmbedding_apply, he] using (mask_bit l.toEmbedding T v).trans hm
  · have hword : word.testBit i = false := Nat.testBit_lt_two_pow
      (hbound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
    have hmask : (mask l.toEmbedding T).testBit i = false := by
      simp only [mask, block, fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem]
      apply decide_eq_false
      intro hmem
      obtain ⟨v, _, he⟩ := (enumerate_encodes l.toEmbedding T.1 i).mp hmem
      exact hi (he ▸ (l v).isLt)
    exact hmask.trans hword.symm

private theorem triangle_edges :
    triangles.all (fun t => rowEdges t.points == t.edges) = true := by decide +kernel

theorem triangle_edges_eq {t : Triangle} (h : t ∈ triangles) : rowEdges t.points = t.edges :=
  beq_iff_eq.mp (List.all_eq_true.mp triangle_edges _ h)

theorem linear_rows {D : Circumstances} (l : V ≃ V) {A B : Large D} (hne : A ≠ B) :
    rowEdges (mask l.toEmbedding A) &&& rowEdges (mask l.toEmbedding B) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨a, b, hab, hB, haA, hbA, heA⟩ := (edge_bit _ _).mp ha
  obtain ⟨c, d, hcd, hD, hcB, hdB, heB⟩ := (edge_bit _ _).mp hb
  obtain ⟨rfl, rfl⟩ := indices_equal hab hB hcd hD (heA.trans heB.symm)
  let u := l.symm ⟨a, hab.trans (hB.trans (by decide : 10 < 12))⟩
  let v := l.symm ⟨b, hB.trans (by decide : 10 < 12)⟩
  have hu : (l u).val = a := by simp [u]
  have hv : (l v).val = b := by simp [v]
  have huA := (mask_bit l.toEmbedding A u).mp (by simpa only [Equiv.toEmbedding_apply, hu] using haA)
  have hvA := (mask_bit l.toEmbedding A v).mp (by simpa only [Equiv.toEmbedding_apply, hv] using hbA)
  have huB := (mask_bit l.toEmbedding B u).mp (by simpa only [Equiv.toEmbedding_apply, hu] using hcB)
  have hvB := (mask_bit l.toEmbedding B v).mp (by simpa only [Equiv.toEmbedding_apply, hv] using hdB)
  have heq := card_le_one.mp (linear D hne) _ (mem_inter.mpr ⟨huA, huB⟩) _
    (mem_inter.mpr ⟨hvA, hvB⟩)
  exact hab.ne (hu.symm.trans ((congrArg (fun p => (l p).val) heq).trans hv))

theorem encode_triangle {D : Circumstances} (l : V ≃ V) (T : Large D) (h3 : T.1.card = 3)
    (hl : ∀ v ∈ T.1, (l v).val < 10) : ∃ t ∈ triangles, t.points = mask l.toEmbedding T := by
  let index : V ↪ Nat := ⟨fun v => (l v).val, fun _ _ he => l.injective (Fin.ext he)⟩
  let S := T.1.map index
  have hlen : S.sort.length = 3 := by rw [length_sort, card_map, h3]
  have hsort : S.sort.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  rcases hsplit : S.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try simp [hsplit] at hlen
  have hSa : a ∈ S := (mem_sort (· ≤ ·)).mp (by rw [hsplit]; simp)
  have hSb : b ∈ S := (mem_sort (· ≤ ·)).mp (by rw [hsplit]; simp)
  have hSc : c ∈ S := (mem_sort (· ≤ ·)).mp (by rw [hsplit]; simp)
  rw [hsplit] at hsort
  have hab := (List.pairwise_cons.mp hsort).1 b (by simp)
  have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
  have hc10 : c < 10 := by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hSc
    exact hl v hv
  let t := triangleBlock a b c
  refine ⟨t, ?_, ?_⟩
  · unfold triangles
    refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_flatMap.mpr ⟨b, List.mem_range'_1.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨c, List.mem_range'_1.mpr (by omega), rfl⟩
  · have hEnc : Encodes l.toEmbedding [a, b, c] T.1 := by
      intro j
      rw [← hsplit, mem_sort, mem_map]
      rfl
    have he := block_eq_of_encoding hEnc
    change t.points = (block (enumerate l.toEmbedding T.1)).vertices
    rw [← he]
    simp [t, triangleBlock, block, Nat.or_assoc]

end C00TwoHighProof_TenPointMasks
end

section
/- Apply the eleven checked geometries to a one-quad thirteen-block core. -/

open Finset C00TwoHighProof_TwoHighShapes C00TwoHighProof_TwoHighNormalize C00TwoHighProof_TenPointMasks
open scoped Classical
open private V Triples pd
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoHighProof_EightColoring (Large)
open C00TwoHighProof_EightCliques (large_max)
open C00TwoHighProof_TwoHighGeometryKernel (Triangle)
open C00TwoHighProof_TwoHighGeometryKernel (triangles fixedRows reserved rowEdges subsetBits initialEdges fullEdges)
open C00TwoHighProof_TwoHighTriangleComplete (edges all_edges_bound)
open C00TwoHighProof_TwoHighParity (edges_disjoint)
open C00TwoHighProof_TwoHighGeometryDecode (mask)

namespace C00TwoHighProof_TwoHighGeometryFinish

private def Certificate : Prop :=
  ∀ ty ∈ templates, ty.1 = 0 → C00TwoHighProof_TwoHighGeometryKernel.checkWindow ty.1 ty.2 0 256 = true

variable {D : Circumstances} {x z : V}

private def firstMask (common : Nat) : Nat := if common = 3 then 3073 else 1027

private def secondMask (common : Nat) : Nat :=
  if common = 3 then 3073 else if common = 0 then 2060 else 2054

private theorem template_numeric :
    templates.all (fun ty => decide
      (rowEdges (firstMask ty.1) ||| rowEdges (secondMask ty.1) = reserved ty.1 ∧
        ty.2 < 2 ^ 12 ∧ firstMask ty.1 < 2 ^ 12 ∧ secondMask ty.1 < 2 ^ 12)) = true := by
  decide +kernel

private theorem source_subset {ts : List Triangle} {common quad : Nat}
    (ht : ts ⊆ triangles)
    (hdis : ∀ t ∈ ts, (reserved common ||| rowEdges quad) &&& t.edges = 0) :
    subsetBits (edges ts) (initialEdges common quad) = true := by
  let forbidden := reserved common ||| rowEdges quad
  have hnone : forbidden &&& edges ts = 0 :=
    edges_disjoint (t := ⟨0, forbidden⟩) hdis
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : (edges ts).testBit i = true
  · have hi45 : i < 45 := by
      by_contra! hn
      have hh := Nat.testBit_lt_two_pow ((all_edges_bound ht).trans_le (Nat.pow_le_pow_right (by decide) hn))
      exact Bool.false_ne_true (hh.symm.trans hi)
    have hfull : fullEdges.testBit i = true := by
      have hall : ∀ e : Fin 45, fullEdges.testBit e.val = true := by decide +kernel
      exact hall ⟨i, hi45⟩
    have hf : forbidden.testBit i = false := by
      have he := congrArg (fun n : Nat => n.testBit i) hnone
      simpa [Nat.testBit_and, hi] using he
    change ((edges ts).testBit i && (fullEdges ^^^ forbidden).testBit i) = (edges ts).testBit i
    simp [Nat.testBit_xor, hi, hfull, hf]
  · simp [Bool.eq_false_iff.mpr hi]

private theorem remaining_count (N : Normalized D x z) (hm : (Triples (Circumstances.M D)).card = 13) :
    ((univ : Finset (Large D)) \ {N.U, N.T, N.Q}).card = 13 - (fixedRows N.ty.1 N.ty.2).length := by
  have hUQ : N.U ≠ N.Q := fun h => by
    have he := congrArg (fun B : Large D => B.1.card) h
    have hu := N.U_card
    have hq := N.Q_card
    omega
  have hTQ : N.T ≠ N.Q := fun h => by
    have he := congrArg (fun B : Large D => B.1.card) h
    have ht := N.T_card
    have hq := N.Q_card
    omega
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, hm]
  by_cases h : N.U = N.T
  · simp [h, hTQ, fixedRows, N.same_triple.mp h]
  · have hf : N.ty.1 ≠ 3 := fun he => h (N.same_triple.mpr he)
    simp [h, hUQ, hTQ, fixedRows, hf]

set_option maxHeartbeats 2300000 in
theorem impossible (D : Circumstances) (h13 : oneQuadThirteen D) (certificate : Certificate)
    {x z : V} (hxz : x ≠ z) (hx : pd (Circumstances.M D) x = 9) (hz : pd (Circumstances.M D) z = 9)
    (separated : ∀ A B : Large D, x ∈ A.1 → z ∈ B.1 → Disjoint A.1 B.1) :
    False := by
  obtain ⟨N⟩ := normalize D h13 hxz hx hz
  have hdis := separated N.U N.T N.x_in N.z_in
  have hzero : N.ty.1 = 0 := by
    have hmode : N.ty.1 = 0 ∨ N.ty.1 = 1 ∨ N.ty.1 = 3 := by
      have ht := N.template
      simp only [templates, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
    rcases hmode with h | h | h
    · exact h
    · have ha : (1 : V) ∈ N.U.1.map N.label.toEmbedding := by
        rw [N.U_label, h]
        decide +kernel
      have hb : (1 : V) ∈ N.T.1.map N.label.toEmbedding := by
        rw [N.T_label, h]
        decide +kernel
      obtain ⟨a, ha, ea⟩ := mem_map.mp ha
      obtain ⟨b, hb, eb⟩ := mem_map.mp hb
      have he := N.label.injective (ea.trans eb.symm)
      exact (disjoint_left.mp hdis ha (he.symm ▸ hb)).elim
    · exact (disjoint_left.mp hdis N.x_in ((N.same_triple.mpr h) ▸ N.x_in)).elim
  obtain ⟨hReserved, hQbound, hUbound, hTbound⟩ :=
    of_decide_eq_true (List.all_eq_true.mp template_numeric N.ty N.template)
  let l := N.label
  have hU : mask l.toEmbedding N.U = firstMask N.ty.1 := row_from_map l N.U N.U_label hUbound
  have hT : mask l.toEmbedding N.T = secondMask N.ty.1 := row_from_map l N.T N.T_label hTbound
  have hQ := row_from_map l N.Q N.Q_label hQbound
  let other := (univ : Finset (Large D)) \ {N.U, N.T, N.Q}
  have hOther {S : Large D} (hs : S ∈ other) : S ≠ N.U ∧ S ≠ N.T ∧ S ≠ N.Q := by
    have hh := (mem_sdiff.mp hs).2
    simpa only [mem_insert, mem_singleton, not_or] using hh
  have h3 (S : other) : S.1.1.card = 3 := by
    have hs := (mem_filter.mp S.1.2).2
    have hmax := large_max D S.1
    have hne : S.1.1.card ≠ 4 := fun h4 => (hOther S.2).2.2 (N.Q_only S.1 h4)
    omega
  have hLabels (S : other) (v : V) (hv : v ∈ S.1.1) : (l v).val < 10 := by
    have hnx : v ≠ x := fun he => (hOther S.2).1 (N.U_only S.1 (he ▸ hv))
    have hnz : v ≠ z := fun he => (hOther S.2).2.1 (N.T_only S.1 (he ▸ hv))
    have h10 : (l v).val ≠ 10 := fun he => hnx (l.injective (Fin.ext (he.trans
      (congrArg Fin.val N.first_high).symm)))
    have h11 : (l v).val ≠ 11 := fun he => hnz (l.injective (Fin.ext (he.trans
      (congrArg Fin.val N.second_high).symm)))
    have hb := (l v).isLt
    omega
  let num (S : other) : Triangle := Classical.choose (encode_triangle l S.1 (h3 S) (hLabels S))
  have hNum (S : other) : num S ∈ triangles ∧ (num S).points = mask l.toEmbedding S.1 :=
    Classical.choose_spec (encode_triangle l S.1 (h3 S) (hLabels S))
  let ts := other.attach.toList.map num
  have hlen : ts.length = 13 - (fixedRows N.ty.1 N.ty.2).length := by
    simpa only [ts, List.length_map, length_toList, card_attach] using remaining_count N h13.2
  have hm : ts ⊆ triangles := by
    intro t ht
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp ht
    exact (hNum S).1
  have hLinear (S : other) (A : Large D) (h : S.1 ≠ A) :
      (num S).edges &&& rowEdges (mask l.toEmbedding A) = 0 := by
    rw [← triangle_edges_eq (hNum S).1, (hNum S).2]
    exact linear_rows l h
  have hD : ts.Pairwise fun a b => a.edges &&& b.edges = 0 := by
    rw [List.pairwise_map]
    apply (nodup_toList _).imp
    intro a b hab
    rw [← triangle_edges_eq (hNum b).1, (hNum b).2]
    exact hLinear a b.1 (fun he => hab (Subtype.ext he))
  have hOutside (t : Triangle) (ht : t ∈ ts) :
      (reserved N.ty.1 ||| rowEdges N.ty.2) &&& t.edges = 0 := by
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp ht
    rw [← hReserved, Nat.and_or_distrib_right, Nat.and_or_distrib_right]
    have h1 := hLinear S N.U (hOther S.2).1
    have h2 := hLinear S N.T (hOther S.2).2.1
    have h3 := hLinear S N.Q (hOther S.2).2.2
    rw [hU, Nat.and_comm] at h1
    rw [hT, Nat.and_comm] at h2
    rw [hQ, Nat.and_comm] at h3
    rw [h1, h2, h3]
    rfl
  obtain ⟨rows, hperm, hcol⟩ := C00TwoHighProof_TwoHighGeometryComplete.complete N.template
    (certificate _ N.template hzero) hlen hm hD (source_subset hm hOutside)
  apply C00TwoHighProof_TwoHighGeometryDecode.contradiction D l.toEmbedding rows _ hcol
  intro S
  apply hperm.mem_iff.mpr
  by_cases hs : S ∈ other
  · apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨num ⟨S, hs⟩, List.mem_map.mpr ⟨⟨S, hs⟩, mem_toList.mpr (mem_attach _ _), rfl⟩,
      (hNum ⟨S, hs⟩).2⟩
  · apply List.mem_append_right
    have hIn : S ∈ ({N.U, N.T, N.Q} : Finset (Large D)) := by
      by_contra hn
      exact hs (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    simp only [mem_insert, mem_singleton] at hIn
    by_cases hShared : N.ty.1 = 3
    · rcases hIn with rfl | rfl | rfl
      · simp [fixedRows, hShared, hU, firstMask]
      · simp [fixedRows, hShared, hT, secondMask]
      · simp [fixedRows, hShared, hQ]
    · rcases hIn with rfl | rfl | rfl
      · simp [fixedRows, hShared, hU, firstMask]
      · simp [fixedRows, hShared, hT, secondMask]
      · simp [fixedRows, hShared, hQ]

end C00TwoHighProof_TwoHighGeometryFinish
end

section
/- Short-circuit the two-high geometry search when a triangle is impossible
or when all of the leave edges have already been chosen. -/

open C00TwoHighProof_TwoHighGeometryKernel (Removal Triangle)
open C00TwoHighProof_TwoHighGeometryKernel (bits candidatesAt bestEdge checkTriangles checkLeave getRemovals outgoing leavesAt checkFirst fixedRows initialEdges degreeParity hasColor)

namespace C00TwoHighProof_TwoHighGeometryFastKernel

private def smaller (remaining : Nat) (best : List Triangle) (i : Nat) : List Triangle :=
  let choices := candidatesAt remaining i
  if choices.length < best.length then choices else best

private def findBest (remaining : Nat) (best : List Triangle) : List Nat → List Triangle
  | [] => best
  | i :: rest =>
    if best.isEmpty then [] else findBest remaining (smaller remaining best i) rest

private theorem fold_empty (remaining : Nat) (indices : List Nat) :
    indices.foldl (smaller remaining) [] = [] := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simpa [List.foldl_cons, smaller] using ih

private theorem findBest_eq (remaining : Nat) (indices : List Nat) (best : List Triangle) :
    findBest remaining best indices = indices.foldl (smaller remaining) best := by
  induction indices generalizing best with
  | nil => rfl
  | cons i rest ih =>
    cases best with
    | nil => exact (fold_empty remaining (i :: rest)).symm
    | cons t tail => simpa only [findBest, List.isEmpty_cons, Bool.false_eq_true,
        if_false, List.foldl_cons] using ih (smaller remaining (t :: tail) i)

private def fastEdge (remaining : Nat) : List Triangle :=
  match bits 45 remaining with
  | [] => []
  | first :: rest => findBest remaining (candidatesAt remaining first) rest

private theorem fastEdge_eq (remaining : Nat) : fastEdge remaining = bestEdge remaining := by
  unfold fastEdge bestEdge
  cases bits 45 remaining <;> simp only [findBest_eq] <;> rfl

private def fastTriangles : Nat → Nat → List Nat → Bool
  | 0, remaining, rows => remaining != 0 || hasColor rows
  | fuel + 1, remaining, rows =>
    if remaining = 0 then true else
      (fastEdge remaining).all fun t => fastTriangles fuel (remaining ^^^ t.edges) (t.points :: rows)

private theorem fastTriangles_eq (fuel remaining : Nat) (rows : List Nat) :
    fastTriangles fuel remaining rows = checkTriangles fuel remaining rows := by
  induction fuel generalizing remaining rows with
  | zero => rfl
  | succ fuel ih => simp [fastTriangles, checkTriangles, fastEdge_eq, ih]

private def emptyRemoval : Removal := ⟨0, 0, 0⟩

private theorem empty_mem (edges : List (Nat × Nat)) : emptyRemoval ∈ getRemovals edges := by
  induction edges with
  | nil => simp [getRemovals, emptyRemoval]
  | cons e rest ih => exact List.mem_append_left _ ih

private theorem count_zero {edges : List (Nat × Nat)} {r : Removal}
    (hr : r ∈ getRemovals edges) (hc : r.count = 0) : r = emptyRemoval := by
  induction edges with
  | nil => simpa [getRemovals, emptyRemoval] using hr
  | cons e rest ih =>
    simp only [getRemovals, List.mem_append, List.mem_map] at hr
    rcases hr with h | ⟨a, _, rfl⟩
    · exact ih h
    · simp at hc

private theorem leave_zero (rows : List Nat) (count source fuel i parity mask : Nat) :
    checkLeave rows count source fuel i 0 parity mask =
      if parity = 0 then checkTriangles count (source ^^^ mask) rows else true := by
  induction fuel generalizing i with
  | zero => simp [checkLeave]
  | succ fuel ih =>
    unfold checkLeave
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      by_cases hp : parity = 0
      · subst parity
        have hm : emptyRemoval ∈ leavesAt source i 0 0 :=
          List.mem_filter.mpr ⟨empty_mem _, by simp [emptyRemoval]⟩
        have he := List.all_eq_true.mp h _ hm
        simpa [emptyRemoval, ih] using he
      · simp [hp]
    · intro h
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨hm, hcount⟩ := List.mem_filter.mp hr
      have hc : r.count = 0 := by
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp hcount).1
        omega
      rw [count_zero hm hc]
      simpa [emptyRemoval, ih] using h

private def fastLeave (rows : List Nat) (count source : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, left, parity, mask =>
    if left = 0 && parity = 0 then fastTriangles count (source ^^^ mask) rows else true
  | fuel + 1, i, left, parity, mask =>
    if left = 0 then
      if parity = 0 then fastTriangles count (source ^^^ mask) rows else true
    else
      (leavesAt source i parity left).all fun r =>
        fastLeave rows count source fuel (i + 1) (left - r.count) (parity ^^^ r.ends) (mask ||| r.mask)

private theorem fastLeave_eq (rows : List Nat) (count source fuel i left parity mask : Nat) :
    fastLeave rows count source fuel i left parity mask =
      checkLeave rows count source fuel i left parity mask := by
  induction fuel generalizing i left parity mask with
  | zero => simp [fastLeave, checkLeave, fastTriangles_eq]
  | succ fuel ih =>
    by_cases h : left = 0
    · subst left
      simp [fastLeave, leave_zero, fastTriangles_eq]
    · simp [fastLeave, checkLeave, h, ih]

private def fastFirst (common quad : Nat) (r : Removal) : Bool :=
  let source := initialEdges common quad
  let rows := fixedRows common quad
  let left := if common = 3 then 6 else 7
  fastLeave rows (13 - rows.length) source 9 1 (left - r.count)
    (degreeParity source ^^^ r.ends) r.mask

private def check (common quad start count : Nat) : Bool :=
  let source := initialEdges common quad
  let left := if common = 3 then 6 else 7
  let options := leavesAt source 0 (degreeParity source) left
  (List.range' start count).all fun i =>
    if i < options.length then fastFirst common quad options[i]! else true

theorem check_eq (common quad start count : Nat) :
    check common quad start count = C00TwoHighProof_TwoHighGeometryKernel.checkWindow common quad start count := by
  simp [check, C00TwoHighProof_TwoHighGeometryKernel.checkWindow, fastFirst, checkFirst, fastLeave_eq]

end C00TwoHighProof_TwoHighGeometryFastKernel
end

open Finset E19H4Absorb7Pd9
open private V B pd rdeg ac from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hWeq SubA2Frame.hTx_eq SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.A Circumstances.x Circumstances.valid
  Circumstances.labels Circumstances.proper
  Circumstances.residualSix Circumstances.assignedThree oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

private def Checked (quad : Nat) : Prop :=
  C00TwoHighProof_TwoHighGeometryKernel.checkWindow 0 quad 0 256 = true

def H1 : Prop := Checked 240
def H2 : Prop := Checked 116
def H3 : Prop := Checked 113
def H4 : Prop := Checked 53

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 D hc h13 _ hw hy _ _
  have hHighW : ∃ z ∈ W D, pd (Circumstances.M D) z = 9 := by
    by_contra h
    exact C00H3SingleHighGrid.impossible D hc h13 hw hy (fun v hv hp => h ⟨v, hv, hp⟩)
  obtain ⟨z, hzW, hz⟩ := hHighW
  have cert : C00TwoHighProof_TwoHighGeometryFinish.Certificate := by
    intro ty hty hmode
    simp only [C00TwoHighProof_TwoHighShapes.templates, List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmode
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  let x := Circumstances.x D
  let L := Circumstances.labels D
  let Tx := SubA2Frame.Tx L
  have hx : pd (Circumstances.M D) x = 9 := by
    have h := residual_split (Circumstances.valid D) x
    rw [Circumstances.residualSix D, Circumstances.assignedThree D] at h
    exact h.symm
  have hzOutside : z ∈ (univ : B) \ insert x (Y D) := by
    have hzW' : z = w0 D ∨ z = w1 D ∨ z = w2 D := by
      simpa only [W, mem_insert, mem_singleton] using hzW
    rw [SubA2Frame.hWeq L]
    simp only [mem_insert, mem_singleton]
    rcases hzW' with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hzx : z ≠ x := fun h => (mem_sdiff.mp hzOutside).2 (mem_insert.mpr (Or.inl h))
  obtain ⟨U, hUTx, hUc, hUW⟩ := C00H3LowNoW.full_ordinary_block D hc (by omega) hy
  obtain ⟨X, _, _, hX⟩ := C00TwoHighProof_TwoHighFrame.unique_triple D h13 x hx
  obtain ⟨Z, _, _, hZ⟩ := C00TwoHighProof_TwoHighFrame.unique_triple D h13 z hz
  have hxTx : x ∈ Tx.1 := by
    rw [SubA2Frame.hTx_eq L]
    exact mem_insert_self _ _
  have hzU : z ∈ U.1 := hUW.symm ▸ hzW
  apply C00TwoHighProof_TwoHighGeometryFinish.impossible D h13 cert hzx.symm hx hz
  intro A B ha hb
  rw [(hX A ha).trans (hX Tx hxTx).symm, (hZ B hb).trans (hZ U hzU).symm]
  exact disjoint_left.mpr fun v hTx hU =>
    (Circumstances.proper D Tx U hUTx.symm ⟨v, mem_inter.mpr ⟨hTx, hU⟩⟩)
      ((SubA2Frame.hTxc L).trans hUc.symm)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

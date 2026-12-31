import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
/-! Reduction of P4.H3.R1.H3.R1.H1.R1.H4.R1.H4 (S7.card = 1, u0 = 3). -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize QuadFrame.minSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Entry Assign Valid remaining
  rdeg phi ti ai ac tc pc td pd used cblk csz balScore nb mem_nb nb_card pair2 mem_tc mem_pc
  d_bound d_bound_quad pd_le_nine residual_split used_card
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private State Snd State.mk State.m State.maxRd State.minU0 State.rYes State.rNo
  State.uYes State.uNo State.uLo State.rdLo State.rdHi State.aMask State.aNo State.aNbr
  State.aForb State.acCnt State.cap8 State.aEdges
  or6 or12 get6 get12 get4 set4 popc6 setRdLo setRdHi addAEdge checkStream checkStream_sound
  Snd.mk Snd.setRdLo_sound Snd.setRdHi_sound Snd.orRYes_sound Snd.orRNo_sound
  Snd.orUYes_sound Snd.orUNo_sound Snd.orANo_sound Snd.orAForb_sound Snd.addAEdge_sound
  not_self_nb IsMatchIn IsForestOn deg_in_eq_nb_inter absorb_one_block extend_maximal_matching
  forest_insert_deg_le1 good_blocks_lower_bound
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open private okFalse hok_false u0MinProp hminU0_of_u0Min swap_recolor_alt card_bad_blocks_nb_le_one
  exists_vmap_1_7 isMatchIn_empty isMatchIn_insert_edge pairDegree_sdiff_one
  pairDegree_sdiff_two mem_biUnion_id block_no_pair_edge block_no_assign_edge
  forest_of_card_le_four_no_tri_no_c4 forest_of_subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open scoped BigOperators
open Finset

namespace E19K6H1_H4H4R1
open E19K6 E19K6H1 E19K6H1_H4R1

private lemma pair_symm {x y : V} {F : S} (h : ({x, y} : B) ∈ F) : ({y, x} : B) ∈ F :=
  Finset.pair_comm x y ▸ h

/- ### 1. State builders matching emit_k6_h1_h4_final.cpp (u0 = 3: U={0,1,2}, F={3,4,5}) -/

private def stRYes (s : State) (a b : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (or12 (State.rYes s) a b)
    (State.rNo s) (State.uYes s) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stRNo (s : State) (a b : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s)
    (or12 (State.rNo s) a b) (State.uYes s) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stUYes (s : State) (a bits : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s) (State.rNo s)
    (or6 (State.uYes s) a bits) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stUNo (s : State) (a bits : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s) (State.rNo s)
    (State.uYes s) (or6 (State.uNo s) a bits) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stANo (s : State) (a bits : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s) (State.rNo s)
    (State.uYes s) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (or6 (State.aNo s) a bits) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stAForb (s : State) (a b : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s) (State.rNo s)
    (State.uYes s) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (or12 (State.aForb s) a b) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stAddBlock2 (s : State) (a b col : Nat) : State :=
  let bit := 1 <<< col
  let s := stUYes (stANo s a bit) a bit
  let s := stUYes (stANo s b bit) b bit
  stAForb (stRNo s a b) a b

private def stAddBlock3 (s : State) (a b d col : Nat) : State :=
  let bit := 1 <<< col
  let s := stUYes (stANo s a bit) a bit
  let s := stUYes (stANo s b bit) b bit
  let s := stUYes (stANo s d bit) d bit
  let s := stAForb (stRNo s a b) a b
  let s := stAForb (stRNo s a d) a d
  stAForb (stRNo s b d) b d

private def stSetYBit (s : State) (j : Nat) : State :=
  let bit := 1 <<< j
  let s := stUYes s 1 bit
  let s := stUYes s 2 bit
  let s := stUYes s 3 bit
  let s := stUYes s 4 bit
  let s := stUYes s 5 bit
  let s := stUYes s 6 bit
  stUYes s 7 bit

private def stSetYRdHi (s : State) (lo val : Nat) : State :=
  (List.range (8 - lo)).foldl (fun acc k => setRdHi acc (k + lo) val) s

private def stAddAEdge (s : State) (a b j : Nat) : State :=
  match addAEdge s a b j with
  | some s' => s'
  | none => s

private def u3BaseRYes : Nat :=
  (List.range 7).foldl (fun acc k => or12 acc 0 (k + 1)) 0

private def u3BaseRNo : Nat :=
  let r0 := (List.range 12).foldl (fun acc v => or12 acc v v) 0
  (List.range 4).foldl (fun acc k => or12 acc 0 (k + 8)) r0

private def u3BaseRdLo : Nat := set4 0 0 7

private def u3BaseRdHi : Nat :=
  let r0 := (List.range 12).foldl (fun acc v => set4 acc v 6) 0
  set4 r0 0 7

private def u3RawBase : State :=
  State.mk 1 7 4 u3BaseRYes u3BaseRNo
    (or6 0 0 0x07) (or6 0 0 0x38) 0 u3BaseRdLo u3BaseRdHi
    0 (or6 0 0 0x39) 0 0 0 0 []

private def mkU3BasePre : State :=
  stAddBlock3 u3RawBase 0 10 11 0

private def mkU3BaseS6Y : State :=
  stAddAEdge (stAddAEdge mkU3BasePre 0 8 1) 0 9 2

private def mkU3Base (b1 b2 : Bool) : State :=
  let s := stSetYRdHi mkU3BaseS6Y 1 5
  let s := if b1 then stSetYBit s 1 else stUYes s 8 0x38
  if b2 then stSetYBit s 2 else stUYes s 9 0x38

private def mkU3Y52 (b1 b2 : Bool) : State :=
  stSetYRdHi (stRNo (setRdLo (setRdLo (mkU3Base b1 b2) 1 5) 2 5) 1 2) 3 4

private def mkU3Y52_T12 (b1 b2 : Bool) : State :=
  stAddBlock2 (stSetYRdHi (setRdLo (setRdLo (mkU3Base b1 b2) 1 5) 2 5) 3 4) 1 2 3

private lemma addAEdge_u3_1 :
    addAEdge mkU3BasePre 0 8 1 = some (stAddAEdge mkU3BasePre 0 8 1) := by decide

private lemma addAEdge_u3_2 :
    addAEdge (stAddAEdge mkU3BasePre 0 8 1) 0 9 2 = some mkU3BaseS6Y := by decide

private lemma u3BaseRYes_iff (u v : Fin 12) :
    (get12 u3BaseRYes u.val).testBit v.val = true →
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 7) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 7) := by
  revert u v; decide

private lemma u3BaseRNo_iff (u v : Fin 12) :
    (get12 u3BaseRNo u.val).testBit v.val = true →
    u = v ∨ (u.val = 0 ∧ 8 ≤ v.val) ∨ (v.val = 0 ∧ 8 ≤ u.val) := by
  revert u v; decide

private lemma u3BaseRYes_sym (u v : Fin 12) :
    (get12 u3BaseRYes u.val).testBit v.val = (get12 u3BaseRYes v.val).testBit u.val := by
  revert u v; decide

private lemma u3BaseRNo_sym (u v : Fin 12) :
    (get12 u3BaseRNo u.val).testBit v.val = (get12 u3BaseRNo v.val).testBit u.val := by
  revert u v; decide

private lemma u3BaseRNo_diag (v : Fin 12) :
    (get12 u3BaseRNo v.val).testBit v.val = true := by
  revert v; decide

private lemma u3BaseUYes_iff (v : Fin 12) (j : Fin 6) :
    (get6 (or6 0 0 0x07) v.val).testBit j.val = true → v.val = 0 ∧ j.val < 3 := by
  revert v j; decide

private lemma u3BaseUNo_iff (v : Fin 12) (j : Fin 6) :
    (get6 (or6 0 0 0x38) v.val).testBit j.val = true → v.val = 0 ∧ 3 ≤ j.val := by
  revert v j; decide

private lemma u3BaseANo_iff (v : Fin 12) (j : Fin 6) :
    (get6 (or6 0 0 0x39) v.val).testBit j.val = true → v.val = 0 ∧ (j.val = 0 ∨ 3 ≤ j.val) := by
  revert v j; decide

private lemma u3BaseRdLo_eq (v : Fin 12) :
    get4 u3BaseRdLo v.val = if v.val = 0 then 7 else 0 := by
  revert v; decide

private lemma u3BaseRdHi_eq (v : Fin 12) :
    get4 u3BaseRdHi v.val = if v.val = 0 then 7 else 6 := by
  revert v; decide

private lemma snd_stAddBlock2 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} (hA : Valid c A)
    {s : State} (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {a b : Fin 12} {j : Fin 6} {T : ↑(Triples M)}
    (hTcol : c T = cmap j) (ha : vmap a ∈ T.1) (hb : vmap b ∈ T.1) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stAddBlock2 s a.val b.val j.val) := by
  have h1bit : ∀ (l : Fin 6), (1 <<< j.val).testBit l.val = true → l = j := by
    intro l hl; revert hl; fin_cases l <;> fin_cases j <;> decide
  have hano : ∀ (x : Fin 12), vmap x ∈ T.1 → ∀ (l : Fin 6),
      (1 <<< j.val).testBit l.val = true → cmap l ∉ pc A (vmap x) := by
    intro x hx l hl hpc
    have hlj := h1bit l hl; subst hlj
    obtain ⟨p, hpA, hxp, hpl⟩ := mem_pc.mp hpc
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTcol.trans hpl.symm)) hx hxp
  have huyes : ∀ (x : Fin 12), vmap x ∈ T.1 → ∀ (l : Fin 6),
      (1 <<< j.val).testBit l.val = true → cmap l ∈ used c A (vmap x) := by
    intro x hx l hl
    have hlj := h1bit l hl; subst hlj
    exact mem_union_left _ (mem_tc.mpr ⟨T, hx, hTcol⟩)
  have hs := Snd.orUYes_sound (Snd.orANo_sound hs (a := a) (bits := 1 <<< j.val) (hano a ha)) (a := a) (bits := 1 <<< j.val) (huyes a ha)
  have hs := Snd.orUYes_sound (Snd.orANo_sound hs (a := b) (bits := 1 <<< j.val) (hano b hb)) (a := b) (bits := 1 <<< j.val) (huyes b hb)
  have hs := Snd.orRNo_sound hs (a := a) (b := b) (block_no_pair_edge hL hM ha hb)
  exact Snd.orAForb_sound hs (a := a) (b := b) (block_no_assign_edge hL hM hA ha hb)

private lemma snd_stAddBlock3 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} (hA : Valid c A)
    {s : State} (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {a b d : Fin 12} {j : Fin 6} {T : ↑(Triples M)}
    (hTcol : c T = cmap j) (ha : vmap a ∈ T.1) (hb : vmap b ∈ T.1) (hd : vmap d ∈ T.1) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stAddBlock3 s a.val b.val d.val j.val) := by
  have h1bit : ∀ (l : Fin 6), (1 <<< j.val).testBit l.val = true → l = j := by
    intro l hl; revert hl; fin_cases l <;> fin_cases j <;> decide
  have hano : ∀ (x : Fin 12), vmap x ∈ T.1 → ∀ (l : Fin 6),
      (1 <<< j.val).testBit l.val = true → cmap l ∉ pc A (vmap x) := by
    intro x hx l hl hpc
    have hlj := h1bit l hl; subst hlj
    obtain ⟨p, hpA, hxp, hpl⟩ := mem_pc.mp hpc
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hTcol.trans hpl.symm)) hx hxp
  have huyes : ∀ (x : Fin 12), vmap x ∈ T.1 → ∀ (l : Fin 6),
      (1 <<< j.val).testBit l.val = true → cmap l ∈ used c A (vmap x) := by
    intro x hx l hl
    have hlj := h1bit l hl; subst hlj
    exact mem_union_left _ (mem_tc.mpr ⟨T, hx, hTcol⟩)
  have hs := Snd.orUYes_sound (Snd.orANo_sound hs (a := a) (bits := 1 <<< j.val) (hano a ha)) (a := a) (bits := 1 <<< j.val) (huyes a ha)
  have hs := Snd.orUYes_sound (Snd.orANo_sound hs (a := b) (bits := 1 <<< j.val) (hano b hb)) (a := b) (bits := 1 <<< j.val) (huyes b hb)
  have hs := Snd.orUYes_sound (Snd.orANo_sound hs (a := d) (bits := 1 <<< j.val) (hano d hd)) (a := d) (bits := 1 <<< j.val) (huyes d hd)
  have hs := Snd.orAForb_sound (Snd.orRNo_sound hs (a := a) (b := b) (block_no_pair_edge hL hM ha hb)) (a := a) (b := b) (block_no_assign_edge hL hM hA ha hb)
  have hs := Snd.orAForb_sound (Snd.orRNo_sound hs (a := a) (b := d) (block_no_pair_edge hL hM ha hd)) (a := a) (b := d) (block_no_assign_edge hL hM hA ha hd)
  exact Snd.orAForb_sound (Snd.orRNo_sound hs (a := b) (b := d) (block_no_pair_edge hL hM hb hd)) (a := b) (b := d) (block_no_assign_edge hL hM hA hb hd)

private lemma snd_stSetYBit {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign}
    {s : State} (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {j : Fin 6} (hY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → cmap j ∈ used c A (vmap k)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stSetYBit s j.val) := by
  have h1bit : ∀ (l : Fin 6), (1 <<< j.val).testBit l.val = true → l = j := by
    intro l hl; revert hl; fin_cases l <;> fin_cases j <;> decide
  have hgo : ∀ (k : Fin 12), 1 ≤ k.val → k.val ≤ 7 →
      ∀ (l : Fin 6), (1 <<< j.val).testBit l.val = true → cmap l ∈ used c A (vmap k) := by
    intro k hk1 hk7 l hl; have hlj := h1bit l hl; subst hlj; exact hY k hk1 hk7
  have hs := Snd.orUYes_sound hs (a := 1) (bits := 1 <<< j.val) (hgo 1 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 2) (bits := 1 <<< j.val) (hgo 2 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 3) (bits := 1 <<< j.val) (hgo 3 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 4) (bits := 1 <<< j.val) (hgo 4 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 5) (bits := 1 <<< j.val) (hgo 5 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 6) (bits := 1 <<< j.val) (hgo 6 (by decide) (by decide))
  exact Snd.orUYes_sound hs (a := 7) (bits := 1 <<< j.val) (hgo 7 (by decide) (by decide))

private lemma snd_stSetYRdHi_1 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign}
    {s : State} (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {val : Nat} (hY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → rdeg M A (vmap k) ≤ val) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stSetYRdHi s 1 val) := by
  dsimp only [stSetYRdHi, List.range, List.range.loop, List.foldl]
  have hs := Snd.setRdHi_sound hs (a := 1) (val := val) (hY 1 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 2) (val := val) (hY 2 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 3) (val := val) (hY 3 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 4) (val := val) (hY 4 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 5) (val := val) (hY 5 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 6) (val := val) (hY 6 (by decide) (by decide))
  exact Snd.setRdHi_sound hs (a := 7) (val := val) (hY 7 (by decide) (by decide))

private lemma snd_stSetYRdHi_2 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign}
    {s : State} (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {val : Nat} (hY : ∀ k : Fin 12, 2 ≤ k.val → k.val ≤ 7 → rdeg M A (vmap k) ≤ val) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stSetYRdHi s 2 val) := by
  dsimp only [stSetYRdHi, List.range, List.range.loop, List.foldl]
  have hs := Snd.setRdHi_sound hs (a := 2) (val := val) (hY 2 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 3) (val := val) (hY 3 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 4) (val := val) (hY 4 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 5) (val := val) (hY 5 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 6) (val := val) (hY 6 (by decide) (by decide))
  exact Snd.setRdHi_sound hs (a := 7) (val := val) (hY 7 (by decide) (by decide))

private lemma snd_stSetYRdHi_3 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign}
    {s : State} (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {val : Nat} (hY : ∀ k : Fin 12, 3 ≤ k.val → k.val ≤ 7 → rdeg M A (vmap k) ≤ val) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stSetYRdHi s 3 val) := by
  dsimp only [stSetYRdHi, List.range, List.range.loop, List.foldl]
  have hs := Snd.setRdHi_sound hs (a := 3) (val := val) (hY 3 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 4) (val := val) (hY 4 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 5) (val := val) (hY 5 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 6) (val := val) (hY 6 (by decide) (by decide))
  exact Snd.setRdHi_sound hs (a := 7) (val := val) (hY 7 (by decide) (by decide))

private lemma exists_cmap_u3 {M : S} {c : Paint M 6} {A : Assign} {x0 : V}
    (hu0 : (used c A x0).card = 3)
    {c0 c1 c2 : I} (hc0 : c0 ∈ used c A x0) (hc1 : c1 ∈ used c A x0) (hc2 : c2 ∈ used c A x0)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    ∃ cmap : Fin 6 ≃ I,
      cmap 0 = c0 ∧ cmap 1 = c1 ∧ cmap 2 = c2 ∧
      (∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0) ∧
      (∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) := by
  let U := used c A x0
  let F := (univ : Finset I) \ U
  have hF3 : F.card = 3 := by
    have hc' := card_sdiff_add_card_eq_card (subset_univ U)
    rw [hu0, card_univ, Fintype.card_fin] at hc'; change F.card + 3 = 6 at hc'; omega
  obtain ⟨f3, f4, f5, hf34, hf35, hf45, hFeq⟩ := card_eq_three.mp hF3
  have hf3 : f3 ∈ F := hFeq ▸ mem_insert_self _ _
  have hf4 : f4 ∈ F := hFeq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hf5 : f5 ∈ F := hFeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hUeq : U = {c0, c1, c2} := (eq_of_subset_of_card_le
    (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
    (by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hu0])).symm
  have hdisj : ∀ u ∈ U, ∀ f ∈ F, u ≠ f := fun u hu f hf h => (mem_sdiff.mp hf).2 (h ▸ hu)
  let fn : Fin 6 → I := fun j =>
    match j.val with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => f3 | 4 => f4 | _ => f5
  have hinj : Function.Injective fn := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [fn] at hab
    all_goals first
      | rfl
      | exact (h01 hab).elim | exact (h01 hab.symm).elim
      | exact (h02 hab).elim | exact (h02 hab.symm).elim
      | exact (h12 hab).elim | exact (h12 hab.symm).elim
      | exact (hf34 hab).elim | exact (hf34 hab.symm).elim
      | exact (hf35 hab).elim | exact (hf35 hab.symm).elim
      | exact (hf45 hab).elim | exact (hf45 hab.symm).elim
      | exact (hdisj _ hc0 _ hf3 hab).elim | exact (hdisj _ hc0 _ hf3 hab.symm).elim
      | exact (hdisj _ hc0 _ hf4 hab).elim | exact (hdisj _ hc0 _ hf4 hab.symm).elim
      | exact (hdisj _ hc0 _ hf5 hab).elim | exact (hdisj _ hc0 _ hf5 hab.symm).elim
      | exact (hdisj _ hc1 _ hf3 hab).elim | exact (hdisj _ hc1 _ hf3 hab.symm).elim
      | exact (hdisj _ hc1 _ hf4 hab).elim | exact (hdisj _ hc1 _ hf4 hab.symm).elim
      | exact (hdisj _ hc1 _ hf5 hab).elim | exact (hdisj _ hc1 _ hf5 hab.symm).elim
      | exact (hdisj _ hc2 _ hf3 hab).elim | exact (hdisj _ hc2 _ hf3 hab.symm).elim
      | exact (hdisj _ hc2 _ hf4 hab).elim | exact (hdisj _ hc2 _ hf4 hab.symm).elim
      | exact (hdisj _ hc2 _ hf5 hab).elim | exact (hdisj _ hc2 _ hf5 hab.symm).elim
  let cmap : Fin 6 ≃ I := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)
  refine ⟨cmap, rfl, rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j <;> simp_all [cmap, fn]
  · fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · exact (mem_sdiff.mp hf3).2
    · exact (mem_sdiff.mp hf4).2
    · exact (mem_sdiff.mp hf5).2

private lemma exists_vmap_u3_W {M : S} {A : Assign} {x0 w8 w9 w10 w11 : V}
    (hrx0 : rdeg M A x0 = 7)
    (hw8 : w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hw9 : w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hw10 : w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hw11 : w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (h89 : w8 ≠ w9) (h810 : w8 ≠ w10) (h811 : w8 ≠ w11)
    (h910 : w9 ≠ w10) (h911 : w9 ≠ w11) (h1011 : w10 ≠ w11) :
    ∃ vmap : Fin 12 ≃ V,
      vmap 0 = x0 ∧ vmap 8 = w8 ∧ vmap 9 = w9 ∧ vmap 10 = w10 ∧ vmap 11 = w11 ∧
      (∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0) := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hW4_v : W.card = 4 := by
    have hc' := card_sdiff_add_card_eq_card (subset_univ (insert x0 Y))
    rw [card_insert_of_notMem (not_self_nb h2E x0), hY7, card_univ, Fintype.card_fin] at hc'
    change W.card + (7 + 1) = 12 at hc'; omega
  obtain ⟨v0, hv0, hvY0, hvW0⟩ := exists_vmap_1_7 (x0 := x0) (Y := Y) (W := W)
    (not_self_nb h2E x0) (fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _))
    (disjoint_left.mpr fun z hzY hzW => (mem_sdiff.mp hzW).2 (mem_insert_of_mem hzY)) hY7 hW4_v
  have hW_idx : ∀ w ∈ W, ∃ k : Fin 12, 8 ≤ k.val ∧ v0 k = w := fun w hw => by
    refine ⟨v0.symm w, ?_, v0.apply_symm_apply w⟩
    by_contra! hlt
    have hcases : (v0.symm w).val = 0 ∨ (1 ≤ (v0.symm w).val ∧ (v0.symm w).val ≤ 7) := by omega
    rcases hcases with h0 | ⟨h1, h7⟩
    · have : v0.symm w = 0 := Fin.ext h0
      have : w = x0 := by rw [← v0.apply_symm_apply w, this, hv0]
      exact (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl this))
    · have : w ∈ Y := by rw [← v0.apply_symm_apply w]; exact hvY0 _ h1 h7
      exact (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inr this))
  have hW_fin : ∀ (k : Fin 12), 8 ≤ k.val → v0 k = w8 ∨ v0 k = w9 ∨ v0 k = w10 ∨ v0 k = w11 := fun k hk => by
    have hW4 : W.card = 4 := by
      have hc' := card_sdiff_add_card_eq_card (subset_univ (insert x0 Y))
      rw [card_insert_of_notMem (not_self_nb h2E x0), hY7, card_univ, Fintype.card_fin] at hc'
      change W.card + (7 + 1) = 12 at hc'; omega
    have hWeq : W = {w8, w9, w10, w11} := (eq_of_subset_of_card_le
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      (by rw [card_insert_of_notMem (by simp [h89, h810, h811]), card_insert_of_notMem (by simp [h910, h911]),
              card_pair h1011, hW4])).symm
    have hmem : v0 k ∈ W := hvW0 k hk
    rw [hWeq] at hmem; simpa only [mem_insert, mem_singleton] using hmem
  obtain ⟨k8, hk8, hvk8⟩ := hW_idx w8 hw8
  obtain ⟨k9, hk9, hvk9⟩ := hW_idx w9 hw9
  obtain ⟨k10, hk10, hvk10⟩ := hW_idx w10 hw10
  obtain ⟨k11, hk11, hvk11⟩ := hW_idx w11 hw11
  let fn : Fin 12 → Fin 12 := fun i =>
    if i.val < 8 then i
    else if i.val = 8 then k8
    else if i.val = 9 then k9
    else if i.val = 10 then k10
    else k11
  have hinj : Function.Injective fn := by
    intro a b hab
    have hlt8 : ∀ x : Fin 12, x.val < 8 → fn x = x := fun x hx => if_pos hx
    have hge8 : ∀ x : Fin 12, 8 ≤ x.val → 8 ≤ (fn x).val := fun x hx => by
      dsimp only [fn]; rw [if_neg (by omega)]
      split_ifs <;> assumption
    by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
    · rw [hlt8 a ha, hlt8 b hb] at hab; exact hab
    · have h1 := hge8 b (by omega); rw [← hab, hlt8 a ha] at h1; omega
    · have h1 := hge8 a (by omega); rw [hab, hlt8 b hb] at h1; omega
    · have hav : a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 := by omega
      have hbv : b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 := by omega
      have hfn8 : ∀ x : Fin 12, x.val = 8 → fn x = k8 := fun x hx => by dsimp only [fn]; rw [if_neg (by omega), if_pos hx]
      have hfn9 : ∀ x : Fin 12, x.val = 9 → fn x = k9 := fun x hx => by dsimp only [fn]; rw [if_neg (by omega), if_neg (by omega), if_pos hx]
      have hfn10 : ∀ x : Fin 12, x.val = 10 → fn x = k10 := fun x hx => by dsimp only [fn]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hx]
      have hfn11 : ∀ x : Fin 12, x.val = 11 → fn x = k11 := fun x hx => by dsimp only [fn]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rcases hav with h1 | h1 | h1 | h1 <;> rcases hbv with h2 | h2 | h2 | h2
      · exact Fin.ext (by omega)
      · exact (h89 (by rw [← hvk8, ← hvk9, ← hfn8 a h1, ← hfn9 b h2, hab])).elim
      · exact (h810 (by rw [← hvk8, ← hvk10, ← hfn8 a h1, ← hfn10 b h2, hab])).elim
      · exact (h811 (by rw [← hvk8, ← hvk11, ← hfn8 a h1, ← hfn11 b h2, hab])).elim
      · exact (h89.symm (by rw [← hvk9, ← hvk8, ← hfn9 a h1, ← hfn8 b h2, hab])).elim
      · exact Fin.ext (by omega)
      · exact (h910 (by rw [← hvk9, ← hvk10, ← hfn9 a h1, ← hfn10 b h2, hab])).elim
      · exact (h911 (by rw [← hvk9, ← hvk11, ← hfn9 a h1, ← hfn11 b h2, hab])).elim
      · exact (h810.symm (by rw [← hvk10, ← hvk8, ← hfn10 a h1, ← hfn8 b h2, hab])).elim
      · exact (h910.symm (by rw [← hvk10, ← hvk9, ← hfn10 a h1, ← hfn9 b h2, hab])).elim
      · exact Fin.ext (by omega)
      · exact (h1011 (by rw [← hvk10, ← hvk11, ← hfn10 a h1, ← hfn11 b h2, hab])).elim
      · exact (h811.symm (by rw [← hvk11, ← hvk8, ← hfn11 a h1, ← hfn8 b h2, hab])).elim
      · exact (h911.symm (by rw [← hvk11, ← hvk9, ← hfn11 a h1, ← hfn9 b h2, hab])).elim
      · exact (h1011.symm (by rw [← hvk11, ← hvk10, ← hfn11 a h1, ← hfn10 b h2, hab])).elim
      · exact Fin.ext (by omega)
  let σ : Fin 12 ≃ Fin 12 := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)
  let vmap := σ.trans v0
  refine ⟨vmap, ?_, ?_, ?_, ?_, ?_, fun k hk1 hk7 => ?_⟩
  · change v0 (fn 0) = x0; simp [fn, hv0]
  · change v0 (fn 8) = w8; simp [fn, hvk8]
  · change v0 (fn 9) = w9; simp [fn, hvk9]
  · change v0 (fn 10) = w10; simp [fn, hvk10]
  · change v0 (fn 11) = w11; simp [fn, hvk11]
  · change v0 (fn k) ∈ Y; dsimp only [fn]; rw [if_pos (by omega)]; exact hvY0 k hk1 hk7

private lemma swap_y1 {Y : B} {v0 : Fin 12 ≃ V}
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → v0 k ∈ Y)
    {y1 : V} (hy1 : y1 ∈ Y) (hy1_ne0 : y1 ≠ v0 0)
    (hy1_neW : ∀ k : Fin 12, 8 ≤ k.val → y1 ≠ v0 k) :
    ∃ vmap : Fin 12 ≃ V,
      vmap 0 = v0 0 ∧ vmap 1 = y1 ∧
      (∀ k : Fin 12, 8 ≤ k.val → vmap k = v0 k) ∧
      (∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ Y) := by
  let i1 := v0.symm y1
  have hi1_range : 1 ≤ i1.val ∧ i1.val ≤ 7 := by
    constructor
    · by_contra! h0
      have h0' : i1 = 0 := Fin.ext (by omega)
      exact hy1_ne0 (by rw [← v0.apply_symm_apply y1]; change v0 i1 = v0 0; rw [h0'])
    · by_contra! h8
      exact hy1_neW i1 (by omega) (v0.apply_symm_apply y1).symm
  let σ := Equiv.swap (1 : Fin 12) i1
  let vmap := σ.trans v0
  refine ⟨vmap, ?_, ?_, fun k hk8 => ?_, fun k hk1 hk7 => ?_⟩
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (fun h => by rw [← h] at hi1_range; omega)]
  · dsimp only [vmap, σ, Equiv.trans_apply]; rw [Equiv.swap_apply_left]; exact v0.apply_symm_apply y1
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hk8; omega) (fun h => by rw [h] at hk8; omega)]
  · dsimp only [vmap, σ, Equiv.trans_apply]
    by_cases h1 : k = 1
    · subst h1; rw [Equiv.swap_apply_left]; exact v0.apply_symm_apply y1 ▸ hy1
    · by_cases h2 : k = i1
      · subst h2; rw [Equiv.swap_apply_right]; exact hvY 1 (by decide) (by decide)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hvY k hk1 hk7

private lemma swap_y2 {Y : B} {v0 : Fin 12 ≃ V}
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → v0 k ∈ Y)
    {y1 y2 : V} (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (h12 : y1 ≠ y2)
    (hy1_ne0 : y1 ≠ v0 0) (hy1_neW : ∀ k : Fin 12, 8 ≤ k.val → y1 ≠ v0 k)
    (hy2_ne0 : y2 ≠ v0 0) (hy2_neW : ∀ k : Fin 12, 8 ≤ k.val → y2 ≠ v0 k) :
    ∃ vmap : Fin 12 ≃ V,
      vmap 0 = v0 0 ∧ vmap 1 = y1 ∧ vmap 2 = y2 ∧
      (∀ k : Fin 12, 8 ≤ k.val → vmap k = v0 k) ∧
      (∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ Y) := by
  obtain ⟨v1, hv1_0, hv1_1, hv1_W, hv1_Y⟩ := swap_y1 hvY hy1 hy1_ne0 hy1_neW
  let i2 := v1.symm y2
  have hi2_range : 2 ≤ i2.val ∧ i2.val ≤ 7 := by
    have hne0 : i2 ≠ 0 := fun h => hy2_ne0 (by rw [← v1.apply_symm_apply y2]; change v1 i2 = v0 0; rw [h, hv1_0])
    have hne1 : i2 ≠ 1 := fun h => h12.symm (by rw [← v1.apply_symm_apply y2]; change v1 i2 = y1; rw [h, hv1_1])
    have hle7 : i2.val ≤ 7 := by
      by_contra! h8
      exact hy2_neW i2 (by omega) (by rw [← hv1_W i2 (by omega), v1.apply_symm_apply y2])
    exact ⟨by have := Fin.val_ne_of_ne hne0; have := Fin.val_ne_of_ne hne1; omega, hle7⟩
  let σ := Equiv.swap (2 : Fin 12) i2
  let vmap := σ.trans v1
  refine ⟨vmap, ?_, ?_, ?_, fun k hk8 => ?_, fun k hk1 hk7 => ?_⟩
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (fun h => by rw [← h] at hi2_range; omega), hv1_0]
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (fun h => by rw [← h] at hi2_range; omega), hv1_1]
  · dsimp only [vmap, σ, Equiv.trans_apply]; rw [Equiv.swap_apply_left]; exact v1.apply_symm_apply y2
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hk8; omega) (fun h => by rw [h] at hk8; omega), hv1_W k hk8]
  · dsimp only [vmap, σ, Equiv.trans_apply]
    by_cases h1 : k = 2
    · subst h1; rw [Equiv.swap_apply_left]; exact v1.apply_symm_apply y2 ▸ hy2
    · by_cases h2 : k = i2
      · subst h2; rw [Equiv.swap_apply_right]; exact hv1_Y 2 (by decide) (by decide)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv1_Y k hk1 hk7

private lemma swap_y3 {Y : B} {v0 : Fin 12 ≃ V}
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → v0 k ∈ Y)
    {y1 y2 y3 : V} (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (hy3 : y3 ∈ Y)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (hy1_ne0 : y1 ≠ v0 0) (hy1_neW : ∀ k : Fin 12, 8 ≤ k.val → y1 ≠ v0 k)
    (hy2_ne0 : y2 ≠ v0 0) (hy2_neW : ∀ k : Fin 12, 8 ≤ k.val → y2 ≠ v0 k)
    (hy3_ne0 : y3 ≠ v0 0) (hy3_neW : ∀ k : Fin 12, 8 ≤ k.val → y3 ≠ v0 k) :
    ∃ vmap : Fin 12 ≃ V,
      vmap 0 = v0 0 ∧ vmap 1 = y1 ∧ vmap 2 = y2 ∧ vmap 3 = y3 ∧
      (∀ k : Fin 12, 8 ≤ k.val → vmap k = v0 k) ∧
      (∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ Y) := by
  obtain ⟨v2, hv2_0, hv2_1, hv2_2, hv2_W, hv2_Y⟩ := swap_y2 hvY hy1 hy2 h12 hy1_ne0 hy1_neW hy2_ne0 hy2_neW
  let i3 := v2.symm y3
  have hi3_range : 3 ≤ i3.val ∧ i3.val ≤ 7 := by
    have hne0 : i3 ≠ 0 := fun h => hy3_ne0 (by rw [← v2.apply_symm_apply y3]; change v2 i3 = v0 0; rw [h, hv2_0])
    have hne1 : i3 ≠ 1 := fun h => h13.symm (by rw [← v2.apply_symm_apply y3]; change v2 i3 = y1; rw [h, hv2_1])
    have hne2 : i3 ≠ 2 := fun h => h23.symm (by rw [← v2.apply_symm_apply y3]; change v2 i3 = y2; rw [h, hv2_2])
    have hle7 : i3.val ≤ 7 := by
      by_contra! h8
      exact hy3_neW i3 (by omega) (by rw [← hv2_W i3 (by omega), v2.apply_symm_apply y3])
    exact ⟨by have := Fin.val_ne_of_ne hne0; have := Fin.val_ne_of_ne hne1; have := Fin.val_ne_of_ne hne2; omega, hle7⟩
  let σ := Equiv.swap (3 : Fin 12) i3
  let vmap := σ.trans v2
  refine ⟨vmap, ?_, ?_, ?_, ?_, fun k hk8 => ?_, fun k hk1 hk7 => ?_⟩
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (fun h => by rw [← h] at hi3_range; omega), hv2_0]
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (fun h => by rw [← h] at hi3_range; omega), hv2_1]
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (fun h => by rw [← h] at hi3_range; omega), hv2_2]
  · dsimp only [vmap, σ, Equiv.trans_apply]; rw [Equiv.swap_apply_left]; exact v2.apply_symm_apply y3
  · dsimp only [vmap, σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hk8; omega) (fun h => by rw [h] at hk8; omega), hv2_W k hk8]
  · dsimp only [vmap, σ, Equiv.trans_apply]
    by_cases h1 : k = 3
    · subst h1; rw [Equiv.swap_apply_left]; exact v2.apply_symm_apply y3 ▸ hy3
    · by_cases h2 : k = i3
      · subst h2; rw [Equiv.swap_apply_right]; exact hv2_Y 3 (by decide) (by decide)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv2_Y k hk1 hk7

private lemma snd_u3RawBase {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7) (hu0min : u0MinProp M c A x0)
    (hu0 : (used c A x0).card = 3)
    {T0 : ↑(Triples M)} (hxT0 : x0 ∈ T0.1)
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I}
    (hv0 : vmap 0 = x0)
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0)
    (hvW : ∀ k : Fin 12, 8 ≤ k.val → vmap k ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hcm0 : cmap 0 = c T0)
    (hcU : ∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0)
    (hcF : ∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) :
    Snd hL hM hc 7 4 1 vmap cmap A u3RawBase := by
  have h2E : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hS7_eq : univ.filter (fun v : V => rdeg M A v = 7) = {x0} := by
    obtain ⟨w, hw⟩ := card_eq_one.mp hS7eq1
    have hxm : x0 ∈ ({w} : B) := hw ▸ mem_filter.mpr ⟨mem_univ _, hrx0⟩
    rw [← mem_singleton.mp hxm] at hw; exact hw
  have hle6_ne : ∀ v : V, v ≠ x0 → rdeg M A v ≤ 6 := fun v hv => by
    have h7 := hle7_all A hA (le_refl _) v
    have hne7 : rdeg M A v ≠ 7 := fun h => by
      have : v ∈ ({x0} : B) := hS7_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
      exact hv (mem_singleton.mp this)
    omega
  have hget4_0 : ∀ v : Fin 12, get4 0 v.val = 0 := by intro v; revert v; decide
  have hget6_0 : ∀ (v : Fin 12) (j : Fin 6), (get6 0 v.val).testBit j.val = false := by intro v j; revert v j; decide
  have hget12_0 : ∀ (u v : Fin 12), (get12 0 u.val).testBit v.val = false := by intro u v; revert u v; decide
  have hcap8_0 : ∀ v : Fin 12, (0 : Nat).testBit v.val = false := by intro v; revert v; decide
  have hrdHi_le7 : ∀ v : Fin 12, get4 u3BaseRdHi v.val ≤ 7 := by intro v; revert v; decide
  have hac_eq : ∀ v : Fin 12, get4 0 v.val = popc6 (get6 0 v.val) := by
    intro v; revert v; decide
  refine Snd.mk hA hmin (hle7_all A hA (le_refl _)) (by omega)
    (fun y w col _ he hcol hp => by
      rw [hv0] at he hcol
      have h := hminU0_of_u0Min hc hA hmin hle7_all hS7eq1 hrx0 hu0min he hcol hp
      rw [hu0] at h; omega)
    rfl (le_refl 1) rfl rfl
    (fun u v hbit => by
      rcases u3BaseRYes_iff u v hbit with ⟨h0, h1, h7⟩ | ⟨h0, h1, h7⟩
      · have : u = 0 := Fin.ext h0; subst this; rw [hv0]; exact mem_nb.mp (hvY v h1 h7)
      · have : v = 0 := Fin.ext h0; subst this; rw [hv0, Finset.pair_comm]; exact mem_nb.mp (hvY u h1 h7))
    (fun u v hbit => by
      rcases u3BaseRNo_iff u v hbit with rfl | ⟨h0, h8⟩ | ⟨h0, h8⟩
      · exact fun h => not_self_nb h2E (vmap u) (mem_nb.mpr h)
      · have : u = 0 := Fin.ext h0; subst this; rw [hv0]
        exact fun h => (mem_sdiff.mp (hvW v h8)).2 (mem_insert.mpr (Or.inr (mem_nb.mpr h)))
      · have : v = 0 := Fin.ext h0; subst this; rw [hv0, Finset.pair_comm]
        exact fun h => (mem_sdiff.mp (hvW u h8)).2 (mem_insert.mpr (Or.inr (mem_nb.mpr h))))
    u3BaseRYes_sym u3BaseRNo_sym u3BaseRNo_diag
    (fun v j hbit => by
      obtain ⟨h0, hlt3⟩ := u3BaseUYes_iff v j hbit
      have : v = 0 := Fin.ext h0; subst this; rw [hv0]; exact hcU j hlt3)
    (fun v j hbit => by
      obtain ⟨h0, hge3⟩ := u3BaseUNo_iff v j hbit
      have : v = 0 := Fin.ext h0; subst this; rw [hv0]; exact hcF j hge3)
    (fun v => by change get4 0 v.val ≤ _; rw [hget4_0 v]; exact Nat.zero_le _)
    (fun v => by
      change get4 u3BaseRdLo v.val ≤ _; rw [u3BaseRdLo_eq]
      split_ifs with h0
      · have : v = 0 := Fin.ext h0; subst this; rw [hv0, hrx0]
      · exact Nat.zero_le _)
    (fun v => by
      change rdeg M A (vmap v) ≤ get4 u3BaseRdHi v.val; rw [u3BaseRdHi_eq]
      split_ifs with h0
      · have : v = 0 := Fin.ext h0; subst this; rw [hv0, hrx0]
      · exact hle6_ne (vmap v) (fun h => h0 (by have := vmap.injective (h.trans hv0.symm); rw [this]; rfl)))
    hrdHi_le7
    (fun v j h => Bool.noConfusion ((hget6_0 v j).symm.trans h))
    (fun v j h => Bool.noConfusion ((hget6_0 v j).symm.trans h))
    (fun v j hbit => by
      obtain ⟨h0, hcases⟩ := u3BaseANo_iff v j hbit
      have : v = 0 := Fin.ext h0; subst this; rw [hv0]
      rcases hcases with hj0 | hge3
      · have : j = 0 := Fin.ext hj0; subst this; rw [hcm0]
        intro hpc
        obtain ⟨p, hpA, hxp, hpl⟩ := mem_pc.mp hpc
        exact disjoint_left.mp ((hA.1 p hpA).2 T0 hpl.symm) hxT0 hxp
      · exact fun hpc => hcF j hge3 (mem_union_right _ hpc))
    (fun u v h => Bool.noConfusion ((hget12_0 u v).symm.trans h))
    (fun u v h => Bool.noConfusion ((hget12_0 u v).symm.trans h))
    (fun u v => by change (get12 0 u.val).testBit v.val = (get12 0 v.val).testBit u.val; rw [hget12_0 u v, hget12_0 v u])
    (fun u v h => Bool.noConfusion ((hget12_0 u v).symm.trans h))
    (fun u v => by change (get12 0 u.val).testBit v.val = (get12 0 v.val).testBit u.val; rw [hget12_0 u v, hget12_0 v u])
    hac_eq
    (fun v h => Bool.noConfusion ((hcap8_0 v).symm.trans h))
    (fun _ h => nomatch h)
    List.nodup_nil

private lemma snd_mkU3BaseS6Y {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 w8 w9 w10 w11 : V} (hrx0 : rdeg M A x0 = 7) (hu0min : u0MinProp M c A x0)
    (hu0 : (used c A x0).card = 3)
    {T0 : ↑(Triples M)} (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    {c1 c2 : I} (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I}
    (hv0 : vmap 0 = x0) (hv8 : vmap 8 = w8) (hv9 : vmap 9 = w9) (hv10 : vmap 10 = w10) (hv11 : vmap 11 = w11)
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0)
    (hvW : ∀ k : Fin 12, 8 ≤ k.val → vmap k ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hcm0 : cmap 0 = c T0) (hcm1 : cmap 1 = c1) (hcm2 : cmap 2 = c2)
    (hcU : ∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0)
    (hcF : ∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) :
    Snd hL hM hc 7 4 1 vmap cmap A mkU3BaseS6Y := by
  have hs := snd_u3RawBase hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0min hu0 hxT0 hv0 hvY hvW hcm0 hcU hcF
  have hs := snd_stAddBlock3 hA hs (a := 0) (b := 10) (d := 11) (j := 0) (T := T0) hcm0.symm
    (hv0 ▸ hxT0) (hv10 ▸ hw10T0) (hv11 ▸ hw11T0)
  have hs := Snd.addAEdge_sound hs (a := 0) (b := 8) (j := 1) (by rw [hv0, hv8, hcm1]; exact hA8) addAEdge_u3_1
  exact Snd.addAEdge_sound hs (a := 0) (b := 9) (j := 2) (by rw [hv0, hv9, hcm2]; exact hA9) addAEdge_u3_2

private lemma snd_mkU3Base {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 w8 w9 w10 w11 : V} (hrx0 : rdeg M A x0 = 7) (hu0min : u0MinProp M c A x0)
    (hu0 : (used c A x0).card = 3)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    {T0 : ↑(Triples M)} (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    {c1 c2 : I} (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    {b1 b2 : Bool}
    (hb1 : if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8))
    (hb2 : if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9))
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I}
    (hv0 : vmap 0 = x0) (hv8 : vmap 8 = w8) (hv9 : vmap 9 = w9) (hv10 : vmap 10 = w10) (hv11 : vmap 11 = w11)
    (hvY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0)
    (hvW : ∀ k : Fin 12, 8 ≤ k.val → vmap k ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hcm0 : cmap 0 = c T0) (hcm1 : cmap 1 = c1) (hcm2 : cmap 2 = c2)
    (hcU : ∀ j : Fin 6, j.val < 3 → cmap j ∈ used c A x0)
    (hcF : ∀ j : Fin 6, 3 ≤ j.val → cmap j ∉ used c A x0) :
    Snd hL hM hc 7 4 1 vmap cmap A (mkU3Base b1 b2) := by
  have hs := snd_mkU3BaseS6Y hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0min hu0 hxT0 hw10T0 hw11T0
    hA8 hA9 hv0 hv8 hv9 hv10 hv11 hvY hvW hcm0 hcm1 hcm2 hcU hcF
  have hs := snd_stSetYRdHi_1 hs (val := 5) (fun k hk1 hk7 => hYle5 _ (hvY k hk1 hk7))
  have hge3_of_38 : ∀ j : Fin 6, (0x38 : Nat).testBit j.val = true → 3 ≤ j.val := by
    intro j hj; revert hj; fin_cases j <;> decide
  dsimp only [mkU3Base]
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 ⊢
  · have hs := Snd.orUYes_sound hs (a := 8) (bits := 0x38) (fun j hj => by
      rw [hv8]; exact hb1 (mem_sdiff.mpr ⟨mem_univ _, hcF j (hge3_of_38 j hj)⟩))
    exact Snd.orUYes_sound hs (a := 9) (bits := 0x38) (fun j hj => by
      rw [hv9]; exact hb2 (mem_sdiff.mpr ⟨mem_univ _, hcF j (hge3_of_38 j hj)⟩))
  · have hs := Snd.orUYes_sound hs (a := 8) (bits := 0x38) (fun j hj => by
      rw [hv8]; exact hb1 (mem_sdiff.mpr ⟨mem_univ _, hcF j (hge3_of_38 j hj)⟩))
    exact snd_stSetYBit hs (j := 2) (fun k hk1 hk7 => by rw [hcm2]; exact hb2 _ (hvY k hk1 hk7))
  · have hs := snd_stSetYBit hs (j := 1) (fun k hk1 hk7 => by rw [hcm1]; exact hb1 _ (hvY k hk1 hk7))
    exact Snd.orUYes_sound hs (a := 9) (bits := 0x38) (fun j hj => by
      rw [hv9]; exact hb2 (mem_sdiff.mpr ⟨mem_univ _, hcF j (hge3_of_38 j hj)⟩))
  · have hs := snd_stSetYBit hs (j := 1) (fun k hk1 hk7 => by rw [hcm1]; exact hb1 _ (hvY k hk1 hk7))
    exact snd_stSetYBit hs (j := 2) (fun k hk1 hk7 => by rw [hcm2]; exact hb2 _ (hvY k hk1 hk7))

/- ### 2. Unique u0 = 3 decomposition: td(x0) = 1, ac(x0) = 2 -/

private lemma exists_u3_decomp {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 : V} (hrx0 : rdeg M A x0 = 7) (hu0 : (used c A x0).card = 3) :
    ∃ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 ∧ w10 ∈ T0.1 ∧ w11 ∈ T0.1 ∧
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) ∧
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) ∧
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) ∧
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) ∧
      w8 ≠ w9 ∧ w8 ≠ w10 ∧ w8 ≠ w11 ∧ w9 ≠ w10 ∧ w9 ≠ w11 ∧ w10 ≠ w11 ∧
      c T0 ≠ c1 ∧ c T0 ≠ c2 ∧ c1 ≠ c2 ∧
      (({x0, w8} : B), c1) ∈ A ∧ (({x0, w9} : B), c2) ∈ A ∧
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) ∧
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) := by
  have huc := used_card hc hA x0
  have hdb := d_bound hM x0
  have hpd := pd_le_nine hM x0
  have hrs := residual_split hA x0
  have htd1 : td M x0 = 1 := by omega
  have hac2 : ac A x0 = 2 := by omega
  have hT_card : ((Triples M).filter (fun b => x0 ∈ b)).card = 1 := htd1
  obtain ⟨b0, hb0_eq⟩ := card_eq_one.mp hT_card
  have hb0_mem : b0 ∈ (Triples M).filter (fun b => x0 ∈ b) := hb0_eq ▸ mem_singleton_self b0
  have hb0_tri : b0 ∈ Triples M := (mem_filter.mp hb0_mem).1
  have hx0_b0 : x0 ∈ b0 := (mem_filter.mp hb0_mem).2
  let T0 : ↑(Triples M) := ⟨b0, hb0_tri⟩
  have hb0_ge3 : 3 ≤ b0.card := (mem_filter.mp hb0_tri).2
  have hb0_rem : 2 ≤ (b0.erase x0).card := by rw [card_erase_of_mem hx0_b0]; omega
  obtain ⟨w10, hw10e, w11, hw11e, h1011⟩ := one_lt_card.mp (by omega : 1 < (b0.erase x0).card)
  have hw10T : w10 ∈ T0.1 := mem_of_mem_erase hw10e
  have hw11T : w11 ∈ T0.1 := mem_of_mem_erase hw11e
  have h10x : w10 ≠ x0 := ne_of_mem_erase hw10e
  have h11x : w11 ≠ x0 := ne_of_mem_erase hw11e
  have hA_card : (A.filter (fun p => x0 ∈ p.1)).card = 2 := hac2
  obtain ⟨p1, p2, hp12, hp_eq⟩ := card_eq_two.mp hA_card
  have hp1m : p1 ∈ A.filter (fun p => x0 ∈ p.1) := hp_eq ▸ mem_insert_self _ _
  have hp2m : p2 ∈ A.filter (fun p => x0 ∈ p.1) := hp_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp1A := (mem_filter.mp hp1m).1; have hxp1 := (mem_filter.mp hp1m).2
  have hp2A := (mem_filter.mp hp2m).1; have hxp2 := (mem_filter.mp hp2m).2
  let W := (univ : B) \ insert x0 (nb (remaining M A) x0)
  have extract_w : ∀ p ∈ A, x0 ∈ p.1 → ∃ w ∈ W, p.1 = {x0, w} := fun p hpA hxp => by
    obtain ⟨u, v, huv, hp_eq⟩ := card_eq_two.mp (pair2 (hA.1 p hpA).1)
    rw [hp_eq] at hxp; simp only [mem_insert, mem_singleton] at hxp
    rcases hxp with hxu | hxv
    · rw [← hxu] at hp_eq huv
      refine ⟨v, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, hp_eq⟩
      rcases mem_insert.mp h with h' | hvY
      · exact huv h'.symm
      · exact (mem_sdiff.mp (mem_nb.mp hvY)).2 (mem_image.mpr ⟨p, hpA, hp_eq⟩)
    · rw [← hxv] at hp_eq huv
      refine ⟨u, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, hp_eq.trans (Finset.pair_comm u x0)⟩
      rcases mem_insert.mp h with h' | huY
      · exact huv h'
      · exact (mem_sdiff.mp (mem_nb.mp huY)).2 (mem_image.mpr ⟨p, hpA, hp_eq.trans (Finset.pair_comm u x0)⟩)
  obtain ⟨w8, hw8W, hp1_1⟩ := extract_w p1 hp1A hxp1
  obtain ⟨w9, hw9W, hp2_1⟩ := extract_w p2 hp2A hxp2
  have hA8 : (({x0, w8} : B), p1.2) ∈ A := (Prod.ext hp1_1 rfl : p1 = ({x0, w8}, p1.2)) ▸ hp1A
  have hA9 : (({x0, w9} : B), p2.2) ∈ A := (Prod.ext hp2_1 rfl : p2 = ({x0, w9}, p2.2)) ▸ hp2A
  have h12_c : p1.2 ≠ p2.2 := fun h =>
    disjoint_left.mp ((hA.2 p1 hp1A p2 hp2A hp12).2 h) hxp1 hxp2
  have h89 : w8 ≠ w9 := fun h =>
    (hA.2 p1 hp1A p2 hp2A hp12).1 (by rw [hp1_1, hp2_1, h])
  have hw10W : w10 ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with h' | hY
    · exact h10x h'
    · exact block_no_pair_edge hL hM hx0_b0 hw10T (mem_nb.mp hY)⟩
  have hw11W : w11 ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by
    rcases mem_insert.mp h with h' | hY
    · exact h11x h'
    · exact block_no_pair_edge hL hM hx0_b0 hw11T (mem_nb.mp hY)⟩
  have h810 : w8 ≠ w10 := fun h =>
    block_no_assign_edge hL hM hA hx0_b0 hw10T (mem_image.mpr ⟨({x0, w8}, p1.2), hA8, by simp [h]⟩)
  have h811 : w8 ≠ w11 := fun h =>
    block_no_assign_edge hL hM hA hx0_b0 hw11T (mem_image.mpr ⟨({x0, w8}, p1.2), hA8, by simp [h]⟩)
  have h910 : w9 ≠ w10 := fun h =>
    block_no_assign_edge hL hM hA hx0_b0 hw10T (mem_image.mpr ⟨({x0, w9}, p2.2), hA9, by simp [h]⟩)
  have h911 : w9 ≠ w11 := fun h =>
    block_no_assign_edge hL hM hA hx0_b0 hw11T (mem_image.mpr ⟨({x0, w9}, p2.2), hA9, by simp [h]⟩)
  have h01_c : c T0 ≠ p1.2 := fun h =>
    disjoint_left.mp ((hA.1 _ hA8).2 T0 h) hx0_b0 (mem_insert_self _ _)
  have h02_c : c T0 ≠ p2.2 := fun h =>
    disjoint_left.mp ((hA.1 _ hA9).2 T0 h) hx0_b0 (mem_insert_self _ _)
  have hsw1 := swap_recolor_alt hc hA hmin hA8
  have hsw2 := swap_recolor_alt hc hA hmin hA9
  rcases hsw1 with h1F | h1Y <;> rcases hsw2 with h2F | h2Y
  · exact ⟨T0, w8, w9, w10, w11, p1.2, p2.2, false, false, hx0_b0, hw10T, hw11T,
      hw8W, hw9W, hw10W, hw11W, h89, h810, h811, h910, h911, h1011, h01_c, h02_c, h12_c, hA8, hA9, h1F, h2F⟩
  · exact ⟨T0, w8, w9, w10, w11, p1.2, p2.2, false, true, hx0_b0, hw10T, hw11T,
      hw8W, hw9W, hw10W, hw11W, h89, h810, h811, h910, h911, h1011, h01_c, h02_c, h12_c, hA8, hA9, h1F, h2Y⟩
  · exact ⟨T0, w8, w9, w10, w11, p1.2, p2.2, true, false, hx0_b0, hw10T, hw11T,
      hw8W, hw9W, hw10W, hw11W, h89, h810, h811, h910, h911, h1011, h01_c, h02_c, h12_c, hA8, hA9, h1Y, h2F⟩
  · exact ⟨T0, w8, w9, w10, w11, p1.2, p2.2, true, true, hx0_b0, hw10T, hw11T,
      hw8W, hw9W, hw10W, hw11W, h89, h810, h811, h910, h911, h1011, h01_c, h02_c, h12_c, hA8, hA9, h1Y, h2Y⟩

/- ### 3. Good-block lower bounds for u0 = 3: >= 3 for |S6W|<=3, >= 4 for |S6W|<=2 -/

private lemma u3_rgood_ge {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 w8 w9 w10 w11 : V} (hrx0 : rdeg M A x0 = 7) (hu0 : (used c A x0).card = 3)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    {T0 : ↑(Triples M)} (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    {c1 c2 : I} (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    (hWeq : (univ : B) \ insert x0 (nb (remaining M A) x0) = {w8, w9, w10, w11})
    (h89 : w8 ≠ w9) (h810 : w8 ≠ w10) (h811 : w8 ≠ w11)
    (h910 : w9 ≠ w10) (h911 : w9 ≠ w11) (h1011 : w10 ≠ w11) :
    let F := (univ : Finset I) \ used c A x0
    let Y := nb (remaining M A) x0
    let W := (univ : B) \ insert x0 Y
    let S6W := W.filter fun w => 6 ≤ rdeg M A w
    let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
    (S6W.card ≤ 3 → 3 ≤ R_good.card) ∧ (S6W.card ≤ 2 → 4 ≤ R_good.card) := by
  intro F Y W S6W R_good
  have h2E : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hF3 : F.card = 3 := by
    have hc' := card_sdiff_add_card_eq_card (subset_univ (used c A x0))
    rw [hu0, card_univ, Fintype.card_fin] at hc'; change F.card + 3 = 6 at hc'; omega
  have hgb := good_blocks_lower_bound hL hM hc hA hmin hrx0 hYle5
  change F.card * Y.card ≤ 4 * R_good.card + ∑ w ∈ S6W,
    (2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card) at hgb
  rw [hF3, hY7] at hgb
  have hterm_le4 : ∀ w ∈ S6W,
      2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card ≤ 4 := by
    intro w hw
    have hr6 : 6 ≤ rdeg M A w := (mem_filter.mp hw).2
    have hdb := d_bound_quad hM w
    have hrs := residual_split hA w
    have htc_le : (tc c w).card = td M w := by
      have hti : ((Triples M).attach.filter (fun b => w ∈ b.1)).card = td M w := by
        refine card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
      rw [tc, card_image_of_injOn]
      · exact hti
      · intro a ha b hb he; by_contra hn
        exact hc a b hn ⟨w, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
    have hpc_le : (pc A w).card = ac A w := by
      unfold pc
      refine (card_image_of_injOn ?_).trans rfl
      intro a ha b hb he; by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hwW : w ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) := (mem_filter.mp hw).1
    rw [hWeq] at hwW; simp only [mem_insert, mem_singleton] at hwW
    rcases hwW with hw' | hw' | hw' | hw' <;> rw [hw'] at hr6 hdb hrs htc_le hpc_le ⊢
    · have hc1_pc : c1 ∈ pc A w8 := mem_pc.mpr ⟨({x0, w8}, c1), hA8, mem_insert_of_mem (mem_singleton_self _), rfl⟩
      have hc1_nF : c1 ∉ F := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_pc.mpr ⟨({x0, w8}, c1), hA8, mem_insert_self _ _, rfl⟩))
      have hsub_pc : F ∩ pc A w8 ⊆ (pc A w8).erase c1 := fun i hi =>
        mem_erase.mpr ⟨fun h => hc1_nF (h ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
      have h1 : (F ∩ pc A w8).card ≤ ac A w8 - 1 := by
        calc (F ∩ pc A w8).card ≤ ((pc A w8).erase c1).card := card_le_card hsub_pc
          _ = (pc A w8).card - 1 := card_erase_of_mem hc1_pc
          _ = ac A w8 - 1 := by rw [hpc_le]
      have h2 : (F ∩ tc c w8).card ≤ td M w8 := by rw [← htc_le]; exact card_le_card inter_subset_right
      have h3 : 1 ≤ ac A w8 := by rw [← hpc_le]; exact card_pos.mpr ⟨c1, hc1_pc⟩
      omega
    · have hc2_pc : c2 ∈ pc A w9 := mem_pc.mpr ⟨({x0, w9}, c2), hA9, mem_insert_of_mem (mem_singleton_self _), rfl⟩
      have hc2_nF : c2 ∉ F := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_pc.mpr ⟨({x0, w9}, c2), hA9, mem_insert_self _ _, rfl⟩))
      have hsub_pc : F ∩ pc A w9 ⊆ (pc A w9).erase c2 := fun i hi =>
        mem_erase.mpr ⟨fun h => hc2_nF (h ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
      have h1 : (F ∩ pc A w9).card ≤ ac A w9 - 1 := by
        calc (F ∩ pc A w9).card ≤ ((pc A w9).erase c2).card := card_le_card hsub_pc
          _ = (pc A w9).card - 1 := card_erase_of_mem hc2_pc
          _ = ac A w9 - 1 := by rw [hpc_le]
      have h2 : (F ∩ tc c w9).card ≤ td M w9 := by rw [← htc_le]; exact card_le_card inter_subset_right
      have h3 : 1 ≤ ac A w9 := by rw [← hpc_le]; exact card_pos.mpr ⟨c2, hc2_pc⟩
      omega
    · have hc0_tc : c T0 ∈ tc c w10 := mem_tc.mpr ⟨T0, hw10T0, rfl⟩
      have hc0_nF : c T0 ∉ F := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_tc.mpr ⟨T0, hxT0, rfl⟩))
      have hsub_tc : F ∩ tc c w10 ⊆ (tc c w10).erase (c T0) := fun i hi =>
        mem_erase.mpr ⟨fun h => hc0_nF (h ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
      have h1 : (F ∩ tc c w10).card ≤ td M w10 - 1 := by
        calc (F ∩ tc c w10).card ≤ ((tc c w10).erase (c T0)).card := card_le_card hsub_tc
          _ = (tc c w10).card - 1 := card_erase_of_mem hc0_tc
          _ = td M w10 - 1 := by rw [htc_le]
      have h2 : (F ∩ pc A w10).card ≤ ac A w10 := by rw [← hpc_le]; exact card_le_card inter_subset_right
      have h3 : 1 ≤ td M w10 := by rw [← htc_le]; exact card_pos.mpr ⟨c T0, hc0_tc⟩
      omega
    · have hc0_tc : c T0 ∈ tc c w11 := mem_tc.mpr ⟨T0, hw11T0, rfl⟩
      have hc0_nF : c T0 ∉ F := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_tc.mpr ⟨T0, hxT0, rfl⟩))
      have hsub_tc : F ∩ tc c w11 ⊆ (tc c w11).erase (c T0) := fun i hi =>
        mem_erase.mpr ⟨fun h => hc0_nF (h ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
      have h1 : (F ∩ tc c w11).card ≤ td M w11 - 1 := by
        calc (F ∩ tc c w11).card ≤ ((tc c w11).erase (c T0)).card := card_le_card hsub_tc
          _ = (tc c w11).card - 1 := card_erase_of_mem hc0_tc
          _ = td M w11 - 1 := by rw [htc_le]
      have h2 : (F ∩ pc A w11).card ≤ ac A w11 := by rw [← hpc_le]; exact card_le_card inter_subset_right
      have h3 : 1 ≤ td M w11 := by rw [← htc_le]; exact card_pos.mpr ⟨c T0, hc0_tc⟩
      omega
  have hsum_le : ∑ w ∈ S6W,
      (2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card) ≤ 4 * S6W.card := by
    calc _ ≤ ∑ _w ∈ S6W, 4 := sum_le_sum (fun w hw => hterm_le4 w hw)
      _ = 4 * S6W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  constructor
  · intro hle3; omega
  · intro hle2; omega

/- ### 4. Small-graph forest and matching helpers -/

private lemma c4_of_nonedge {E' : S} {w8 w9 w10 w11 : V}
    (h89 : w8 ≠ w9) (h810 : w8 ≠ w10) (h811 : w8 ≠ w11)
    (h910 : w9 ≠ w10) (h911 : w9 ≠ w11) (h1011 : w10 ≠ w11)
    (hno1011 : ({w10, w11} : B) ∉ E')
    {p q r s : V} (hp : p ∈ ({w8, w9, w10, w11} : B)) (hq : q ∈ ({w8, w9, w10, w11} : B))
    (hr : r ∈ ({w8, w9, w10, w11} : B)) (hs : s ∈ ({w8, w9, w10, w11} : B))
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (he1 : ({p, q} : B) ∈ E') (he2 : ({q, r} : B) ∈ E') (he3 : ({r, s} : B) ∈ E') (he4 : ({s, p} : B) ∈ E') :
    ({w8, w10} : B) ∈ E' ∧ ({w10, w9} : B) ∈ E' ∧ ({w9, w11} : B) ∈ E' ∧ ({w11, w8} : B) ∈ E' := by
  have he : ∀ x y : V, ({x, y} : B) ∈ E' → ({y, x} : B) ∈ E' := fun x y h => Finset.pair_comm x y ▸ h
  have h1011_op : ∀ a b : V, ({a, b} : B) = {w10, w11} → ({a, b} : B) ∉ E' := fun a b h => h ▸ hno1011
  have hne_pair : ∀ x y : V, ({x, y} : B) ∈ E' → ¬ (x = w10 ∧ y = w11) ∧ ¬ (x = w11 ∧ y = w10) := fun x y hxy =>
    ⟨fun ⟨h1, h2⟩ => hno1011 (h1 ▸ h2 ▸ hxy), fun ⟨h1, h2⟩ => hno1011 (Finset.pair_comm w11 w10 ▸ h1 ▸ h2 ▸ hxy)⟩
  have hmem4 : ∀ x : V, x ∈ ({p, q, r, s} : B) → x ∈ ({w8, w9, w10, w11} : B) := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hc_pqrs : ({p, q, r, s} : B).card = 4 := by
    rw [card_insert_of_notMem (by simp [hpq, hpr, hps]), card_insert_of_notMem (by simp [hqr, hqs]), card_pair hrs]
  have hc_w : ({w8, w9, w10, w11} : B).card = 4 := by
    rw [card_insert_of_notMem (by simp [h89, h810, h811]), card_insert_of_notMem (by simp [h910, h911]), card_pair h1011]
  have heq4 : ({p, q, r, s} : B) = {w8, w9, w10, w11} := eq_of_subset_of_card_le hmem4 (by rw [hc_pqrs, hc_w])
  have hdeg2 : ∀ u ∈ ({w8, w9, w10, w11} : B), ∃ v1 v2 : V, v1 ≠ v2 ∧ v1 ∈ ({w8, w9, w10, w11} : B) ∧
      v2 ∈ ({w8, w9, w10, w11} : B) ∧ v1 ≠ u ∧ v2 ≠ u ∧ ({u, v1} : B) ∈ E' ∧ ({u, v2} : B) ∈ E' := fun u hu => by
    rw [← heq4] at hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨q, s, hqs, hq, hs, hpq.symm, hps.symm, he1, he _ _ he4⟩
    · exact ⟨p, r, hpr, hp, hr, hpq, hqr.symm, he _ _ he1, he2⟩
    · exact ⟨q, s, hqs, hq, hs, hqr, hrs.symm, he _ _ he2, he3⟩
    · exact ⟨r, p, hpr.symm, hr, hp, hrs, hps, he _ _ he3, he4⟩
  have h10_nbrs : ({w10, w8} : B) ∈ E' ∧ ({w10, w9} : B) ∈ E' := by
    obtain ⟨v1, v2, hv12, hv1, hv2, h1ne, h2ne, he10_1, he10_2⟩ := hdeg2 w10 (by simp)
    have h1_89 : v1 = w8 ∨ v1 = w9 := by
      simp only [mem_insert, mem_singleton] at hv1
      rcases hv1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h1ne rfl).elim
      · exact ((hne_pair _ _ he10_1).1 ⟨rfl, rfl⟩).elim
    have h2_89 : v2 = w8 ∨ v2 = w9 := by
      simp only [mem_insert, mem_singleton] at hv2
      rcases hv2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h2ne rfl).elim
      · exact ((hne_pair _ _ he10_2).1 ⟨rfl, rfl⟩).elim
    rcases h1_89 with h1 | h1 <;> rcases h2_89 with h2 | h2
    · exact (hv12 (h1.trans h2.symm)).elim
    · exact ⟨h1 ▸ he10_1, h2 ▸ he10_2⟩
    · exact ⟨h2 ▸ he10_2, h1 ▸ he10_1⟩
    · exact (hv12 (h1.trans h2.symm)).elim
  have h11_nbrs : ({w11, w8} : B) ∈ E' ∧ ({w11, w9} : B) ∈ E' := by
    obtain ⟨v1, v2, hv12, hv1, hv2, h1ne, h2ne, he11_1, he11_2⟩ := hdeg2 w11 (by simp)
    have h1_89 : v1 = w8 ∨ v1 = w9 := by
      simp only [mem_insert, mem_singleton] at hv1
      rcases hv1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ((hne_pair _ _ he11_1).2 ⟨rfl, rfl⟩).elim
      · exact (h1ne rfl).elim
    have h2_89 : v2 = w8 ∨ v2 = w9 := by
      simp only [mem_insert, mem_singleton] at hv2
      rcases hv2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ((hne_pair _ _ he11_2).2 ⟨rfl, rfl⟩).elim
      · exact (h2ne rfl).elim
    rcases h1_89 with h1 | h1 <;> rcases h2_89 with h2 | h2
    · exact (hv12 (h1.trans h2.symm)).elim
    · exact ⟨h1 ▸ he11_1, h2 ▸ he11_2⟩
    · exact ⟨h2 ▸ he11_2, h1 ▸ he11_1⟩
    · exact (hv12 (h1.trans h2.symm)).elim
  exact ⟨he _ _ h10_nbrs.1, h10_nbrs.2, he _ _ h11_nbrs.2, h11_nbrs.1⟩

/-- If XW ⊆ W (|W| = 4) is a forest in E' and no two distinct neighbors of y2 in XW
    are connected in E'[XW] by a path of length 1, 2, or 3, then insert y2 XW is a forest! -/
private lemma forest_insert_y2_W {E' : S} (h2E' : ∀ e ∈ E', e.card = 2)
    {XW : B} {y2 : V} (hXW_card : XW.card ≤ 4) (hy2_nXW : y2 ∉ XW)
    (hforW : IsForestOn E' XW)
    (hno_path : ∀ p ∈ XW, ∀ q ∈ XW, p ≠ q → ({y2, p} : B) ∈ E' → ({y2, q} : B) ∈ E' →
      ({p, q} : B) ∉ E' ∧
      (∀ r ∈ XW, ({p, r} : B) ∈ E' → ({r, q} : B) ∉ E') ∧
      (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({p, r1} : B) ∈ E' → ({r1, r2} : B) ∈ E' → ({r2, q} : B) ∉ E')) :
    IsForestOn E' (insert y2 XW) := by
  intro Z hZsub hZne
  by_cases hy2Z : y2 ∈ Z
  · by_cases hdeg1 : (nb E' y2 ∩ Z).card ≤ 1
    · exact ⟨y2, hy2Z, by rw [deg_in_eq_nb_inter h2E' hy2Z]; exact hdeg1⟩
    · push_neg at hdeg1
      obtain ⟨p, hp_in, q, hq_in, hpq⟩ := one_lt_card.mp hdeg1
      have hpZ := (mem_inter.mp hp_in).2; have hqZ := (mem_inter.mp hq_in).2
      have hep : ({y2, p} : B) ∈ E' := mem_nb.mp (mem_inter.mp hp_in).1
      have heq : ({y2, q} : B) ∈ E' := mem_nb.mp (mem_inter.mp hq_in).1
      have hp_ne_y2 : p ≠ y2 := fun h => not_self_nb h2E' y2 (mem_nb.mpr (h ▸ hep))
      have hq_ne_y2 : q ≠ y2 := fun h => not_self_nb h2E' y2 (mem_nb.mpr (h ▸ heq))
      have hpXW : p ∈ XW := by
        have := hZsub hpZ; rcases mem_insert.mp this with rfl | h; exact (hp_ne_y2 rfl).elim; exact h
      have hqXW : q ∈ XW := by
        have := hZsub hqZ; rcases mem_insert.mp this with rfl | h; exact (hq_ne_y2 rfl).elim; exact h
      let Z' := Z.erase y2
      have hZ'sub : Z' ⊆ XW := fun v hv => by
        have := hZsub (mem_of_mem_erase hv)
        rcases mem_insert.mp this with h | h
        · exact (ne_of_mem_erase hv h).elim
        · exact h
      have hpZ' : p ∈ Z' := mem_erase.mpr ⟨hp_ne_y2, hpZ⟩
      have hqZ' : q ∈ Z' := mem_erase.mpr ⟨hq_ne_y2, hqZ⟩
      let C := Z'.filter fun v => v = p ∨ ({p, v} : B) ∈ E' ∨ ∃ r ∈ Z', ({p, r} : B) ∈ E' ∧ ({r, v} : B) ∈ E'
      have hpC : p ∈ C := mem_filter.mpr ⟨hpZ', Or.inl rfl⟩
      have hq_nC : q ∉ C := by
        intro hqC
        have hnp := hno_path p hpXW q hqXW hpq hep heq
        rcases (mem_filter.mp hqC).2 with rfl | h1 | ⟨r, hrZ', h1, h2⟩
        · exact hpq rfl
        · exact hnp.1 h1
        · exact hnp.2.1 r (hZ'sub hrZ') h1 h2
      have hC_n_y2 : ∀ v ∈ C, v ≠ p → ({y2, v} : B) ∉ E' := fun v hv hvp hev => by
        have hvXW := hZ'sub (mem_filter.mp hv).1
        have hnp := hno_path p hpXW v hvXW hvp.symm hep hev
        rcases (mem_filter.mp hv).2 with h | h1 | ⟨r, hrZ', h1, h2⟩
        · exact hvp h
        · exact hnp.1 h1
        · exact hnp.2.1 r (hZ'sub hrZ') h1 h2
      have hC_closed : ∀ v ∈ C, ∀ u ∈ Z', ({v, u} : B) ∈ E' → u ∈ C := by
        intro v hv u hu hvu
        have hvZ' := (mem_filter.mp hv).1
        rcases (mem_filter.mp hv).2 with rfl | h1 | ⟨r, hrZ', h1, h2⟩
        · exact mem_filter.mpr ⟨hu, Or.inr (Or.inl hvu)⟩
        · exact mem_filter.mpr ⟨hu, Or.inr (Or.inr ⟨v, hvZ', h1, hvu⟩)⟩
        · by_contra hu_nC
          -- p, r, v, u are 4 distinct vertices in Z' ⊆ XW, plus q ∈ Z' \ C!
          have hpr : p ≠ r := fun h => not_self_nb h2E' p (mem_nb.mpr (h ▸ h1))
          have hrv : r ≠ v := fun h => not_self_nb h2E' r (mem_nb.mpr (h ▸ h2))
          have hvu_ne : v ≠ u := fun h => not_self_nb h2E' v (mem_nb.mpr (h ▸ hvu))
          have hpv : p ≠ v := fun h => hu_nC (mem_filter.mpr ⟨hu, Or.inr (Or.inl (h ▸ hvu))⟩)
          have hpu : p ≠ u := fun h => hu_nC (mem_filter.mpr ⟨hu, Or.inl h.symm⟩)
          have hru : r ≠ u := fun h => hu_nC (mem_filter.mpr ⟨hu, Or.inr (Or.inl (h ▸ h1))⟩)
          have hu_eq_q : u = q := by
            by_contra huq
            have hsub5 : ({p, r, v, u, q} : B) ⊆ XW := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact hpXW
              · exact hZ'sub hrZ'
              · exact hZ'sub hvZ'
              · exact hZ'sub hu
              · exact hqXW
            have hrq : r ≠ q := fun h => hq_nC (mem_filter.mpr ⟨hqZ', Or.inr (Or.inl (h ▸ h1))⟩)
            have hvq : v ≠ q := fun h => hq_nC (h ▸ hv)
            have hc5_eq : ({p, r, v, u, q} : B).card = 5 := by
              rw [card_insert_of_notMem (by simp [hpr, hpv, hpu, hpq]),
                  card_insert_of_notMem (by simp [hrv, hru, hrq]),
                  card_insert_of_notMem (by simp [hvu_ne, hvq]), card_pair huq]
            have hc5 := card_le_card hsub5; rw [hc5_eq] at hc5
            omega
          subst hu_eq_q
          exact (hno_path p hpXW u hqXW hpq hep heq).2.2 r (hZ'sub hrZ') v (hZ'sub hvZ') h1 h2 hvu
      by_cases hC1 : C.card ≤ 1
      · refine ⟨p, hpZ, ?_⟩
        rw [deg_in_eq_nb_inter h2E' hpZ]
        have hsub : nb E' p ∩ Z ⊆ {y2} := fun u hu => by
          have huZ := (mem_inter.mp hu).2
          have hpu : ({p, u} : B) ∈ E' := mem_nb.mp (mem_inter.mp hu).1
          by_cases huy : u = y2
          · exact mem_singleton.mpr huy
          · have huC : u ∈ C := hC_closed p hpC u (mem_erase.mpr ⟨huy, huZ⟩) hpu
            have hup : u = p := card_le_one.mp hC1 u huC p hpC
            exact (not_self_nb h2E' p (mem_nb.mpr (hup ▸ hpu))).elim
        exact (card_le_card hsub).trans (by simp)
      · -- C has >= 2 vertices and C ⊆ XW is a forest; check C.erase p (nonempty, <= 2 vertices)
        let C' := C.erase p
        have hC'ne : C'.Nonempty := by
          have hpos : 0 < C'.card := by rw [card_erase_of_mem hpC]; omega
          exact card_pos.mp hpos
        have hC'sub : C' ⊆ XW := (erase_subset _ _).trans ((filter_subset _ _).trans hZ'sub)
        -- Actually any leaf of C other than p works! Wait: does a forest C with |C| >= 2 and connected have a leaf != p?
        -- Since C is connected (every v in C has dist <= 2 from p) and |C| in {2, 3}:
        -- If |C| = 2: C = {p, r}, r has degree 1 in C (only p)!
        -- If |C| = 3: C = {p, r1, r2}, C is a forest so at most 2 edges => sum of degs <= 4 => since deg(p) >= 1,
        -- at least one of r1, r2 has deg <= 1 in C! (If both had deg >= 2, C would be a triangle, contradicting IsForestOn!)
        have hC_le3 : C.card ≤ 3 := by
          have hsub : C ⊆ XW.erase q := fun v hv => mem_erase.mpr ⟨fun h => hq_nC (h ▸ hv), hZ'sub (mem_filter.mp hv).1⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem hqXW] at hc; omega
        have hleaf : ∃ v ∈ C', (nb E' v ∩ C).card ≤ 1 := by
          by_cases hC2 : C.card = 2
          · have hC'1 : C'.card = 1 := by rw [card_erase_of_mem hpC, hC2]
            obtain ⟨r, hr⟩ := card_eq_one.mp hC'1
            have hrC' : r ∈ C' := hr ▸ mem_singleton_self r
            refine ⟨r, hrC', ?_⟩
            have hsub : nb E' r ∩ C ⊆ {p} := fun u hu => by
              have huC := (mem_inter.mp hu).2
              have hne : u ≠ r := fun h => not_self_nb h2E' r (h ▸ (mem_inter.mp hu).1)
              by_cases hup : u = p
              · exact mem_singleton.mpr hup
              · have huC' : u ∈ C' := mem_erase.mpr ⟨hup, huC⟩
                rw [hr] at huC'; exact (hne (mem_singleton.mp huC')).elim
            exact (card_le_card hsub).trans (by simp)
          · have hC3 : C.card = 3 := by omega
            have hC'2 : C'.card = 2 := by rw [card_erase_of_mem hpC, hC3]
            obtain ⟨r1, r2, hr12, hC'eq⟩ := card_eq_two.mp hC'2
            have hr1C' : r1 ∈ C' := hC'eq ▸ mem_insert_self _ _
            have hr2C' : r2 ∈ C' := hC'eq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hr1C := mem_of_mem_erase hr1C'; have hr2C := mem_of_mem_erase hr2C'
            have hr1p := ne_of_mem_erase hr1C'; have hr2p := ne_of_mem_erase hr2C'
            have hCeq : C = {p, r1, r2} := by
              rw [← insert_erase hpC]; change insert p C' = _; rw [hC'eq]
            by_cases he12 : ({r1, r2} : B) ∈ E'
            · -- Since C = {p, r1, r2} is a forest, ¬ ({p, r1} ∈ E' ∧ {p, r2} ∈ E')
              have hnotboth : ¬ (({p, r1} : B) ∈ E' ∧ ({p, r2} : B) ∈ E') := fun ⟨h1, h2⟩ => by
                obtain ⟨v, hvC, hvdeg⟩ := hforW C ((filter_subset _ _).trans hZ'sub) ⟨p, hpC⟩
                rw [deg_in_eq_nb_inter h2E' hvC] at hvdeg
                have hvC' := hvC; rw [hCeq] at hvC'; simp only [mem_insert, mem_singleton] at hvC'
                rcases hvC' with hv | hv | hv <;> rw [hv] at hvdeg
                · have hsub : ({r1, r2} : B) ⊆ nb E' p ∩ C := fun x hx => by
                    rcases (show x = r1 ∨ x = r2 by simpa using hx) with hx' | hx' <;> rw [hx']
                    · exact mem_inter.mpr ⟨mem_nb.mpr h1, hr1C⟩
                    · exact mem_inter.mpr ⟨mem_nb.mpr h2, hr2C⟩
                  have := card_le_card hsub; rw [card_pair hr12] at this; omega
                · have hsub : ({p, r2} : B) ⊆ nb E' r1 ∩ C := fun x hx => by
                    rcases (show x = p ∨ x = r2 by simpa using hx) with hx' | hx' <;> rw [hx']
                    · exact mem_inter.mpr ⟨mem_nb.mpr (Finset.pair_comm p r1 ▸ h1), hpC⟩
                    · exact mem_inter.mpr ⟨mem_nb.mpr he12, hr2C⟩
                  have := card_le_card hsub; rw [card_pair hr2p.symm] at this; omega
                · have hsub : ({p, r1} : B) ⊆ nb E' r2 ∩ C := fun x hx => by
                    rcases (show x = p ∨ x = r1 by simpa using hx) with hx' | hx' <;> rw [hx']
                    · exact mem_inter.mpr ⟨mem_nb.mpr (Finset.pair_comm p r2 ▸ h2), hpC⟩
                    · exact mem_inter.mpr ⟨mem_nb.mpr (Finset.pair_comm r1 r2 ▸ he12), hr1C⟩
                  have := card_le_card hsub; rw [card_pair hr1p.symm] at this; omega
              by_cases h1 : ({p, r1} : B) ∈ E'
              · have h2 : ({p, r2} : B) ∉ E' := fun h => hnotboth ⟨h1, h⟩
                refine ⟨r2, hr2C', ?_⟩
                have hsub : nb E' r2 ∩ C ⊆ {r1} := fun u hu => by
                  have huC := (mem_inter.mp hu).2; rw [hCeq] at huC
                  simp only [mem_insert, mem_singleton] at huC
                  rcases huC with hu' | hu' | hu' <;> rw [hu'] at hu ⊢
                  · exact (h2 (Finset.pair_comm r2 p ▸ mem_nb.mp (mem_inter.mp hu).1)).elim
                  · exact mem_singleton_self _
                  · exact (not_self_nb h2E' r2 (mem_inter.mp hu).1).elim
                exact (card_le_card hsub).trans (by simp)
              · refine ⟨r1, hr1C', ?_⟩
                have hsub : nb E' r1 ∩ C ⊆ {r2} := fun u hu => by
                  have huC := (mem_inter.mp hu).2; rw [hCeq] at huC
                  simp only [mem_insert, mem_singleton] at huC
                  rcases huC with hu' | hu' | hu' <;> rw [hu'] at hu ⊢
                  · exact (h1 (Finset.pair_comm r1 p ▸ mem_nb.mp (mem_inter.mp hu).1)).elim
                  · exact (not_self_nb h2E' r1 (mem_inter.mp hu).1).elim
                  · exact mem_singleton_self _
                exact (card_le_card hsub).trans (by simp)
            · refine ⟨r1, hr1C', ?_⟩
              have hsub : nb E' r1 ∩ C ⊆ {p} := fun u hu => by
                have huC := (mem_inter.mp hu).2; rw [hCeq] at huC
                simp only [mem_insert, mem_singleton] at huC
                rcases huC with hu' | hu' | hu' <;> rw [hu'] at hu ⊢
                · exact mem_singleton_self _
                · exact (not_self_nb h2E' r1 (mem_inter.mp hu).1).elim
                · exact (he12 (mem_nb.mp (mem_inter.mp hu).1)).elim
              exact (card_le_card hsub).trans (by simp)
        obtain ⟨v, hvC', hvdeg⟩ := hleaf
        have hvC := mem_of_mem_erase hvC'; have hvp := ne_of_mem_erase hvC'
        have hvZ : v ∈ Z := mem_of_mem_erase (mem_filter.mp hvC).1
        refine ⟨v, hvZ, ?_⟩
        rw [deg_in_eq_nb_inter h2E' hvZ]
        have hsub : nb E' v ∩ Z ⊆ nb E' v ∩ C := fun u hu => by
          have huZ := (mem_inter.mp hu).2
          have hvu : ({v, u} : B) ∈ E' := mem_nb.mp (mem_inter.mp hu).1
          by_cases huy : u = y2
          · exact (hC_n_y2 v hvC hvp (Finset.pair_comm v y2 ▸ huy ▸ hvu)).elim
          · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, hC_closed v hvC u (mem_erase.mpr ⟨huy, huZ⟩) hvu⟩
        exact (card_le_card hsub).trans hvdeg
  · exact hforW Z (fun v hv => by
      have := hZsub hv; rcases mem_insert.mp this with rfl | h; exact (hy2Z hv).elim; exact h) hZne

/-- Hall matching of 4 vertices {a, b, c, d} into a 4-set R when
    |nb a ∩ R| >= 3, |nb b ∩ R| >= 3, |nb c ∩ R| >= 2, |nb d ∩ R| >= 3,
    and every vertex of R has at least one neighbor in {a, b, c, d}. -/
private lemma hall_matching_4 {E : S} {a b d f : V} {R : B}
    (hR4 : R.card = 4)
    (ha : 3 ≤ (nb E a ∩ R).card) (hb : 3 ≤ (nb E b ∩ R).card)
    (hd : 2 ≤ (nb E d ∩ R).card) (hf : 3 ≤ (nb E f ∩ R).card)
    (hcover : ∀ r ∈ R, r ∈ nb E a ∨ r ∈ nb E b ∨ r ∈ nb E d ∨ r ∈ nb E f) :
    ∃ r1 r2 r3 r4 : V,
      r1 ∈ R ∧ r2 ∈ R ∧ r3 ∈ R ∧ r4 ∈ R ∧
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r4 ∧ r2 ≠ r3 ∧ r2 ≠ r4 ∧ r3 ≠ r4 ∧
      r1 ∈ nb E a ∧ r2 ∈ nb E b ∧ r3 ∈ nb E d ∧ r4 ∈ nb E f := by
  -- Pick r3 ∈ nb E d ∩ R first, trying to prioritize a vertex r ∈ R \ nb f (if any) or R \ nb a or R \ nb b!
  have pick_3_of_3 : ∀ (u1 u2 u3 : V) (R3 : B), R3.card = 3 →
      2 ≤ (nb E u1 ∩ R3).card → 2 ≤ (nb E u2 ∩ R3).card → 2 ≤ (nb E u3 ∩ R3).card →
      (∀ r ∈ R3, r ∈ nb E u1 ∨ r ∈ nb E u2 ∨ r ∈ nb E u3) →
      ∃ x1 x2 x3 : V, x1 ∈ R3 ∧ x2 ∈ R3 ∧ x3 ∈ R3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
        x1 ∈ nb E u1 ∧ x2 ∈ nb E u2 ∧ x3 ∈ nb E u3 := by
    intro u1 u2 u3 R3 hR3 h1 h2 h3 hcov3
    -- Pick x1 in nb u1 ∩ R3 avoiding any vertex of R3 outside nb u2 ∩ nb u3 if possible
    have pick2 : ∀ (v2 v3 : V) (R2 : B), R2.card = 2 →
        1 ≤ (nb E v2 ∩ R2).card → 1 ≤ (nb E v3 ∩ R2).card →
        (∀ r ∈ R2, r ∈ nb E v2 ∨ r ∈ nb E v3) →
        ∃ y2 y3 : V, y2 ∈ R2 ∧ y3 ∈ R2 ∧ y2 ≠ y3 ∧ y2 ∈ nb E v2 ∧ y3 ∈ nb E v3 := by
      intro v2 v3 R2 hR2 hv2 hv3 hcov2
      obtain ⟨p, q, hpq, hR2eq⟩ := card_eq_two.mp hR2
      have hpR : p ∈ R2 := hR2eq ▸ mem_insert_self _ _
      have hqR : q ∈ R2 := hR2eq ▸ mem_insert_of_mem (mem_singleton_self _)
      by_cases hp2 : p ∈ nb E v2
      · by_cases hq3 : q ∈ nb E v3
        · exact ⟨p, q, hpR, hqR, hpq, hp2, hq3⟩
        · have hp3 : p ∈ nb E v3 := by
            obtain ⟨z, hz⟩ := card_pos.mp hv3
            have hzR := (mem_inter.mp hz).2; rw [hR2eq] at hzR
            rcases (show z = p ∨ z = q by simpa using hzR) with rfl | rfl
            · exact (mem_inter.mp hz).1
            · exact (hq3 (mem_inter.mp hz).1).elim
          have hq2 : q ∈ nb E v2 := (hcov2 q hqR).resolve_right hq3
          exact ⟨q, p, hqR, hpR, hpq.symm, hq2, hp3⟩
      · have hp3 : p ∈ nb E v3 := (hcov2 p hpR).resolve_left hp2
        have hq2 : q ∈ nb E v2 := by
          obtain ⟨z, hz⟩ := card_pos.mp hv2
          have hzR := (mem_inter.mp hz).2; rw [hR2eq] at hzR
          rcases (show z = p ∨ z = q by simpa using hzR) with rfl | rfl
          · exact (hp2 (mem_inter.mp hz).1).elim
          · exact (mem_inter.mp hz).1
        exact ⟨q, p, hqR, hpR, hpq.symm, hq2, hp3⟩
    by_cases hex : ∃ x ∈ nb E u1 ∩ R3, ∀ r ∈ R3.erase x, r ∈ nb E u2 ∨ r ∈ nb E u3
    · obtain ⟨x1, hx1, hcov2⟩ := hex
      have hx1R := (mem_inter.mp hx1).2
      have hR2 : (R3.erase x1).card = 2 := by rw [card_erase_of_mem hx1R, hR3]
      have hsub2 : (nb E u2 ∩ R3).erase x1 ⊆ nb E u2 ∩ R3.erase x1 := fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hz)).1, mem_erase.mpr ⟨ne_of_mem_erase hz, (mem_inter.mp (mem_of_mem_erase hz)).2⟩⟩
      have hsub3 : (nb E u3 ∩ R3).erase x1 ⊆ nb E u3 ∩ R3.erase x1 := fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hz)).1, mem_erase.mpr ⟨ne_of_mem_erase hz, (mem_inter.mp (mem_of_mem_erase hz)).2⟩⟩
      have h2' : 1 ≤ (nb E u2 ∩ R3.erase x1).card := by
        have := card_le_card hsub2; have := card_erase_le (s := nb E u2 ∩ R3) (a := x1)
        have hce : (nb E u2 ∩ R3).card - 1 ≤ ((nb E u2 ∩ R3).erase x1).card := by
          by_cases hm : x1 ∈ nb E u2 ∩ R3; · rw [card_erase_of_mem hm]
          · rw [erase_eq_of_notMem hm]; omega
        omega
      have h3' : 1 ≤ (nb E u3 ∩ R3.erase x1).card := by
        have := card_le_card hsub3
        have hce : (nb E u3 ∩ R3).card - 1 ≤ ((nb E u3 ∩ R3).erase x1).card := by
          by_cases hm : x1 ∈ nb E u3 ∩ R3; · rw [card_erase_of_mem hm]
          · rw [erase_eq_of_notMem hm]; omega
        omega
      obtain ⟨x2, x3, hx2, hx3, h23, h2nb, h3nb⟩ := pick2 u2 u3 (R3.erase x1) hR2 h2' h3' hcov2
      exact ⟨x1, x2, x3, hx1R, mem_of_mem_erase hx2, mem_of_mem_erase hx3,
        (ne_of_mem_erase hx2).symm, (ne_of_mem_erase hx3).symm, h23, (mem_inter.mp hx1).1, h2nb, h3nb⟩
    · -- No such x1: means some r0 ∈ R3 misses BOTH u2 and u3!
      -- Wait: if r0 misses both u2 and u3, then by hcov3, r0 ∈ nb u1 ∩ R3!
      -- And since |nb u2 ∩ R3| >= 2 and r0 ∉ nb u2, R3.erase r0 ⊆ nb u2 ∩ nb u3! So x1 = r0 works!
      exfalso
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (nb E u1 ∩ R3).card)
      have hnot := not_exists.mp hex x
      rw [not_and_or] at hnot
      have hfail : ¬ ∀ r ∈ R3.erase x, r ∈ nb E u2 ∨ r ∈ nb E u3 := hnot.resolve_left (not_not.mpr hx)
      push_neg at hfail
      obtain ⟨r0, hr0e, hr0n2, hr0n3⟩ := hfail
      have hr0R := mem_of_mem_erase hr0e
      have hr0_1 : r0 ∈ nb E u1 := ((hcov3 r0 hr0R).resolve_right (fun h => h.elim hr0n2 hr0n3))
      have hsub2 : nb E u2 ∩ R3 ⊆ R3.erase r0 := fun z hz =>
        mem_erase.mpr ⟨fun h => hr0n2 (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
      have heq2 : nb E u2 ∩ R3 = R3.erase r0 := eq_of_subset_of_card_le hsub2 (by rw [card_erase_of_mem hr0R, hR3]; omega)
      exact hex ⟨r0, mem_inter.mpr ⟨hr0_1, hr0R⟩, fun r hr => Or.inl (mem_inter.mp (heq2.symm ▸ hr)).1⟩
  -- Now choose r3 ∈ nb E d ∩ R so that every r ∈ R.erase r3 is in nb a ∪ nb b ∪ nb f!
  have hpick3 : ∃ r3 ∈ nb E d ∩ R, ∀ r ∈ R.erase r3, r ∈ nb E a ∨ r ∈ nb E b ∨ r ∈ nb E f := by
    by_cases hbad : ∃ r0 ∈ R, r0 ∉ nb E a ∧ r0 ∉ nb E b ∧ r0 ∉ nb E f
    · obtain ⟨r0, hr0R, hn1, hn2, hn3⟩ := hbad
      have hr0d : r0 ∈ nb E d := by
        rcases hcover r0 hr0R with h | h | h | h
        · exact (hn1 h).elim
        · exact (hn2 h).elim
        · exact h
        · exact (hn3 h).elim
      have hsub_a : nb E a ∩ R ⊆ R.erase r0 := fun z hz =>
        mem_erase.mpr ⟨fun h => hn1 (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
      have heq_a : nb E a ∩ R = R.erase r0 := eq_of_subset_of_card_le hsub_a (by rw [card_erase_of_mem hr0R, hR4]; omega)
      exact ⟨r0, mem_inter.mpr ⟨hr0d, hr0R⟩, fun r hr => Or.inl (mem_inter.mp (heq_a.symm ▸ hr)).1⟩
    · push_neg at hbad
      obtain ⟨r3, hr3⟩ := card_pos.mp (by omega : 0 < (nb E d ∩ R).card)
      refine ⟨r3, hr3, fun r hr => ?_⟩
      by_cases h1 : r ∈ nb E a
      · exact Or.inl h1
      · by_cases h2 : r ∈ nb E b
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hbad r (mem_of_mem_erase hr) h1 h2))
  obtain ⟨r3, hr3, hcov3⟩ := hpick3
  have hr3R := (mem_inter.mp hr3).2
  have hR3 : (R.erase r3).card = 3 := by rw [card_erase_of_mem hr3R, hR4]
  have hdec : ∀ u : V, 3 ≤ (nb E u ∩ R).card → 2 ≤ (nb E u ∩ R.erase r3).card := fun u hu => by
    have hsub : (nb E u ∩ R).erase r3 ⊆ nb E u ∩ R.erase r3 := fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hz)).1, mem_erase.mpr ⟨ne_of_mem_erase hz, (mem_inter.mp (mem_of_mem_erase hz)).2⟩⟩
    have hce : (nb E u ∩ R).card - 1 ≤ ((nb E u ∩ R).erase r3).card := by
      by_cases hm : r3 ∈ nb E u ∩ R; · rw [card_erase_of_mem hm]
      · rw [erase_eq_of_notMem hm]; omega
    have := card_le_card hsub; omega
  obtain ⟨r1, r2, r4, hr1, hr2, hr4, h12, h14, h24, h1nb, h2nb, h4nb⟩ :=
    pick_3_of_3 a b f (R.erase r3) hR3 (hdec a ha) (hdec b hb) (hdec f hf) hcov3
  exact ⟨r1, r2, r3, r4, mem_of_mem_erase hr1, mem_of_mem_erase hr2, hr3R, mem_of_mem_erase hr4,
    h12, ne_of_mem_erase hr1, h14, ne_of_mem_erase hr2, h24, (ne_of_mem_erase hr4).symm,
    h1nb, h2nb, (mem_inter.mp hr3).1, h4nb⟩

/-- Matching of 3 vertices {a, b, d} into a 4-set R4 when each has >= 2 neighbors in R4,
    or else their union in R4 has size 2 (and all 3 share the exact same 2 neighbors). -/
private lemma hall_matching_3_into_4 {E : S} {a b d : V} {R4 : B}
    (hR4 : R4.card = 4)
    (ha : 2 ≤ (nb E a ∩ R4).card) (hb : 2 ≤ (nb E b ∩ R4).card) (hd : 2 ≤ (nb E d ∩ R4).card) :
    (∃ r1 r2 r3 : V, r1 ∈ R4 ∧ r2 ∈ R4 ∧ r3 ∈ R4 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧
      r1 ∈ nb E a ∧ r2 ∈ nb E b ∧ r3 ∈ nb E d) ∨
    (∃ z1 z2 : V, z1 ∈ R4 ∧ z2 ∈ R4 ∧ z1 ≠ z2 ∧
      nb E a ∩ R4 = {z1, z2} ∧ nb E b ∩ R4 = {z1, z2} ∧ nb E d ∩ R4 = {z1, z2}) := by
  by_cases heq_ab : nb E a ∩ R4 = nb E b ∩ R4
  · by_cases heq_ad : nb E a ∩ R4 = nb E d ∩ R4
    · by_cases h3 : 3 ≤ (nb E a ∩ R4).card
      · obtain ⟨r1, hr1, r2, hr2, h12⟩ := one_lt_card.mp (by omega : 1 < (nb E a ∩ R4).card)
        have hrem : 1 ≤ ((nb E a ∩ R4) \ {r1, r2}).card := by
          have hsub : ({r1, r2} : B) ⊆ nb E a ∩ R4 := fun z hz => by
            rcases (show z = r1 ∨ z = r2 by simpa using hz) with rfl | rfl <;> assumption
          rw [card_sdiff_of_subset hsub, card_pair h12]; omega
        obtain ⟨r3, hr3⟩ := card_pos.mp hrem
        have hr3m := (mem_sdiff.mp hr3).1
        have h13 : r1 ≠ r3 := fun h => (mem_sdiff.mp hr3).2 (by simp [h])
        have h23 : r2 ≠ r3 := fun h => (mem_sdiff.mp hr3).2 (by simp [h])
        exact Or.inl ⟨r1, r2, r3, (mem_inter.mp hr1).2, (mem_inter.mp hr2).2, (mem_inter.mp hr3m).2,
          h12, h13, h23, (mem_inter.mp hr1).1, (mem_inter.mp (heq_ab ▸ hr2)).1, (mem_inter.mp (heq_ad ▸ hr3m)).1⟩
      · have h2 : (nb E a ∩ R4).card = 2 := by omega
        obtain ⟨z1, z2, h12, hEq⟩ := card_eq_two.mp h2
        have hz1 : z1 ∈ R4 := (mem_inter.mp (hEq ▸ mem_insert_self _ _)).2
        have hz2 : z2 ∈ R4 := (mem_inter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).2
        exact Or.inr ⟨z1, z2, hz1, hz2, h12, hEq, heq_ab.symm.trans hEq, heq_ad.symm.trans hEq⟩
    · -- nb a ∩ R4 = nb b ∩ R4 ≠ nb d ∩ R4
      by_cases hdiff : ((nb E d ∩ R4) \ (nb E a ∩ R4)).Nonempty
      · obtain ⟨r3, hr3⟩ := hdiff
        have hr3d := (mem_sdiff.mp hr3).1; have hr3na := (mem_sdiff.mp hr3).2
        obtain ⟨r1, hr1, r2, hr2, h12⟩ := one_lt_card.mp (by omega : 1 < (nb E a ∩ R4).card)
        have h13 : r1 ≠ r3 := fun h => hr3na (h ▸ hr1)
        have h23 : r2 ≠ r3 := fun h => hr3na (h ▸ hr2)
        exact Or.inl ⟨r1, r2, r3, (mem_inter.mp hr1).2, (mem_inter.mp hr2).2, (mem_inter.mp hr3d).2,
          h12, h13, h23, (mem_inter.mp hr1).1, (mem_inter.mp (heq_ab ▸ hr2)).1, (mem_inter.mp hr3d).1⟩
      · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hdiff
        have hgt : 3 ≤ (nb E a ∩ R4).card := by
          by_contra! hle
          have : nb E d ∩ R4 = nb E a ∩ R4 := eq_of_subset_of_card_le hdiff (by omega)
          exact heq_ad this.symm
        obtain ⟨r3, hr3⟩ := card_pos.mp (by omega : 0 < (nb E d ∩ R4).card)
        have hrem : 2 ≤ ((nb E a ∩ R4).erase r3).card := by rw [card_erase_of_mem (hdiff hr3)]; omega
        obtain ⟨r1, hr1, r2, hr2, h12⟩ := one_lt_card.mp (by omega : 1 < ((nb E a ∩ R4).erase r3).card)
        exact Or.inl ⟨r1, r2, r3, (mem_inter.mp (mem_of_mem_erase hr1)).2,
          (mem_inter.mp (mem_of_mem_erase hr2)).2, (mem_inter.mp hr3).2,
          h12, ne_of_mem_erase hr1, ne_of_mem_erase hr2,
          (mem_inter.mp (mem_of_mem_erase hr1)).1, (mem_inter.mp (heq_ab ▸ mem_of_mem_erase hr2)).1, (mem_inter.mp hr3).1⟩
  · -- nb a ∩ R4 ≠ nb b ∩ R4 => |(nb a ∪ nb b) ∩ R4| >= 3!
    have hu3 : 3 ≤ ((nb E a ∩ R4) ∪ (nb E b ∩ R4)).card := by
      by_contra! hle
      have h1 : nb E a ∩ R4 = (nb E a ∩ R4) ∪ (nb E b ∩ R4) := eq_of_subset_of_card_le subset_union_left (by omega)
      have h2 : nb E b ∩ R4 = (nb E a ∩ R4) ∪ (nb E b ∩ R4) := eq_of_subset_of_card_le subset_union_right (by omega)
      exact heq_ab (h1.trans h2.symm)
    obtain ⟨r3, hr3⟩ := card_pos.mp (by omega : 0 < (nb E d ∩ R4).card)
    have hrem_a : 1 ≤ ((nb E a ∩ R4).erase r3).card := by
      by_cases hm : r3 ∈ nb E a ∩ R4; · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    have hrem_b : 1 ≤ ((nb E b ∩ R4).erase r3).card := by
      by_cases hm : r3 ∈ nb E b ∩ R4; · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    have hrem_u : 2 ≤ (((nb E a ∩ R4).erase r3) ∪ ((nb E b ∩ R4).erase r3)).card := by
      have heq_u : ((nb E a ∩ R4) ∪ (nb E b ∩ R4)).erase r3 = ((nb E a ∩ R4).erase r3) ∪ ((nb E b ∩ R4).erase r3) :=
        erase_union_distrib _ _ _
      rw [← heq_u]
      by_cases hm : r3 ∈ (nb E a ∩ R4) ∪ (nb E b ∩ R4); · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨r1, hr1⟩ := card_pos.mp hrem_a
    by_cases h2 : (((nb E b ∩ R4).erase r3).erase r1).Nonempty
    · obtain ⟨r2, hr2⟩ := h2
      exact Or.inl ⟨r1, r2, r3, (mem_inter.mp (mem_of_mem_erase hr1)).2,
        (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hr2))).2, (mem_inter.mp hr3).2,
        (ne_of_mem_erase hr2).symm, ne_of_mem_erase hr1, ne_of_mem_erase (mem_of_mem_erase hr2),
        (mem_inter.mp (mem_of_mem_erase hr1)).1, (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hr2))).1,
        (mem_inter.mp hr3).1⟩
    · rw [not_nonempty_iff_eq_empty] at h2
      have hsub_b : (nb E b ∩ R4).erase r3 ⊆ {r1} := fun z hz => by
        by_contra hne
        have : z ∈ ((nb E b ∩ R4).erase r3).erase r1 := mem_erase.mpr ⟨mem_singleton.not.mp hne, hz⟩
        rw [h2] at this; exact notMem_empty _ this
      have hb_eq : (nb E b ∩ R4).erase r3 = {r1} := eq_of_subset_of_card_le hsub_b (by rw [card_singleton]; exact hrem_b)
      have hr1_b : r1 ∈ (nb E b ∩ R4).erase r3 := hb_eq ▸ mem_singleton_self r1
      have ha_gt : 2 ≤ ((nb E a ∩ R4).erase r3).card := by
        have hsub : ((nb E a ∩ R4).erase r3) ∪ ((nb E b ∩ R4).erase r3) ⊆ (nb E a ∩ R4).erase r3 :=
          union_subset (Subset.refl _) (by rw [hb_eq]; exact singleton_subset_iff.mpr hr1)
        have := card_le_card hsub; omega
      have ha_rem : (((nb E a ∩ R4).erase r3).erase r1).Nonempty := by
        have : 0 < (((nb E a ∩ R4).erase r3).erase r1).card := by rw [card_erase_of_mem hr1]; omega
        exact card_pos.mp this
      obtain ⟨r1', hr1'⟩ := ha_rem
      exact Or.inl ⟨r1', r1, r3, (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hr1'))).2,
        (mem_inter.mp (mem_of_mem_erase hr1_b)).2, (mem_inter.mp hr3).2,
        ne_of_mem_erase hr1', ne_of_mem_erase (mem_of_mem_erase hr1'), ne_of_mem_erase hr1_b,
        (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hr1'))).1,
        (mem_inter.mp (mem_of_mem_erase hr1_b)).1, (mem_inter.mp hr3).1⟩

/- ### 5. Core absorption assembly helpers -/

private lemma finish_absorb_u3 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hle7_A : ∀ v : V, rdeg M A v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    {T : ↑(Triples M)} (hTF : c T ∉ used c A x0)
    {y_in : V} (hy_inT : y_in ∈ T.1) (hy_inY : y_in ∈ nb (remaining M A) x0)
    {M0 : S} (hM0 : IsMatchIn (remaining M A) (univ \ T.1) M0)
    (hx0_M0 : x0 ∈ M0.biUnion id)
    (hS6_M0 : ∀ v : V, 6 ≤ rdeg M A v → v ≠ x0 → v ∈ M0.biUnion id)
    (hfor : ∀ M6 : S, IsMatchIn (remaining M A) (univ \ T.1) M6 → M0 ⊆ M6 →
      (∀ e ∈ remaining M A, e ⊆ univ \ T.1 → Disjoint e (M6.biUnion id) → False) →
      let E' := remaining M A \ (({({x0, y_in} : B)} : S) ∪ M6)
      IsForestOn E' (univ.filter fun v => PairDegree E' v = 5)) : False := by
  let E := remaining M A
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hS7_eq : univ.filter (fun v : V => rdeg M A v = 7) = {x0} := by
    obtain ⟨w, hw⟩ := card_eq_one.mp hS7eq1
    have hxm : x0 ∈ ({w} : B) := hw ▸ mem_filter.mpr ⟨mem_univ _, hrx0⟩
    rw [← mem_singleton.mp hxm] at hw; exact hw
  have hle6_ne : ∀ v : V, v ≠ x0 → rdeg M A v ≤ 6 := fun v hv => by
    by_contra! hgt
    have h7 : rdeg M A v ≤ 7 := hle7_A v
    have : v ∈ ({x0} : B) := hS7_eq ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact hv (mem_singleton.mp this)
  obtain ⟨M6, hM0sub, hM6, hM6max⟩ := extend_maximal_matching E h2E (univ \ T.1) M0 hM0
  let Mi0 : S := {({x0, y_in} : B)}
  have hMi0 : IsMatchIn E univ Mi0 := isMatchIn_insert_edge (isMatchIn_empty E univ) (mem_nb.mp hy_inY)
    (mem_univ _) (mem_univ _) (by simp)
  have hMi0_ok : ∀ e ∈ Mi0, ∀ v ∈ e, v ∈ T.1 ∨ c T ∉ used c A v := by
    intro e he v hv
    have heq : e = {x0, y_in} := mem_singleton.mp he
    rw [heq] at hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inr hTF
    · exact Or.inl hy_inT
  have hx0_nT : x0 ∉ T.1 := fun h => hTF (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
  have hdisj_mi : ({x0, y_in} : B) ∉ M6 := fun h => by
    have := hM6.2.1 _ h (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_sdiff.mp this).2 hy_inT
  have hdeg_le5 : ∀ v : V, PairDegree (E \ (Mi0 ∪ M6)) v ≤ 5 := fun v => by
    by_cases hvx : v = x0
    · subst v
      obtain ⟨e6, he6M, hx0e6⟩ := mem_biUnion_id.mp ((fun h => let ⟨e, he, hv⟩ := mem_biUnion_id.mp h; mem_biUnion_id.mpr ⟨e, hM0sub he, hv⟩) hx0_M0)
      have hne_e : ({x0, y_in} : B) ≠ e6 := fun h => hdisj_mi (h ▸ he6M)
      have hle := pairDegree_sdiff_two (E := E) (F := Mi0 ∪ M6) (e1 := {x0, y_in}) (e2 := e6)
        (mem_nb.mp hy_inY) (hM6.1 he6M) (mem_union_left _ (mem_singleton_self _)) (mem_union_right _ he6M)
        (mem_insert_self _ _) hx0e6 hne_e
      change PairDegree (E \ (Mi0 ∪ M6)) x0 + 2 ≤ rdeg M A x0 at hle; omega
    · by_cases hv6 : 6 ≤ rdeg M A v
      · obtain ⟨e6, he6M, hve6⟩ := mem_biUnion_id.mp ((fun h => let ⟨e, he, hv⟩ := mem_biUnion_id.mp h; mem_biUnion_id.mpr ⟨e, hM0sub he, hv⟩) (hS6_M0 v hv6 hvx))
        have hle := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (e1 := e6)
          (hM6.1 he6M) (mem_union_right _ he6M) hve6
        have h6 := hle6_ne v hvx
        change PairDegree (E \ (Mi0 ∪ M6)) v + 1 ≤ rdeg M A v at hle; omega
      · have hle : PairDegree (E \ (Mi0 ∪ M6)) v ≤ rdeg M A v := card_le_card (filter_subset_filter _ sdiff_subset)
        omega
  have hT_blk : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hmax_clean : ∀ e ∈ E, e ⊆ univ \ T.1 → Disjoint e (M6.biUnion id) → False := fun e he hsub hdisj => by
    have hne : e ∉ M6 := fun hm => by
      obtain ⟨u, v, _, heq⟩ := card_eq_two.mp (h2E e he)
      exact disjoint_left.mp hdisj (heq ▸ mem_insert_self _ _) (mem_biUnion_id.mpr ⟨e, hm, heq ▸ mem_insert_self _ _⟩)
    exact hM6max e he hsub hdisj
  exact absorb_one_block hM hc hA hT_blk hMi0 hMi0_ok hM6 hdeg_le5 (hfor M6 hM6 hM0sub hmax_clean)

private lemma build_M0_pairs {E : S} {U : B} {edges : List (V × V)}
    (hE : ∀ p ∈ edges, ({p.1, p.2} : B) ∈ E)
    (hU : ∀ p ∈ edges, p.1 ∈ U ∧ p.2 ∈ U)
    (hdisj : edges.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    IsMatchIn E U (edges.map (fun p => ({p.1, p.2} : B))).toFinset := by
  induction edges with
  | nil => simpa using isMatchIn_empty E U
  | cons p tl ih =>
    simp only [List.map_cons, List.toFinset_cons]
    have hhd_E := hE p (by simp)
    have hhd_U := hU p (by simp)
    have htl := ih (fun q hq => hE q (by simp [hq])) (fun q hq => hU q (by simp [hq])) (List.pairwise_cons.mp hdisj).2
    have hhd_disj := (List.pairwise_cons.mp hdisj).1
    refine isMatchIn_insert_edge htl hhd_E hhd_U.1 hhd_U.2 (fun f hf => ?_)
    simp only [List.mem_toFinset, List.mem_map] at hf
    obtain ⟨q, hq, rfl⟩ := hf
    have hd := hhd_disj q hq
    exact ⟨fun hp1 => by simp only [mem_insert, mem_singleton] at hp1; rcases hp1 with h | h; exact hd.1 h; exact hd.2.1 h,
           fun hp2 => by simp only [mem_insert, mem_singleton] at hp2; rcases hp2 with h | h; exact hd.2.2.1 h; exact hd.2.2.2 h⟩

/-- Pick T ∈ R_good avoiding at most 1 bad block per w ∈ S6W (when S6W.card ≤ 3, using |R_good| ≥ 3 or 4),
    and optionally avoiding {w8, w9} ⊆ T.1 (at most 1 block by QuadFrame.linear). -/
private lemma exists_good_T_avoid {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {A : Assign} {R : Finset ↑(Triples M)} {S_bad : B}
    (hS6 : ∀ w ∈ S_bad, rdeg M A w = 6)
    (hcard : S_bad.card < R.card) :
    ∃ T ∈ R, ∀ w ∈ S_bad, (T.1 ∩ nb (remaining M A) w).card ≤ 3 := by
  let Bad := S_bad.biUnion fun w => R.filter fun T => 4 ≤ (T.1 ∩ nb (remaining M A) w).card
  have hBad_le : Bad.card ≤ S_bad.card := by
    calc Bad.card ≤ ∑ w ∈ S_bad, (R.filter fun T => 4 ≤ (T.1 ∩ nb (remaining M A) w).card).card := card_biUnion_le
      _ ≤ ∑ _w ∈ S_bad, 1 := sum_le_sum (fun w hw => card_bad_blocks_nb_le_one hL hM R (E := remaining M A) (by rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) w]; exact hS6 w hw))
      _ = S_bad.card := by simp
  have hpos : 0 < (R \ Bad).card := by
    have h1 := card_sdiff_add_card_inter R Bad
    have h2 : (R ∩ Bad).card ≤ Bad.card := card_le_card inter_subset_right
    omega
  obtain ⟨T, hT⟩ := card_pos.mp hpos
  refine ⟨T, (mem_sdiff.mp hT).1, fun w hw => ?_⟩
  by_contra! hgt
  exact (mem_sdiff.mp hT).2 (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨(mem_sdiff.mp hT).1, hgt⟩⟩)

private lemma exists_good_T_avoid_pair {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {A : Assign} {R : Finset ↑(Triples M)} {S_bad : B} {a b : V} (hab : a ≠ b)
    (hS6 : ∀ w ∈ S_bad, rdeg M A w = 6)
    (hcard : S_bad.card + 1 < R.card) :
    ∃ T ∈ R, ¬ (a ∈ T.1 ∧ b ∈ T.1) ∧ ∀ w ∈ S_bad, (T.1 ∩ nb (remaining M A) w).card ≤ 3 := by
  let Bad1 := S_bad.biUnion fun w => R.filter fun T => 4 ≤ (T.1 ∩ nb (remaining M A) w).card
  let Bad2 := R.filter fun T => a ∈ T.1 ∧ b ∈ T.1
  have hBad1 : Bad1.card ≤ S_bad.card := by
    calc Bad1.card ≤ ∑ w ∈ S_bad, (R.filter fun T => 4 ≤ (T.1 ∩ nb (remaining M A) w).card).card := card_biUnion_le
      _ ≤ ∑ _w ∈ S_bad, 1 := sum_le_sum (fun w hw => card_bad_blocks_nb_le_one hL hM R (E := remaining M A) (by rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) w]; exact hS6 w hw))
      _ = S_bad.card := by simp
  have hBad2 : Bad2.card ≤ 1 := Finset.card_le_one.mpr fun T1 h1 T2 h2 => by
    have ⟨ha1, hb1⟩ := (mem_filter.mp h1).2
    have ⟨ha2, hb2⟩ := (mem_filter.mp h2).2
    by_contra hne
    have hle1 := QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1) T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) (fun h => hne (Subtype.ext h))
    have hsub : ({a, b} : B) ⊆ T1.1 ∩ T2.1 := fun z hz => by rcases (show z = a ∨ z = b by simpa using hz) with rfl | rfl; exact mem_inter.mpr ⟨ha1, ha2⟩; exact mem_inter.mpr ⟨hb1, hb2⟩
    have := card_le_card hsub; rw [card_pair hab] at this; omega
  have hpos : 0 < (R \ (Bad1 ∪ Bad2)).card := by
    have h1 := card_sdiff_add_card_inter R (Bad1 ∪ Bad2)
    have h2 : (R ∩ (Bad1 ∪ Bad2)).card ≤ (Bad1 ∪ Bad2).card := card_le_card inter_subset_right
    have h3 := card_union_le Bad1 Bad2
    omega
  obtain ⟨T, hT⟩ := card_pos.mp hpos
  refine ⟨T, (mem_sdiff.mp hT).1, fun h => (mem_sdiff.mp hT).2 (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hT).1, h⟩)),
    fun w hw => ?_⟩
  by_contra! hgt
  exact (mem_sdiff.mp hT).2 (mem_union_left _ (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨(mem_sdiff.mp hT).1, hgt⟩⟩))

/- ### 6. Main u0 = 3 absorption case proofs (modular) -/

private lemma u3_ind_b10_contradiction {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 w8 w9 w10 w11 : V} (hrx0 : rdeg M A x0 = 7) (hu0 : (used c A x0).card = 3)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5le1 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1)
    {T0 : ↑(Triples M)} (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    {c1 c2 : I} (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    (hWeq : (univ : B) \ insert x0 (nb (remaining M A) x0) = {w8, w9, w10, w11})
    (h89 : w8 ≠ w9) (h810 : w8 ≠ w10) (h811 : w8 ≠ w11)
    (h910 : w9 ≠ w10) (h911 : w9 ≠ w11) (h1011 : w10 ≠ w11)
    (hS6eq : (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w) = {w8, w10, w11})
    (hno810 : ({w8, w10} : B) ∉ remaining M A) (hno811 : ({w8, w11} : B) ∉ remaining M A)
    (hw9nbr : ({w8, w9} : B) ∈ remaining M A ∨ ({w10, w9} : B) ∈ remaining M A ∨ ({w11, w9} : B) ∈ remaining M A) : False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let S6W := W.filter fun w => 6 ≤ rdeg M A w
  let Y5 := Y.filter fun y => rdeg M A y = 5
  let F := (univ : Finset I) \ used c A x0
  let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hno1011 : ({w10, w11} : B) ∉ E := block_no_pair_edge hL hM hw10T0 hw11T0
  have hWeq' : W = {w8, w9, w10, w11} := hWeq
  have hS6eq' : S6W = {w8, w10, w11} := hS6eq
  have hS6_3 : S6W.card = 3 := by
    rw [hS6eq', card_insert_of_notMem (by simp [h810, h811]), card_pair h1011]
  have hRge3 : 3 ≤ R_good.card :=
    (u3_rgood_ge hL hM hc hA hmin hrx0 hu0 hYle5 hxT0 hw10T0 hw11T0 hA8 hA9 hWeq h89 h810 h811 h910 h911 h1011).1 (by change S6W.card ≤ 3; omega)
  have hS7_eq : univ.filter (fun v : V => rdeg M A v = 7) = {x0} := by
    obtain ⟨w, hw⟩ := card_eq_one.mp hS7eq1
    have hxm : x0 ∈ ({w} : B) := hw ▸ mem_filter.mpr ⟨mem_univ _, hrx0⟩
    rw [← mem_singleton.mp hxm] at hw; exact hw
  have hr_eq6 : ∀ w ∈ S6W, rdeg M A w = 6 := fun w hw => by
    have hge := (mem_filter.mp hw).2
    have hle7 := hle7_all A hA (le_refl _) w
    have hne : w ≠ x0 := fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_insert.mpr (Or.inl h))
    have hne7 : rdeg M A w ≠ 7 := fun h => hne (mem_singleton.mp (hS7_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
    omega
  have h8S : w8 ∈ S6W := by rw [hS6eq']; simp
  have h10S : w10 ∈ S6W := by rw [hS6eq']; simp
  have h11S : w11 ∈ S6W := by rw [hS6eq']; simp
  have hw8W : w8 ∈ W := (mem_filter.mp h8S).1
  have hw10W : w10 ∈ W := (mem_filter.mp h10S).1
  have hw11W : w11 ∈ W := (mem_filter.mp h11S).1
  have hw9W : w9 ∈ W := by change w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0); rw [hWeq]; simp
  have h8x : w8 ≠ x0 := fun h => (mem_sdiff.mp hw8W).2 (mem_insert.mpr (Or.inl h))
  have h9x : w9 ≠ x0 := fun h => (mem_sdiff.mp hw9W).2 (mem_insert.mpr (Or.inl h))
  have h10x : w10 ≠ x0 := fun h => (mem_sdiff.mp hw10W).2 (mem_insert.mpr (Or.inl h))
  have h11x : w11 ≠ x0 := fun h => (mem_sdiff.mp hw11W).2 (mem_insert.mpr (Or.inl h))
  have hw8_nY : w8 ∉ Y := fun h => (mem_sdiff.mp hw8W).2 (mem_insert.mpr (Or.inr h))
  have hw9_nY : w9 ∉ Y := fun h => (mem_sdiff.mp hw9W).2 (mem_insert.mpr (Or.inr h))
  have hw10_nY : w10 ∉ Y := fun h => (mem_sdiff.mp hw10W).2 (mem_insert.mpr (Or.inr h))
  have hw11_nY : w11 ∉ Y := fun h => (mem_sdiff.mp hw11W).2 (mem_insert.mpr (Or.inr h))
  -- Avoid bad blocks for w8 and w10 (2 < 3 <= R_good.card)
  obtain ⟨T, hTR, hT_bad⟩ := exists_good_T_avoid hL hM (R := R_good) (S_bad := {w8, w10})
    (fun w hw => hr_eq6 w (by rcases (show w = w8 ∨ w = w10 by simpa using hw) with rfl | rfl; exact h8S; exact h10S))
    (by rw [card_pair h810]; omega)
  have hTF : c T ∉ used c A x0 := (mem_sdiff.mp (mem_filter.mp hTR).2.1).2
  have hTYne : (T.1 ∩ Y).Nonempty := (mem_filter.mp hTR).2.2.1
  have hTdisj : Disjoint T.1 S6W := (mem_filter.mp hTR).2.2.2
  have hx0_nT : x0 ∉ T.1 := fun h => hTF (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
  have h8_nT : w8 ∉ T.1 := fun h => disjoint_left.mp hTdisj h h8S
  have h10_nT : w10 ∉ T.1 := fun h => disjoint_left.mp hTdisj h h10S
  have h11_nT : w11 ∉ T.1 := fun h => disjoint_left.mp hTdisj h h11S
  let U := insert w9 Y
  have hU8 : U.card = 8 := by rw [card_insert_of_notMem hw9_nY, hY7]
  have hTsubU : T.1 ⊆ U := fun v hv => by
    by_cases hvY : v ∈ Y
    · exact mem_insert_of_mem hvY
    · have hvnx : v ≠ x0 := fun h => hx0_nT (h ▸ hv)
      have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | hY; exact hvnx rfl; exact hvY hY⟩
      rw [hWeq'] at hvW; simp only [mem_insert, mem_singleton] at hvW
      rcases hvW with rfl | rfl | rfl | rfl
      · exact (h8_nT hv).elim
      · exact mem_insert_self _ _
      · exact (h10_nT hv).elim
      · exact (h11_nT hv).elim
  let R_out := U \ T.1
  have hR_out_sub : R_out ⊆ univ \ T.1 := fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
  have hR_out_card : R_out.card = 8 - T.1.card := by rw [card_sdiff_of_subset hTsubU, hU8]
  have hT_ge3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
  have hT_le4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
  have hnb_subU : ∀ w ∈ S6W, nb E w ⊆ U := fun w hw v hv => by
    have hvw : ({w, v} : B) ∈ E := mem_nb.mp hv
    by_cases hvY : v ∈ Y
    · exact mem_insert_of_mem hvY
    · have hvnx : v ≠ x0 := fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_insert.mpr (Or.inr (mem_nb.mpr (Finset.pair_comm w x0 ▸ h ▸ hvw))))
      have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | hY; exact hvnx rfl; exact hvY hY⟩
      rw [hWeq'] at hvW; simp only [mem_insert, mem_singleton] at hvW
      have hwS : w = w8 ∨ w = w10 ∨ w = w11 := by rw [hS6eq'] at hw; simpa using hw
      rcases hwS with hw' | hw' | hw' <;> rcases hvW with hv' | hv' | hv' | hv' <;> (rw [hw', hv'] at hvw; rw [hw', hv'] at hv; rw [hv'])
      · exact (not_self_nb h2E w8 hv).elim
      · exact mem_insert_self _ _
      · exact (hno810 hvw).elim
      · exact (hno811 hvw).elim
      · exact (hno810 (Finset.pair_comm w10 w8 ▸ hvw)).elim
      · exact mem_insert_self _ _
      · exact (not_self_nb h2E w10 hv).elim
      · exact (hno1011 hvw).elim
      · exact (hno811 (Finset.pair_comm w11 w8 ▸ hvw)).elim
      · exact mem_insert_self _ _
      · exact (hno1011 (Finset.pair_comm w11 w10 ▸ hvw)).elim
      · exact (not_self_nb h2E w11 hv).elim
  have hnb_Rout : ∀ w ∈ S6W, (nb E w ∩ R_out).card = 6 - (T.1 ∩ nb E w).card := fun w hw => by
    have hdisj : Disjoint (nb E w ∩ R_out) (T.1 ∩ nb E w) := disjoint_left.mpr fun z h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).1
    have hunion : (nb E w ∩ R_out) ∪ (T.1 ∩ nb E w) = nb E w := by
      ext z; simp only [mem_union, mem_inter, mem_sdiff, R_out]
      exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.2),
        fun hz => by by_cases hzT : z ∈ T.1; exact Or.inr ⟨hzT, hz⟩; exact Or.inl ⟨hz, hnb_subU w hw hz, hzT⟩⟩
    have hc' := card_union_of_disjoint hdisj
    rw [hunion, nb_card h2E w] at hc'
    have h6 : PairDegree E w = 6 := hr_eq6 w hw
    omega
  -- Choose y_in ∈ T.1 ∩ Y (preferring Y5 if Y5 intersects T.1)
  have hpick_yin : ∃ y_in ∈ T.1 ∩ Y, ∀ y ∈ Y5, y ∈ T.1 → y = y_in := by
    by_cases hhit : (Y5 ∩ T.1).Nonempty
    · obtain ⟨y, hy⟩ := hhit
      exact ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).1⟩,
        fun y' hy' _ => card_le_one.mp hY5le1 y' hy' y (mem_inter.mp hy).1⟩
    · obtain ⟨y, hy⟩ := hTYne
      exact ⟨y, hy, fun y' hy' hy'T => (hhit ⟨y', mem_inter.mpr ⟨hy', hy'T⟩⟩).elim⟩
  obtain ⟨y_in, hy_inm, hy_in_Y5⟩ := hpick_yin
  have hy_inT := (mem_inter.mp hy_inm).1; have hy_inY := (mem_inter.mp hy_inm).2
  -- Helper: given a 4-edge matching M0 = {{x0, r4}, {w8, r1}, {w10, r2}, {w11, r3}} in R_out covering Y5 \ T.1, absorb!
  have hfinish : ∀ r1 r2 r3 r4 : V,
      r1 ∈ R_out → r2 ∈ R_out → r3 ∈ R_out → r4 ∈ R_out →
      r1 ≠ r2 → r1 ≠ r3 → r1 ≠ r4 → r2 ≠ r3 → r2 ≠ r4 → r3 ≠ r4 →
      r1 ∈ nb E w8 → r2 ∈ nb E w10 → r3 ∈ nb E w11 → r4 ∈ Y →
      (∀ y ∈ Y5, y ∉ T.1 → y = r1 ∨ y = r2 ∨ y = r3 ∨ y = r4) → False := by
    intro r1 r2 r3 r4 hr1 hr2 hr3 hr4 h12 h13 h14 h23 h24 h34 h1nb h2nb h3nb h4Y hY5cov
    have hr_ne_W : ∀ r ∈ R_out, r ≠ x0 ∧ r ≠ w8 ∧ r ≠ w10 ∧ r ≠ w11 := fun r hr => by
      have hrU := (mem_sdiff.mp hr).1
      rcases mem_insert.mp hrU with hr9 | hrY
      · rw [hr9]; exact ⟨h9x, h89.symm, h910, h911⟩
      · exact ⟨fun h => by have h' := hrY; rw [h] at h'; exact not_self_nb h2E x0 h', fun h => hw8_nY (h ▸ hrY),
          fun h => hw10_nY (h ▸ hrY), fun h => hw11_nY (h ▸ hrY)⟩
    have hn1 := hr_ne_W r1 hr1; have hn2 := hr_ne_W r2 hr2; have hn3 := hr_ne_W r3 hr3; have hn4 := hr_ne_W r4 hr4
    let edges : List (V × V) := [(x0, r4), (w8, r1), (w10, r2), (w11, r3)]
    let M0 : S := (edges.map (fun p => ({p.1, p.2} : B))).toFinset
    have hM0 : IsMatchIn E (univ \ T.1) M0 := build_M0_pairs
      (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact mem_nb.mp h4Y
          · exact mem_nb.mp h1nb
          · exact mem_nb.mp h2nb
          · exact mem_nb.mp h3nb)
      (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hx0_nT⟩, hR_out_sub hr4⟩
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, h8_nT⟩, hR_out_sub hr1⟩
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, h10_nT⟩, hR_out_sub hr2⟩
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, h11_nT⟩, hR_out_sub hr3⟩)
      (by simp only [edges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
          refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun _ h => False.elim h⟩
          · rcases hq with rfl | rfl | rfl
            · exact ⟨h8x.symm, hn1.1.symm, hn4.2.1, h14.symm⟩
            · exact ⟨h10x.symm, hn2.1.symm, hn4.2.2.1, h24.symm⟩
            · exact ⟨h11x.symm, hn3.1.symm, hn4.2.2.2, h34.symm⟩
          · rcases hq with rfl | rfl
            · exact ⟨h810, hn2.2.1.symm, hn1.2.2.1, h12⟩
            · exact ⟨h811, hn3.2.1.symm, hn1.2.2.2, h13⟩
          · rcases hq with rfl
            exact ⟨h1011, hn3.2.2.1.symm, hn2.2.2.2, h23⟩)
    have hmemM0 : ∀ p ∈ edges, p.1 ∈ M0.biUnion id ∧ p.2 ∈ M0.biUnion id := fun p hp =>
      ⟨mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_self _ _⟩,
       mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩⟩
    refine finish_absorb_u3 hL hM hc hA (hle7_all A hA (le_refl _)) hS7eq1 hrx0 hYle5 hTF hy_inT hy_inY hM0
      (hmemM0 (x0, r4) (by simp [edges])).1
      (fun v hv6 hvnx => by
        have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by
          rcases mem_insert.mp h with rfl | hvY; exact hvnx rfl; have := hYle5 v hvY; omega⟩
        have hvS : v ∈ S6W := mem_filter.mpr ⟨hvW, hv6⟩
        rw [hS6eq'] at hvS; simp only [mem_insert, mem_singleton] at hvS
        rcases hvS with hv' | hv' | hv' <;> rw [hv']
        · exact (hmemM0 (w8, r1) (by simp [edges])).1
        · exact (hmemM0 (w10, r2) (by simp [edges])).1
        · exact (hmemM0 (w11, r3) (by simp [edges])).1)
      (fun M6 hM6 hM0sub _ => by
        intro E'
        let X5' := univ.filter fun v => PairDegree E' v = 5
        have hX5_sub : X5' ⊆ insert x0 W := fun v hv => by
          by_cases hvx : v = x0; · exact mem_insert.mpr (Or.inl hvx)
          by_cases hvY : v ∈ Y
          · exfalso
            have hv5 : rdeg M A v = 5 := by
              have hle : PairDegree E' v ≤ rdeg M A v := card_le_card (filter_subset_filter _ sdiff_subset)
              have h5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
              have hle5 := hYle5 v hvY; omega
            have hvY5 : v ∈ Y5 := mem_filter.mpr ⟨hvY, hv5⟩
            by_cases hvT : v ∈ T.1
            · have heq := hy_in_Y5 v hvY5 hvT
              have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := {x0, y_in})
                (mem_nb.mp hy_inY) (mem_union_left _ (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton.mpr heq))
              have h5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
              change PairDegree E' v + 1 ≤ rdeg M A v at hle; omega
            · have hvM0 : v ∈ M0.biUnion id := by
                rcases hY5cov v hvY5 hvT with hv' | hv' | hv' | hv' <;> rw [hv']
                · exact (hmemM0 (w8, r1) (by simp [edges])).2
                · exact (hmemM0 (w10, r2) (by simp [edges])).2
                · exact (hmemM0 (w11, r3) (by simp [edges])).2
                · exact (hmemM0 (x0, r4) (by simp [edges])).2
              obtain ⟨e6, he6M, hve6⟩ := mem_biUnion_id.mp ((fun h => let ⟨e, he, hv⟩ := mem_biUnion_id.mp h; mem_biUnion_id.mpr ⟨e, hM0sub he, hv⟩) hvM0)
              have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := e6)
                (hM6.1 he6M) (mem_union_right _ he6M) hve6
              have h5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
              change PairDegree E' v + 1 ≤ rdeg M A v at hle; omega
          · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_insert.mp h with rfl | hY; exact hvx rfl; exact hvY hY⟩))
        have hforW : IsForestOn E' W := by
          refine forest_of_card_le_four_no_tri_no_c4 (fun e he => h2E e (mem_sdiff.mp he).1)
            (by rw [hWeq', card_insert_of_notMem (by simp [h89, h810, h811]),
                    card_insert_of_notMem (by simp [h910, h911]), card_pair h1011])
            (fun a ha b hb d hd hab had hbd he1 he2 he3 => by
              rw [hWeq'] at ha hb hd; simp only [mem_insert, mem_singleton] at ha hb hd
              have h1 := (mem_sdiff.mp he1).1; have h2 := (mem_sdiff.mp he2).1; have h3 := (mem_sdiff.mp he3).1
              have hsymE : ∀ {x y : V}, ({x, y} : B) ∈ E → ({y, x} : B) ∈ E := fun {x y} h => Finset.pair_comm x y ▸ h
              rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl
              all_goals first
                | exact (hab rfl).elim | exact (had rfl).elim | exact (hbd rfl).elim
                | exact hno810 h1 | exact hno810 (hsymE h1)
                | exact hno810 h2 | exact hno810 (hsymE h2)
                | exact hno810 h3 | exact hno810 (hsymE h3)
                | exact hno811 h1 | exact hno811 (hsymE h1)
                | exact hno811 h2 | exact hno811 (hsymE h2)
                | exact hno811 h3 | exact hno811 (hsymE h3)
                | exact hno1011 h1 | exact hno1011 (hsymE h1)
                | exact hno1011 h2 | exact hno1011 (hsymE h2)
                | exact hno1011 h3 | exact hno1011 (hsymE h3))
            (fun p hp q hq r hr s hs hpq hpr hps hqr hqs hrs he1 he2 he3 he4 _ _ => by
              have hc4 := c4_of_nonedge h89 h810 h811 h910 h911 h1011 (fun h => hno1011 (mem_sdiff.mp h).1)
                (hWeq' ▸ hp) (hWeq' ▸ hq) (hWeq' ▸ hr) (hWeq' ▸ hs) hpq hpr hps hqr hqs hrs he1 he2 he3 he4
              exact hno810 (mem_sdiff.mp hc4.1).1)
        have hfor_ins : IsForestOn E' (insert x0 W) := forest_insert_deg_le1 (fun e he => h2E e (mem_sdiff.mp he).1) hforW (by
          have hsub : nb E' x0 ∩ W ⊆ ∅ := fun v hv => by
            have hvY : v ∈ Y := mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
            exact False.elim ((mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_insert.mpr (Or.inr hvY)))
          have h0 := card_le_card hsub; rw [card_empty] at h0; exact le_trans h0 (by decide))
        exact forest_of_subset hX5_sub hfor_ins)
  -- Split on |T.1| = 4 vs |T.1| = 3
  by_cases hT4 : T.1.card = 4
  · have hR4 : R_out.card = 4 := by rw [hR_out_card, hT4]
    have ha : 3 ≤ (nb E w8 ∩ R_out).card := by
      rw [hnb_Rout w8 h8S]; have : (T.1 ∩ nb E w8).card ≤ 3 := hT_bad w8 (by simp); omega
    have hb : 3 ≤ (nb E w10 ∩ R_out).card := by
      rw [hnb_Rout w10 h10S]; have : (T.1 ∩ nb E w10).card ≤ 3 := hT_bad w10 (by simp); omega
    have hd : 2 ≤ (nb E w11 ∩ R_out).card := by
      rw [hnb_Rout w11 h11S]; have : (T.1 ∩ nb E w11).card ≤ T.1.card := card_le_card inter_subset_left; omega
    have hf : 3 ≤ (nb E x0 ∩ R_out).card := by
      have hsub : R_out.erase w9 ⊆ nb E x0 ∩ R_out := fun z hz => by
        have hzR := mem_of_mem_erase hz
        have hzY : z ∈ Y := by
          rcases mem_insert.mp (mem_sdiff.mp hzR).1 with rfl | hY
          · exact (ne_of_mem_erase hz rfl).elim
          · exact hY
        exact mem_inter.mpr ⟨hzY, hzR⟩
      have := card_le_card hsub
      by_cases hw9R : w9 ∈ R_out
      · rw [card_erase_of_mem hw9R, hR4] at this; omega
      · rw [erase_eq_of_notMem hw9R, hR4] at this; omega
    have hcov : ∀ r ∈ R_out, r ∈ nb E w8 ∨ r ∈ nb E w10 ∨ r ∈ nb E w11 ∨ r ∈ nb E x0 := fun r hr => by
      rcases mem_insert.mp (mem_sdiff.mp hr).1 with rfl | hrY
      · rcases hw9nbr with h | h | h
        · exact Or.inl (mem_nb.mpr h)
        · exact Or.inr (Or.inl (mem_nb.mpr h))
        · exact Or.inr (Or.inr (Or.inl (mem_nb.mpr h)))
      · exact Or.inr (Or.inr (Or.inr hrY))
    obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, h12, h13, h14, h23, h24, h34, h1nb, h2nb, h3nb, h4nb⟩ :=
      hall_matching_4 hR4 ha hb hd hf hcov
    have hReq : R_out = {r1, r2, r3, r4} := (eq_of_subset_of_card_le
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      (by rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]), card_pair h34, hR4])).symm
    exact hfinish r1 r2 r3 r4 hr1 hr2 hr3 hr4 h12 h13 h14 h23 h24 h34 h1nb h2nb h3nb h4nb
      (fun y hyY5 hynT => by
        have hyR : y ∈ R_out := mem_sdiff.mpr ⟨mem_insert_of_mem (mem_filter.mp hyY5).1, hynT⟩
        rw [hReq] at hyR; simpa only [mem_insert, mem_singleton] using hyR)
  · have hT3 : T.1.card = 3 := by omega
    have hR5 : R_out.card = 5 := by rw [hR_out_card, hT3]
    have hw_ge3 : ∀ w ∈ S6W, 3 ≤ (nb E w ∩ R_out).card := fun w hw => by
      rw [hnb_Rout w hw]; have : (T.1 ∩ nb E w).card ≤ T.1.card := card_le_card inter_subset_left; omega
    -- Pick y_star ∈ R_out ∩ Y: if Y5 has an element outside T.1, pick it; otherwise pick any element of R_out ∩ Y!
    have hpick_ys : ∃ ys ∈ R_out, ys ∈ Y ∧ (∀ y ∈ Y5, y ∉ T.1 → y = ys) := by
      by_cases hhit : (Y5 \ T.1).Nonempty
      · obtain ⟨y, hy⟩ := hhit
        exact ⟨y, mem_sdiff.mpr ⟨mem_insert_of_mem (mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩,
          (mem_filter.mp (mem_sdiff.mp hy).1).1,
          fun y' hy' _ => card_le_one.mp hY5le1 y' hy' y (mem_sdiff.mp hy).1⟩
      · have hpos : 0 < (R_out.erase w9).card := by
          by_cases hm : w9 ∈ R_out; · rw [card_erase_of_mem hm, hR5]; omega
          · rw [erase_eq_of_notMem hm, hR5]; omega
        obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hyY : y ∈ Y := (mem_insert.mp (mem_sdiff.mp (mem_of_mem_erase hy)).1).resolve_left (ne_of_mem_erase hy)
        exact ⟨y, mem_of_mem_erase hy, hyY, fun y' hy' hynT => (hhit ⟨y', mem_sdiff.mpr ⟨hy', hynT⟩⟩).elim⟩
    obtain ⟨ys, hysR, hysY, hys_cov⟩ := hpick_ys
    let R4 := R_out.erase ys
    have hR4 : R4.card = 4 := by rw [card_erase_of_mem hysR, hR5]
    have hge2 : ∀ w ∈ S6W, 2 ≤ (nb E w ∩ R4).card := fun w hw => by
      have hsub : (nb E w ∩ R_out).erase ys ⊆ nb E w ∩ R4 := fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hz)).1, mem_erase.mpr ⟨ne_of_mem_erase hz, (mem_inter.mp (mem_of_mem_erase hz)).2⟩⟩
      have hce : (nb E w ∩ R_out).card - 1 ≤ ((nb E w ∩ R_out).erase ys).card := by
        by_cases hm : ys ∈ nb E w ∩ R_out; · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      have := card_le_card hsub; have := hw_ge3 w hw; omega
    rcases hall_matching_3_into_4 hR4 (hge2 w8 h8S) (hge2 w10 h10S) (hge2 w11 h11S) with
      ⟨r1, r2, r3, hr1, hr2, hr3, h12, h13, h23, h1nb, h2nb, h3nb⟩ |
      ⟨z1, z2, hz1, hz2, hz12, ha_eq, hb_eq, hd_eq⟩
    · exact hfinish r1 r2 r3 ys (mem_of_mem_erase hr1) (mem_of_mem_erase hr2) (mem_of_mem_erase hr3) hysR
        h12 h13 (ne_of_mem_erase hr1) h23 (ne_of_mem_erase hr2) (ne_of_mem_erase hr3)
        h1nb h2nb h3nb hysY (fun y hy hynT => Or.inr (Or.inr (Or.inr (hys_cov y hy hynT))))
    · -- All 3 of w8, w10, w11 have nb ∩ R4 = {z1, z2}, so all 3 MUST be adjacent to ys!
      have hys_in_8 : ys ∈ nb E w8 := by
        by_contra hn
        have hsub : nb E w8 ∩ R_out ⊆ nb E w8 ∩ R4 := fun z hz =>
          mem_inter.mpr ⟨(mem_inter.mp hz).1, mem_erase.mpr ⟨fun h => hn (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩⟩
        have := card_le_card hsub; rw [ha_eq, card_pair hz12] at this; have := hw_ge3 w8 h8S; omega
      have hrem2 : (R4 \ {z1, z2}).card = 2 := by
        have hsub : ({z1, z2} : B) ⊆ R4 := fun z hz => by rcases (show z = z1 ∨ z = z2 by simpa using hz) with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub, hR4, card_pair hz12]
      have hremY : ((R4 \ {z1, z2}).erase w9).Nonempty := by
        have : 0 < ((R4 \ {z1, z2}).erase w9).card := by
          by_cases hm : w9 ∈ R4 \ {z1, z2}; · rw [card_erase_of_mem hm, hrem2]; omega
          · rw [erase_eq_of_notMem hm, hrem2]; omega
        exact card_pos.mp this
      obtain ⟨u, hu⟩ := hremY
      have huR4 := (mem_sdiff.mp (mem_of_mem_erase hu)).1
      have hu_n12 := (mem_sdiff.mp (mem_of_mem_erase hu)).2
      have huR : u ∈ R_out := mem_of_mem_erase huR4
      have huY : u ∈ Y := (mem_insert.mp (mem_sdiff.mp huR).1).resolve_left (ne_of_mem_erase hu)
      have hz1_10 : z1 ∈ nb E w10 := (mem_inter.mp (hb_eq ▸ mem_insert_self _ _)).1
      have hz2_11 : z2 ∈ nb E w11 := (mem_inter.mp (hd_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      exact hfinish ys z1 z2 u hysR (mem_of_mem_erase hz1) (mem_of_mem_erase hz2) huR
        (ne_of_mem_erase hz1).symm (ne_of_mem_erase hz2).symm (ne_of_mem_erase huR4).symm
        hz12 (fun h => hu_n12 (by simp [h])) (fun h => hu_n12 (by simp [h]))
        hys_in_8 hz1_10 hz2_11 huY (fun y hy hynT => Or.inl (hys_cov y hy hynT))

/- ### 7. Main absorption for Y5.card <= 1 (non-independent-S6W3) and Y5.card = 2 -/

set_option maxHeartbeats 800000 in
private lemma u3_absorb_common {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 w8 w9 w10 w11 : V} (hrx0 : rdeg M A x0 = 7) (hu0 : (used c A x0).card = 3)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5_ind : ∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
      ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A)
    (hY5le2 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2)
    {T0 : ↑(Triples M)} (hxT0 : x0 ∈ T0.1) (hw10T0 : w10 ∈ T0.1) (hw11T0 : w11 ∈ T0.1)
    {c1 c2 : I} (hA8 : (({x0, w8} : B), c1) ∈ A) (hA9 : (({x0, w9} : B), c2) ∈ A)
    (hWeq : (univ : B) \ insert x0 (nb (remaining M A) x0) = {w8, w9, w10, w11})
    (h89 : w8 ≠ w9) (h810 : w8 ≠ w10) (h811 : w8 ≠ w11)
    (h910 : w9 ≠ w10) (h911 : w9 ≠ w11) (h1011 : w10 ≠ w11)
    (hS6le3 : (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3)
    (hS63_Y5le1 : (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card = 3 →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1)
    (hS63_edge : (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card = 3 →
      ∃ a b, a ∈ (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w) ∧
        b ∈ (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w) ∧
        a ≠ b ∧ ({a, b} : B) ∈ remaining M A)
    (hno_tri_S6 : ∀ u : V, (u = w10 ∨ u = w11) → (6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9) →
      5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → 5 ≤ rdeg M A u →
      ({w8, w9} : B) ∈ remaining M A → ({w8, u} : B) ∈ remaining M A → ({w9, u} : B) ∈ remaining M A → False)
    (hT12_deg1 : ∀ (T : ↑(Triples M)) (y1 y2 : V), c T ∉ used c A x0 →
      y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
      y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
      y1 ∈ T.1 → y2 ∈ T.1 →
      (nb (remaining M A) y2 ∩ (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 5 ≤ rdeg M A w)).card ≤ 1)
    (hY52_nopath : ∀ (T : ↑(Triples M)) (y1 y2 : V),
      c T ∉ used c A x0 → (T.1 ∩ (nb (remaining M A) x0 \ {y1, y2})).Nonempty →
      Disjoint T.1 (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w) →
      ¬ (w8 ∈ T.1 ∧ w9 ∈ T.1) →
      y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
      y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
      ∀ (XW : B), XW ⊆ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      (∀ w ∈ XW, 5 ≤ rdeg M A w) →
      ∀ p ∈ XW, ∀ q ∈ XW, p ≠ q →
      (6 ≤ rdeg M A p ∨ p ∈ T.1) → (6 ≤ rdeg M A q ∨ q ∈ T.1) →
      ({y2, p} : B) ∈ remaining M A → ({y2, q} : B) ∈ remaining M A →
      ({p, q} : B) ∉ remaining M A ∧
      (∀ r ∈ XW, ({p, r} : B) ∈ remaining M A → ({r, q} : B) ∉ remaining M A) ∧
      (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({p, r1} : B) ∈ remaining M A → ({r1, r2} : B) ∈ remaining M A → ({r2, q} : B) ∉ remaining M A)) :
    False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let S6W := W.filter fun w => 6 ≤ rdeg M A w
  let Y5 := Y.filter fun y => rdeg M A y = 5
  let F := (univ : Finset I) \ used c A x0
  let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hno1011 : ({w10, w11} : B) ∉ E := block_no_pair_edge hL hM hw10T0 hw11T0
  have hWeq' : W = {w8, w9, w10, w11} := hWeq
  have hw8W : w8 ∈ W := by change w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0); rw [hWeq]; simp
  have hw9W : w9 ∈ W := by change w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0); rw [hWeq]; simp
  have hw10W : w10 ∈ W := by change w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0); rw [hWeq]; simp
  have hw11W : w11 ∈ W := by change w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0); rw [hWeq]; simp
  have hW_nx0 : ∀ w ∈ W, w ≠ x0 := fun w hw h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl h))
  have hW_nY : ∀ w ∈ W, w ∉ Y := fun w hw h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inr h))
  have hS7_eq : univ.filter (fun v : V => rdeg M A v = 7) = {x0} := by
    obtain ⟨w, hw⟩ := card_eq_one.mp hS7eq1
    have hxm : x0 ∈ ({w} : B) := hw ▸ mem_filter.mpr ⟨mem_univ _, hrx0⟩
    rw [← mem_singleton.mp hxm] at hw; exact hw
  have hr_eq6 : ∀ w ∈ S6W, rdeg M A w = 6 := fun w hw => by
    have hge := (mem_filter.mp hw).2; have hle7 := hle7_all A hA (le_refl _) w
    have hne7 : rdeg M A w ≠ 7 := fun h => hW_nx0 w (mem_filter.mp hw).1 (mem_singleton.mp (hS7_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
    omega
  have hR_bounds := u3_rgood_ge hL hM hc hA hmin hrx0 hu0 hYle5 hxT0 hw10T0 hw11T0 hA8 hA9 hWeq h89 h810 h811 h910 h911 h1011
  -- Helper to check IsForestOn E' XW when XW ⊆ W has no triangle and no C4 in E'
  have hforW_of : ∀ (M6 : S) (e_rem : S),
      let E' := E \ (e_rem ∪ M6)
      ∀ (XW : B), XW ⊆ W →
      (∀ w ∈ XW, 5 ≤ rdeg M A w) →
      (∀ u : V, (u = w10 ∨ u = w11) → w8 ∈ XW → w9 ∈ XW → u ∈ XW →
        ({w8, w9} : B) ∈ E' → ({w8, u} : B) ∈ E' → ({w9, u} : B) ∈ E' → False) →
      (w8 ∈ XW → w9 ∈ XW → w10 ∈ XW → w11 ∈ XW →
        ({w8, w10} : B) ∈ E' → ({w10, w9} : B) ∈ E' → ({w9, w11} : B) ∈ E' → ({w11, w8} : B) ∈ E' → False) →
      IsForestOn E' XW := by
    intro M6 e_rem E' XW hXWsub _ hnotri hnoc4
    refine forest_of_card_le_four_no_tri_no_c4 (fun e he => h2E e (mem_sdiff.mp he).1)
      ((card_le_card hXWsub).trans (by rw [hWeq', card_insert_of_notMem (by simp [h89, h810, h811]),
        card_insert_of_notMem (by simp [h910, h911]), card_pair h1011]))
      (fun a ha b hb d hd hab had hbd he1 he2 he3 => by
        have haW := hXWsub ha; have hbW := hXWsub hb; have hdW := hXWsub hd
        rw [hWeq'] at haW hbW hdW; simp only [mem_insert, mem_singleton] at haW hbW hdW
        have hno1011' : ({w10, w11} : B) ∉ E' := fun h => hno1011 (mem_sdiff.mp h).1
        have hsym : ∀ {x y : V}, ({x, y} : B) ∈ E' → ({y, x} : B) ∈ E' := fun {x y} h => Finset.pair_comm x y ▸ h
        rcases haW with ha' | ha' | ha' | ha' <;> rcases hbW with hb' | hb' | hb' | hb' <;> rcases hdW with hd' | hd' | hd' | hd' <;>
          (rw [ha'] at ha hab had he1 he2; rw [hb'] at hb hab hbd he1 he3; rw [hd'] at hd had hbd he2 he3)
        all_goals first
          | exact (hab rfl).elim | exact (had rfl).elim | exact (hbd rfl).elim
          | exact hno1011' he1 | exact hno1011' (hsym he1)
          | exact hno1011' he2 | exact hno1011' (hsym he2)
          | exact hno1011' he3 | exact hno1011' (hsym he3)
          | exact hnotri w10 (Or.inl rfl) ha hb hd he1 he2 he3
          | exact hnotri w10 (Or.inl rfl) ha hd hb he2 he1 (hsym he3)
          | exact hnotri w10 (Or.inl rfl) hb ha hd (hsym he1) he3 he2
          | exact hnotri w10 (Or.inl rfl) hd ha hb (hsym he2) (hsym he3) he1
          | exact hnotri w10 (Or.inl rfl) hb hd ha he3 (hsym he1) (hsym he2)
          | exact hnotri w10 (Or.inl rfl) hd hb ha (hsym he3) (hsym he2) (hsym he1)
          | exact hnotri w11 (Or.inr rfl) ha hb hd he1 he2 he3
          | exact hnotri w11 (Or.inr rfl) ha hd hb he2 he1 (hsym he3)
          | exact hnotri w11 (Or.inr rfl) hb ha hd (hsym he1) he3 he2
          | exact hnotri w11 (Or.inr rfl) hd ha hb (hsym he2) (hsym he3) he1
          | exact hnotri w11 (Or.inr rfl) hb hd ha he3 (hsym he1) (hsym he2)
          | exact hnotri w11 (Or.inr rfl) hd hb ha (hsym he3) (hsym he2) (hsym he1))
      (fun p hp q hq r hr s hs hpq hpr hps hqr hqs hrs he1 he2 he3 he4 _ _ => by
        have hc4 := c4_of_nonedge h89 h810 h811 h910 h911 h1011 (fun h => hno1011 (mem_sdiff.mp h).1)
          (hWeq' ▸ hXWsub hp) (hWeq' ▸ hXWsub hq) (hWeq' ▸ hXWsub hr) (hWeq' ▸ hXWsub hs)
          hpq hpr hps hqr hqs hrs he1 he2 he3 he4
        have hc_pqrs : ({p, q, r, s} : B).card = 4 := by
          rw [card_insert_of_notMem (by simp [hpq, hpr, hps]), card_insert_of_notMem (by simp [hqr, hqs]), card_pair hrs]
        have hc_W : W.card = 4 := by
          rw [hWeq', card_insert_of_notMem (by simp [h89, h810, h811]), card_insert_of_notMem (by simp [h910, h911]), card_pair h1011]
        have h4eq : ({p, q, r, s} : B) = W := eq_of_subset_of_card_le
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact hXWsub ‹_›)
          (by rw [hc_pqrs, hc_W])
        have hWsub : W ⊆ XW := by
          rw [← h4eq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        exact hnoc4 (hWsub hw8W) (hWsub hw9W) (hWsub hw10W) (hWsub hw11W) hc4.1 hc4.2.1 hc4.2.2.1 hc4.2.2.2)
  -- Helper: finish when we have T ∈ R_good (with ¬(w8 ∈ T.1 ∧ w9 ∈ T.1) if |Y5|=2), y_in, y_out, M0 covering {x0} ∪ S6W,
  -- and any triangle/C4 in XW = X5' ∩ W is dead!
  -- Case split: S6W.card = 3 vs S6W.card <= 2!
  by_cases hS63 : S6W.card = 3
  · have hY5le1 : Y5.card ≤ 1 := hS63_Y5le1 hS63
    obtain ⟨a, b, haS, hbS, hab, heab⟩ := hS63_edge hS63
    have hrem1 : (S6W \ {a, b}).card = 1 := by
      have hsub : ({a, b} : B) ⊆ S6W := fun z hz => by rcases (show z = a ∨ z = b by simpa using hz) with rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub, hS63, card_pair hab]
    obtain ⟨d, hd_eq⟩ := card_eq_one.mp hrem1
    have hd_m : d ∈ S6W \ {a, b} := hd_eq ▸ mem_singleton_self d
    have hdS := (mem_sdiff.mp hd_m).1
    have hda : d ≠ a := fun h => (mem_sdiff.mp hd_m).2 (by simp [h])
    have hdb : d ≠ b := fun h => (mem_sdiff.mp hd_m).2 (by simp [h])
    have hS6eq : S6W = {a, b, d} := (eq_of_subset_of_card_le
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [card_insert_of_notMem (by simp [hab, hda.symm]), card_pair hdb.symm, hS63])).symm
    have hRge3 : 3 ≤ R_good.card := hR_bounds.1 (by omega)
    obtain ⟨T, hTR, hT_bad⟩ := exists_good_T_avoid hL hM (R := R_good) (S_bad := {d})
      (fun w hw => hr_eq6 w (mem_singleton.mp hw ▸ hdS)) (by rw [card_singleton]; omega)
    have hTF : c T ∉ used c A x0 := (mem_sdiff.mp (mem_filter.mp hTR).2.1).2
    have hTYne : (T.1 ∩ Y).Nonempty := (mem_filter.mp hTR).2.2.1
    have hTdisj : Disjoint T.1 S6W := (mem_filter.mp hTR).2.2.2
    have hx0_nT : x0 ∉ T.1 := fun h => hTF (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
    have ha_nT : a ∉ T.1 := fun h => disjoint_left.mp hTdisj h haS
    have hb_nT : b ∉ T.1 := fun h => disjoint_left.mp hTdisj h hbS
    have hd_nT : d ∉ T.1 := fun h => disjoint_left.mp hTdisj h hdS
    have hd_nb_ab : (nb E d ∩ {a, b}).card ≤ 1 := by
      by_contra! hgt
      have hsub : ({a, b} : B) ⊆ nb E d ∩ {a, b} := (eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab]; omega)).symm.subset
      have hda_e : ({d, a} : B) ∈ E := mem_nb.mp (mem_inter.mp (hsub (by simp))).1
      have hdb_e : ({d, b} : B) ∈ E := mem_nb.mp (mem_inter.mp (hsub (by simp))).1
      -- {a, b, d} is a triangle in S6W ⊆ W! Must be {w8, w9, w10} or {w8, w9, w11}, killed by hno_tri_S6!
      have haW : a ∈ W := (mem_filter.mp haS).1; have hbW : b ∈ W := (mem_filter.mp hbS).1; have hdW : d ∈ W := (mem_filter.mp hdS).1
      have hra := (mem_filter.mp haS).2; have hrb := (mem_filter.mp hbS).2; have hrd := (mem_filter.mp hdS).2
      rw [hWeq'] at haW hbW hdW; simp only [mem_insert, mem_singleton] at haW hbW hdW
      have hsymE : ∀ {x y : V}, ({x, y} : B) ∈ E → ({y, x} : B) ∈ E := fun {x y} h => Finset.pair_comm x y ▸ h
      rcases haW with ha' | ha' | ha' | ha' <;> rcases hbW with hb' | hb' | hb' | hb' <;> rcases hdW with hd' | hd' | hd' | hd' <;>
        (rw [ha'] at hab hda heab hda_e hra; rw [hb'] at hab hdb heab hdb_e hrb; rw [hd'] at hda hdb hda_e hdb_e hrd)
      all_goals first
        | exact (hab rfl).elim | exact (hda rfl).elim | exact (hdb rfl).elim
        | exact hno1011 heab | exact hno1011 (Finset.pair_comm w11 w10 ▸ heab)
        | exact hno1011 hda_e | exact hno1011 (hsymE hda_e)
        | exact hno1011 hdb_e | exact hno1011 (hsymE hdb_e)
        | exact hno_tri_S6 w10 (Or.inl rfl) (Or.inl hra) (by omega) (by omega) (by omega) heab (hsymE hda_e) (hsymE hdb_e)
        | exact hno_tri_S6 w10 (Or.inl rfl) (Or.inl hra) (by omega) (by omega) (by omega) (hsymE hda_e) heab hdb_e
        | exact hno_tri_S6 w10 (Or.inl rfl) (Or.inl hrb) (by omega) (by omega) (by omega) (hsymE heab) (hsymE hdb_e) (hsymE hda_e)
        | exact hno_tri_S6 w10 (Or.inl rfl) (Or.inl hrb) (by omega) (by omega) (by omega) (hsymE hdb_e) (hsymE heab) hda_e
        | exact hno_tri_S6 w10 (Or.inl rfl) (Or.inl hrd) (by omega) (by omega) (by omega) hda_e hdb_e heab
        | exact hno_tri_S6 w10 (Or.inl rfl) (Or.inl hrd) (by omega) (by omega) (by omega) hdb_e hda_e (hsymE heab)
        | exact hno_tri_S6 w11 (Or.inr rfl) (Or.inl hra) (by omega) (by omega) (by omega) heab (hsymE hda_e) (hsymE hdb_e)
        | exact hno_tri_S6 w11 (Or.inr rfl) (Or.inl hra) (by omega) (by omega) (by omega) (hsymE hda_e) heab hdb_e
        | exact hno_tri_S6 w11 (Or.inr rfl) (Or.inl hrb) (by omega) (by omega) (by omega) (hsymE heab) (hsymE hdb_e) (hsymE hda_e)
        | exact hno_tri_S6 w11 (Or.inr rfl) (Or.inl hrb) (by omega) (by omega) (by omega) (hsymE hdb_e) (hsymE heab) hda_e
        | exact hno_tri_S6 w11 (Or.inr rfl) (Or.inl hrd) (by omega) (by omega) (by omega) hda_e hdb_e heab
        | exact hno_tri_S6 w11 (Or.inr rfl) (Or.inl hrd) (by omega) (by omega) (by omega) hdb_e hda_e (hsymE heab)
    have hnb_d_free : 2 ≤ (nb E d \ (T.1 ∪ {a, b})).card := by
      have hsub : nb E d ∩ (T.1 ∪ {a, b}) ⊆ (T.1 ∩ nb E d) ∪ (nb E d ∩ {a, b}) := fun z hz => by
        rcases mem_union.mp (mem_inter.mp hz).2 with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨h1, (mem_inter.mp hz).1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h2⟩)
      have h1 := card_sdiff_add_card_inter (nb E d) (T.1 ∪ {a, b})
      have h2 := card_le_card hsub
      have h3 := card_union_le (T.1 ∩ nb E d) (nb E d ∩ {a, b})
      have h4 : (T.1 ∩ nb E d).card ≤ 3 := hT_bad d (by simp)
      have h6 : (nb E d).card = 6 := by rw [nb_card h2E d]; exact hr_eq6 d hdS
      omega
    have hY_out : 3 ≤ (Y \ T.1).card := by
      have h1 := card_sdiff_add_card_inter Y T.1
      have h2 : (Y ∩ T.1).card ≤ T.1.card := card_le_card inter_subset_right
      have h3 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
      omega
    -- Pick y_in (preferring Y5 ∩ T.1) and (y_out, z) disjoint with y_out ∈ Y \ T.1, z ∈ nb d \ (T.1 ∪ {a, b}), covering Y5 \ T.1!
    have hpick_yin : ∃ y_in ∈ T.1 ∩ Y, ∀ y ∈ Y5, y ∈ T.1 → y = y_in := by
      by_cases hhit : (Y5 ∩ T.1).Nonempty
      · obtain ⟨y, hy⟩ := hhit
        exact ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).1⟩,
          fun y' hy' _ => card_le_one.mp hY5le1 y' hy' y (mem_inter.mp hy).1⟩
      · obtain ⟨y, hy⟩ := hTYne
        exact ⟨y, hy, fun y' hy' hy'T => (hhit ⟨y', mem_inter.mpr ⟨hy', hy'T⟩⟩).elim⟩
    obtain ⟨y_in, hy_inm, hy_in_Y5⟩ := hpick_yin
    have hy_inT := (mem_inter.mp hy_inm).1; have hy_inY := (mem_inter.mp hy_inm).2
    have hpick_yz : ∃ y_out ∈ Y \ T.1, ∃ z ∈ nb E d \ (T.1 ∪ {a, b}), y_out ≠ z ∧
        (∀ y ∈ Y5, y ∉ T.1 → y = y_out ∨ y = z) := by
      by_cases hhit : (Y5 \ T.1).Nonempty
      · obtain ⟨y1, hy1⟩ := hhit
        have hy1Y5 := (mem_sdiff.mp hy1).1; have hy1nT := (mem_sdiff.mp hy1).2
        have hy1_Yout : y1 ∈ Y \ T.1 := mem_sdiff.mpr ⟨(mem_filter.mp hy1Y5).1, hy1nT⟩
        have hcov : ∀ y ∈ Y5, y ∉ T.1 → y = y1 := fun y hy _ => card_le_one.mp hY5le1 y hy y1 hy1Y5
        have hrem : 1 ≤ ((nb E d \ (T.1 ∪ {a, b})).erase y1).card := by
          by_cases hm : y1 ∈ nb E d \ (T.1 ∪ {a, b}); · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨z, hz⟩ := card_pos.mp hrem
        exact ⟨y1, hy1_Yout, z, mem_of_mem_erase hz, (ne_of_mem_erase hz).symm, fun y hy hynT => Or.inl (hcov y hy hynT)⟩
      · obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (nb E d \ (T.1 ∪ {a, b})).card)
        have hrem : 1 ≤ ((Y \ T.1).erase z).card := by
          by_cases hm : z ∈ Y \ T.1; · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        obtain ⟨y_out, hyo⟩ := card_pos.mp hrem
        exact ⟨y_out, mem_of_mem_erase hyo, z, hz, ne_of_mem_erase hyo,
          fun y hy hynT => (hhit ⟨y, mem_sdiff.mpr ⟨hy, hynT⟩⟩).elim⟩
    obtain ⟨y_out, hyo, z, hz, hyoz, hY5cov⟩ := hpick_yz
    have hyoY := (mem_sdiff.mp hyo).1; have hyo_nT := (mem_sdiff.mp hyo).2
    have hzd := (mem_sdiff.mp hz).1; have hz_n := (mem_sdiff.mp hz).2
    have hz_nT : z ∉ T.1 := fun h => hz_n (mem_union_left _ h)
    have hza : z ≠ a := fun h => hz_n (mem_union_right _ (by simp [h]))
    have hzb : z ≠ b := fun h => hz_n (mem_union_right _ (by simp [h]))
    have hzd_ne : z ≠ d := fun h => not_self_nb h2E d (h ▸ hzd)
    have hzx0 : z ≠ x0 := fun h => hW_nY d (mem_filter.mp hdS).1 (mem_nb.mpr (Finset.pair_comm d x0 ▸ h ▸ mem_nb.mp hzd))
    have hyo_nx0 : y_out ≠ x0 := fun h => by have h' := hyoY; rw [h] at h'; exact not_self_nb h2E x0 h'
    have hyo_na : y_out ≠ a := fun h => hW_nY a (mem_filter.mp haS).1 (h ▸ hyoY)
    have hyo_nb : y_out ≠ b := fun h => hW_nY b (mem_filter.mp hbS).1 (h ▸ hyoY)
    have hyo_nd : y_out ≠ d := fun h => hW_nY d (mem_filter.mp hdS).1 (h ▸ hyoY)
    let edges : List (V × V) := [(x0, y_out), (a, b), (d, z)]
    let M0 : S := (edges.map (fun p => ({p.1, p.2} : B))).toFinset
    have hM0 : IsMatchIn E (univ \ T.1) M0 := build_M0_pairs
      (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl; exact mem_nb.mp hyoY; exact heab; exact mem_nb.mp hzd)
      (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hx0_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hyo_nT⟩⟩
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, ha_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hb_nT⟩⟩
          · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hd_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hz_nT⟩⟩)
      (by simp only [edges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
          refine ⟨fun q hq => ?_, fun q hq => ?_, fun _ h => False.elim h⟩
          · rcases hq with rfl | rfl
            · exact ⟨(hW_nx0 a (mem_filter.mp haS).1).symm, (hW_nx0 b (mem_filter.mp hbS).1).symm, hyo_na, hyo_nb⟩
            · exact ⟨(hW_nx0 d (mem_filter.mp hdS).1).symm, hzx0.symm, hyo_nd, hyoz⟩
          · rcases hq with rfl
            exact ⟨hda.symm, hza.symm, hdb.symm, hzb.symm⟩)
    have hmemM0 : ∀ p ∈ edges, p.1 ∈ M0.biUnion id ∧ p.2 ∈ M0.biUnion id := fun p hp =>
      ⟨mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_self _ _⟩,
       mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩⟩
    have hab_M0 : ({a, b} : B) ∈ M0 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), by simp [edges], rfl⟩)
    -- Also note at least one of w8, w9 is in S6W (since |S6W| = 3 and |W| = 4)!
    have h89_S6 : 6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9 := by
      by_contra! h
      have hsub : S6W ⊆ {w10, w11} := fun z hz => by
        have hzW : z ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) := (mem_filter.mp hz).1; rw [hWeq] at hzW; simp only [mem_insert, mem_singleton] at hzW
        rcases hzW with rfl | rfl | rfl | rfl
        · have := (mem_filter.mp hz).2; omega
        · have := (mem_filter.mp hz).2; omega
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      have := card_le_card hsub; rw [card_pair h1011] at this; omega
    refine finish_absorb_u3 hL hM hc hA (hle7_all A hA (le_refl _)) hS7eq1 hrx0 hYle5 hTF hy_inT hy_inY hM0
      (hmemM0 (x0, y_out) (by simp [edges])).1
      (fun v hv6 hvnx => by
        have hvS : v ∈ S6W := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => by
          rcases mem_insert.mp h with rfl | hvY; exact hvnx rfl; have := hYle5 v hvY; omega⟩, hv6⟩
        rw [hS6eq] at hvS; simp only [mem_insert, mem_singleton] at hvS
        rcases hvS with hv' | hv' | hv' <;> rw [hv']
        · exact (hmemM0 (a, b) (by simp [edges])).1
        · exact (hmemM0 (a, b) (by simp [edges])).2
        · exact (hmemM0 (d, z) (by simp [edges])).1)
      (fun M6 hM6 hM0sub _ => by
        intro E'
        let X5' := univ.filter fun v => PairDegree E' v = 5
        have hX5_sub : X5' ⊆ insert x0 (X5' ∩ W) := fun v hv => by
          by_cases hvx : v = x0; · exact mem_insert.mpr (Or.inl hvx)
          by_cases hvY : v ∈ Y
          · exfalso
            have hv5 : rdeg M A v = 5 := by
              have hle : PairDegree E' v ≤ rdeg M A v := card_le_card (filter_subset_filter _ sdiff_subset)
              have h5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
              have hle5 := hYle5 v hvY; omega
            have hvY5 : v ∈ Y5 := mem_filter.mpr ⟨hvY, hv5⟩
            by_cases hvT : v ∈ T.1
            · have heq := hy_in_Y5 v hvY5 hvT
              have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := {x0, y_in})
                (mem_nb.mp hy_inY) (mem_union_left _ (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton.mpr heq))
              have h5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
              change PairDegree E' v + 1 ≤ rdeg M A v at hle; omega
            · have hvM0 : v ∈ M0.biUnion id := by
                rcases hY5cov v hvY5 hvT with hv' | hv' <;> rw [hv']
                · exact (hmemM0 (x0, y_out) (by simp [edges])).2
                · exact (hmemM0 (d, z) (by simp [edges])).2
              obtain ⟨e6, he6M, hve6⟩ := mem_biUnion_id.mp ((fun h => let ⟨e, he, hv⟩ := mem_biUnion_id.mp h; mem_biUnion_id.mpr ⟨e, hM0sub he, hv⟩) hvM0)
              have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := e6)
                (hM6.1 he6M) (mem_union_right _ he6M) hve6
              have h5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
              change PairDegree E' v + 1 ≤ rdeg M A v at hle; omega
          · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_insert.mp h with rfl | hY; exact hvx rfl; exact hvY hY⟩⟩))
        have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
          have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
          have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
        have hforW : IsForestOn E' (X5' ∩ W) := hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5
          (fun u hu h8m h9m hum h1 h2 h3 => hno_tri_S6 u hu h89_S6 (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 u hum)
            (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 (mem_sdiff.mp h3).1)
          (fun h8m h9m h10m h11m h1 h2 h3 h4 => by
            -- {a, b} ∈ M0 ⊆ M6 so {a, b} ∉ E', meaning {a, b} cannot be any of the 4 C4 edges!
            -- So {a, b} must be {w8, w9} (since {w10, w11} ∉ E), which means {w8, w9} ∈ E, giving triangle {w8, w9, w10}!
            have hsymE' : ∀ {x y : V}, ({x, y} : B) ∈ E' → ({y, x} : B) ∈ E' := fun {x y} h => Finset.pair_comm x y ▸ h
            have hab_nE' : ({a, b} : B) ∉ E' := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (hM0sub hab_M0))
            have haW : a ∈ W := (mem_filter.mp haS).1; have hbW : b ∈ W := (mem_filter.mp hbS).1
            rw [hWeq'] at haW hbW; simp only [mem_insert, mem_singleton] at haW hbW
            rcases haW with ha' | ha' | ha' | ha' <;> rcases hbW with hb' | hb' | hb' | hb' <;>
              (rw [ha', hb'] at hab hab_nE' heab)
            all_goals first
              | exact (hab rfl).elim
              | exact hab_nE' h1 | exact hab_nE' (hsymE' h1)
              | exact hab_nE' h2 | exact hab_nE' (hsymE' h2)
              | exact hab_nE' h3 | exact hab_nE' (hsymE' h3)
              | exact hab_nE' h4 | exact hab_nE' (hsymE' h4)
              | exact hno1011 heab | exact hno1011 (Finset.pair_comm w11 w10 ▸ heab)
              | exact hno_tri_S6 w10 (Or.inl rfl) h89_S6 (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 w10 h10m)
                  heab (mem_sdiff.mp h1).1 (Finset.pair_comm w10 w9 ▸ (mem_sdiff.mp h2).1)
              | exact hno_tri_S6 w10 (Or.inl rfl) h89_S6 (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 w10 h10m)
                  (Finset.pair_comm w9 w8 ▸ heab) (mem_sdiff.mp h1).1 (Finset.pair_comm w10 w9 ▸ (mem_sdiff.mp h2).1))
        have hfor_ins : IsForestOn E' (insert x0 (X5' ∩ W)) := forest_insert_deg_le1 (fun e he => h2E e (mem_sdiff.mp he).1) hforW (by
          have hsub : nb E' x0 ∩ (X5' ∩ W) ⊆ ∅ := fun v hv => by
            have hvY : v ∈ Y := mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1
            exact False.elim (hW_nY v (mem_inter.mp (mem_inter.mp hv).2).2 hvY)
          have h0 := card_le_card hsub; rw [card_empty] at h0; exact le_trans h0 (by decide))
        exact forest_of_subset hX5_sub hfor_ins)
  · -- S6W.card <= 2 => R_good.card >= 4!
    have hS6le2 : S6W.card ≤ 2 := by have : S6W.card ≤ 3 := hS6le3; omega
    have hRge4 : 4 ≤ R_good.card := hR_bounds.2 hS6le2
    obtain ⟨T, hTR, hT_n89, hT_bad⟩ := exists_good_T_avoid_pair hL hM (R := R_good) (S_bad := S6W) h89
      (fun w hw => hr_eq6 w hw) (by omega)
    have hTF : c T ∉ used c A x0 := (mem_sdiff.mp (mem_filter.mp hTR).2.1).2
    have hTYne : (T.1 ∩ Y).Nonempty := (mem_filter.mp hTR).2.2.1
    have hTdisj : Disjoint T.1 S6W := (mem_filter.mp hTR).2.2.2
    have hx0_nT : x0 ∉ T.1 := fun h => hTF (mem_union_left _ (mem_tc.mpr ⟨T, h, rfl⟩))
    have hT_n1011 : ¬ (w10 ∈ T.1 ∧ w11 ∈ T.1) := fun ⟨h10, h11⟩ => by
      have hneT : T.1 ≠ T0.1 := fun h => hx0_nT (h ▸ hxT0)
      have hle1 := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) hneT
      have hsub : ({w10, w11} : B) ⊆ T.1 ∩ T0.1 := fun z hz => by rcases (show z = w10 ∨ z = w11 by simpa using hz) with rfl | rfl; exact mem_inter.mpr ⟨h10, hw10T0⟩; exact mem_inter.mpr ⟨h11, hw11T0⟩
      have := card_le_card hsub; rw [card_pair h1011] at this; omega
    have hY_out : 3 ≤ (Y \ T.1).card := by
      have h1 := card_sdiff_add_card_inter Y T.1
      have h2 : (Y ∩ T.1).card ≤ T.1.card := card_le_card inter_subset_right
      have h3 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
      omega
    -- Pick y_in ∈ T.1 ∩ Y (preferring Y5 ∩ T.1) and y_out ∈ Y \ T.1 (preferring Y5 \ T.1)!
    have hpick_yin : ∃ y_in ∈ T.1 ∩ Y, (Y5 ∩ T.1).Nonempty → y_in ∈ Y5 := by
      by_cases hhit : (Y5 ∩ T.1).Nonempty
      · obtain ⟨y, hy⟩ := hhit
        exact ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).1⟩, fun _ => (mem_inter.mp hy).1⟩
      · obtain ⟨y, hy⟩ := hTYne; exact ⟨y, hy, fun h => (hhit h).elim⟩
    obtain ⟨y_in, hy_inm, hy_in_pref⟩ := hpick_yin
    have hy_inT := (mem_inter.mp hy_inm).1; have hy_inY := (mem_inter.mp hy_inm).2
    have hpick_yout : ∃ y_out ∈ Y \ T.1, (Y5 \ T.1).Nonempty → y_out ∈ Y5 := by
      by_cases hhit : (Y5 \ T.1).Nonempty
      · obtain ⟨y, hy⟩ := hhit
        exact ⟨y, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩, fun _ => (mem_sdiff.mp hy).1⟩
      · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (Y \ T.1).card)
        exact ⟨y, hy, fun h => (hhit h).elim⟩
    obtain ⟨y_out, hyo, hyo_pref⟩ := hpick_yout
    have hyoY := (mem_sdiff.mp hyo).1; have hyo_nT := (mem_sdiff.mp hyo).2
    have hyo_nx0 : y_out ≠ x0 := fun h => by have h' := hyoY; rw [h] at h'; exact not_self_nb h2E x0 h'
    -- Helper: after choosing M0_W (a matching in E on univ \ (T.1 ∪ {x0, y_out}) covering S6W and destroying any tri/C4 in X5' ∩ W),
    -- finish_absorb_u3 closes ALL cases (|Y5| <= 1, |Y5 ∩ T.1| = 1, {y1,y2} ⊆ T.1, and T.1 ∩ {y1,y2} = ∅)!
    have hfinish_with_M0W : ∀ (M0W : S),
        IsMatchIn E (univ \ T.1) M0W →
        x0 ∉ M0W.biUnion id → y_out ∉ M0W.biUnion id →
        (∀ w ∈ S6W, w ∈ M0W.biUnion id) →
        (∀ M6 : S, IsMatchIn E (univ \ T.1) M6 → insert ({x0, y_out} : B) M0W ⊆ M6 →
          (∀ e ∈ E, e ⊆ univ \ T.1 → Disjoint e (M6.biUnion id) → False) →
          let E' := E \ (({({x0, y_in} : B)} : S) ∪ M6)
          let X5' := univ.filter fun v => PairDegree E' v = 5
          IsForestOn E' (X5' ∩ W)) → False := by
      intro M0W hM0W hx0_nM hyo_nM hS6cov hforXW
      let M0 := insert ({x0, y_out} : B) M0W
      have hM0 : IsMatchIn E (univ \ T.1) M0 := isMatchIn_insert_edge hM0W (mem_nb.mp hyoY)
        (mem_sdiff.mpr ⟨mem_univ _, hx0_nT⟩) (mem_sdiff.mpr ⟨mem_univ _, hyo_nT⟩)
        (fun f hf => ⟨fun hx => hx0_nM (mem_biUnion_id.mpr ⟨f, hf, hx⟩), fun hy => hyo_nM (mem_biUnion_id.mpr ⟨f, hf, hy⟩)⟩)
      have hx0_M0 : x0 ∈ M0.biUnion id := mem_biUnion_id.mpr ⟨{x0, y_out}, mem_insert_self _ _, mem_insert_self _ _⟩
      have hyo_M0 : y_out ∈ M0.biUnion id := mem_biUnion_id.mpr ⟨{x0, y_out}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
      refine finish_absorb_u3 hL hM hc hA (hle7_all A hA (le_refl _)) hS7eq1 hrx0 hYle5 hTF hy_inT hy_inY hM0 hx0_M0
        (fun v hv6 hvnx => by
          have hvS : v ∈ S6W := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => by
            rcases mem_insert.mp h with rfl | hvY; exact hvnx rfl; have := hYle5 v hvY; omega⟩, hv6⟩
          exact (fun h => let ⟨e, he, hv⟩ := mem_biUnion_id.mp h; mem_biUnion_id.mpr ⟨e, mem_insert_of_mem he, hv⟩) (hS6cov v hvS))
        (fun M6 hM6 hM0sub hM6max => by
          intro E'
          let X5' := univ.filter fun v => PairDegree E' v = 5
          have hforW : IsForestOn E' (X5' ∩ W) := hforXW M6 hM6 hM0sub hM6max
          have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
          have hX5_Y_sub : X5' ∩ Y ⊆ (Y5.erase y_in).erase y_out := fun y hy => by
            have hy5' : PairDegree E' y = 5 := (mem_filter.mp (mem_inter.mp hy).1).2
            have hyY := (mem_inter.mp hy).2
            have hy5 : rdeg M A y = 5 := by
              have hle : PairDegree E' y ≤ rdeg M A y := card_le_card (filter_subset_filter _ sdiff_subset)
              have hle5 := hYle5 y hyY; omega
            have hne_in : y ≠ y_in := fun h => by
              have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := {x0, y_in})
                (mem_nb.mp hy_inY) (mem_union_left _ (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton.mpr h))
              change PairDegree E' y + 1 ≤ rdeg M A y at hle; omega
            have hne_out : y ≠ y_out := fun h => by
              have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := {x0, y_out})
                (mem_nb.mp hyoY) (mem_union_right _ (hM0sub (mem_insert_self _ _))) (mem_insert_of_mem (mem_singleton.mpr h))
              change PairDegree E' y + 1 ≤ rdeg M A y at hle; omega
            exact mem_erase.mpr ⟨hne_out, mem_erase.mpr ⟨hne_in, mem_filter.mpr ⟨hyY, hy5⟩⟩⟩
          have hX5Y_le1 : (X5' ∩ Y).card ≤ 1 := by
            by_cases hY5_0 : Y5.card = 0
            · have := card_le_card hX5_Y_sub
              have : ((Y5.erase y_in).erase y_out).card ≤ Y5.card := (card_erase_le).trans card_erase_le
              omega
            · have hY5_ne : Y5.Nonempty := card_pos.mp (by omega)
              by_cases hhit : (Y5 ∩ T.1).Nonempty
              · have hyin_Y5 : y_in ∈ Y5 := hy_in_pref hhit
                have h1 := card_le_card hX5_Y_sub
                have h2 : ((Y5.erase y_in).erase y_out).card ≤ (Y5.erase y_in).card := card_erase_le
                rw [card_erase_of_mem hyin_Y5] at h2; have : Y5.card ≤ 2 := hY5le2; omega
              · have hhit_out : (Y5 \ T.1).Nonempty := by
                  obtain ⟨y, hy⟩ := hY5_ne
                  exact ⟨y, mem_sdiff.mpr ⟨hy, fun hT => hhit ⟨y, mem_inter.mpr ⟨hy, hT⟩⟩⟩⟩
                have hyo_Y5 : y_out ∈ Y5 := hyo_pref hhit_out
                have h1 := card_le_card hX5_Y_sub
                have hsub : (Y5.erase y_in).erase y_out ⊆ Y5.erase y_out := fun z hz =>
                  mem_erase.mpr ⟨ne_of_mem_erase hz, mem_of_mem_erase (mem_of_mem_erase hz)⟩
                have h2 := card_le_card hsub; rw [card_erase_of_mem hyo_Y5] at h2; have : Y5.card ≤ 2 := hY5le2; omega
          -- Peel x0 first! nb E' x0 ∩ (X5' \ {x0}) ⊆ X5' ∩ Y (size <= 1)!
          have hpeel_x0 : IsForestOn E' (X5'.erase x0) → IsForestOn E' X5' := fun hfor_ex => by
            have hdeg_x0 : (nb E' x0 ∩ X5'.erase x0).card ≤ 1 := by
              have hsub : nb E' x0 ∩ X5'.erase x0 ⊆ X5' ∩ Y := fun v hv =>
                mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hv).2,
                  mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1⟩
              exact (card_le_card hsub).trans hX5Y_le1
            exact forest_of_subset (fun v hv => by by_cases h : v = x0; exact mem_insert.mpr (Or.inl h); exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h, hv⟩))) (forest_insert_deg_le1 h2E' hfor_ex hdeg_x0)
          refine hpeel_x0 ?_
          by_cases hX5Y_0 : (X5' ∩ Y).card = 0
          · refine forest_of_subset (fun v hv => ?_) hforW
            have hvX5 := mem_of_mem_erase hv; have hvnx := ne_of_mem_erase hv
            have hvnY : v ∉ Y := fun hvY => by
              have : 0 < (X5' ∩ Y).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvX5, hvY⟩⟩; omega
            exact mem_inter.mpr ⟨hvX5, mem_sdiff.mpr ⟨mem_univ _, fun h => by rcases mem_insert.mp h with rfl | hY; exact hvnx rfl; exact hvnY hY⟩⟩
          · have hX5Y_1 : (X5' ∩ Y).card = 1 := by omega
            obtain ⟨y2, hy2_eq⟩ := card_eq_one.mp hX5Y_1
            have hy2m : y2 ∈ X5' ∩ Y := hy2_eq ▸ mem_singleton_self y2
            have hy2X5 := (mem_inter.mp hy2m).1; have hy2Y := (mem_inter.mp hy2m).2
            have hy2_sub : y2 ∈ (Y5.erase y_in).erase y_out := hX5_Y_sub hy2m
            have hy2_ne_out : y2 ≠ y_out := ne_of_mem_erase hy2_sub
            have hy2_ne_in : y2 ≠ y_in := ne_of_mem_erase (mem_of_mem_erase hy2_sub)
            have hy2Y5 : y2 ∈ Y5 := mem_of_mem_erase (mem_of_mem_erase hy2_sub)
            have hX5ex_sub : X5'.erase x0 ⊆ insert y2 (X5' ∩ W) := fun v hv => by
              have hvX5 := mem_of_mem_erase hv; have hvnx := ne_of_mem_erase hv
              by_cases hvY : v ∈ Y
              · have : v ∈ ({y2} : B) := hy2_eq ▸ mem_inter.mpr ⟨hvX5, hvY⟩
                exact mem_insert.mpr (Or.inl (mem_singleton.mp this))
              · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hvX5, mem_sdiff.mpr ⟨mem_univ _, fun h => by
                  rcases mem_insert.mp h with rfl | hY; exact hvnx rfl; exact hvY hY⟩⟩))
            refine forest_of_subset hX5ex_sub ?_
            by_cases hy2T : y2 ∈ T.1
            · -- Since y2 ∈ Y5 ∩ T.1, y_in ∈ Y5 ∩ T.1 too and y_in ≠ y2! So {y_in, y2} ⊆ T.1!
              have hyin_Y5 : y_in ∈ Y5 := hy_in_pref ⟨y2, mem_inter.mpr ⟨hy2Y5, hy2T⟩⟩
              have hdeg1 := hT12_deg1 T y_in y2 hTF hyin_Y5 hy2Y5 hy2_ne_in.symm hy_inT hy2T
              refine forest_insert_deg_le1 (fun e he => h2E e (mem_sdiff.mp he).1) hforW ?_
              have hsub : nb E' y2 ∩ (X5' ∩ W) ⊆ nb E y2 ∩ (W.filter fun w => 5 ≤ rdeg M A w) := fun w hw => by
                have hw5' : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp (mem_inter.mp hw).2).1).2
                have hw5 : 5 ≤ rdeg M A w := by
                  have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset); omega
                exact mem_inter.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1,
                  mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hw).2).2, hw5⟩⟩
              exact (card_le_card hsub).trans hdeg1
            · -- y2 ∉ T.1! So y_out ∈ Y5 \ T.1 too, and y_out ≠ y2, so Y5 = {y_out, y2}, AND T.1 ∩ {y_out, y2} = ∅!
              have hyo_Y5 : y_out ∈ Y5 := hyo_pref ⟨y2, mem_sdiff.mpr ⟨hy2Y5, hy2T⟩⟩
              have hY5eq : Y5 = {y_out, y2} := (eq_of_subset_of_card_le
                (fun z hz => by rcases (show z = y_out ∨ z = y2 by simpa using hz) with rfl | rfl <;> assumption)
                (by rw [card_pair hy2_ne_out.symm]; exact hY5le2)).symm
              have hyin_nY5 : y_in ∉ ({y_out, y2} : B) := by
                simp only [mem_insert, mem_singleton]; push_neg
                exact ⟨fun h => hyo_nT (h ▸ hy_inT), hy2_ne_in.symm⟩
              have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
                have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
                have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
              -- Also y2 ∉ M6.biUnion id (otherwise deg'(y2) <= 4)!
              have hy2_nM6 : y2 ∉ M6.biUnion id := fun hm => by
                obtain ⟨e6, he6M, hy2e6⟩ := mem_biUnion_id.mp hm
                have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := e6)
                  (hM6.1 he6M) (mem_union_right _ he6M) hy2e6
                have h5 : PairDegree E' y2 = 5 := (mem_filter.mp hy2X5).2
                have h5r : rdeg M A y2 = 5 := (mem_filter.mp hy2Y5).2
                change PairDegree E' y2 + 1 ≤ rdeg M A y2 at hle; omega
              -- So every neighbor p ∈ X5' ∩ W of y2 in E' has 6 ≤ rdeg p ∨ p ∈ T.1!
              have hnbr_ST : ∀ p ∈ X5' ∩ W, ({y2, p} : B) ∈ E' → 6 ≤ rdeg M A p ∨ p ∈ T.1 := fun p hp hep => by
                by_cases hpT : p ∈ T.1; · exact Or.inr hpT
                left
                have hpM6 : p ∈ M6.biUnion id := by
                  by_contra hpnM6
                  have hsub_e : ({y2, p} : B) ⊆ univ \ T.1 := fun z hz => by
                    rcases (show z = y2 ∨ z = p by simpa using hz) with rfl | rfl
                    · exact mem_sdiff.mpr ⟨mem_univ _, hy2T⟩
                    · exact mem_sdiff.mpr ⟨mem_univ _, hpT⟩
                  have hdisj_e : Disjoint ({y2, p} : B) (M6.biUnion id) := disjoint_left.mpr fun z hz1 hz2 => by
                    rcases (show z = y2 ∨ z = p by simpa using hz1) with rfl | rfl
                    · exact hy2_nM6 hz2
                    · exact hpnM6 hz2
                  exact hM6max {y2, p} (mem_sdiff.mp hep).1 hsub_e hdisj_e
                obtain ⟨e6, he6M, hpe6⟩ := mem_biUnion_id.mp hpM6
                have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := e6)
                  (hM6.1 he6M) (mem_union_right _ he6M) hpe6
                have h5 : PairDegree E' p = 5 := (mem_filter.mp (mem_inter.mp hp).1).2
                change PairDegree E' p + 1 ≤ rdeg M A p at hle; omega
              refine forest_insert_y2_W h2E'
                ((card_le_card inter_subset_right).trans (by rw [hWeq', card_insert_of_notMem (by simp [h89, h810, h811]),
                  card_insert_of_notMem (by simp [h910, h911]), card_pair h1011]))
                (fun h => hW_nY y2 (mem_inter.mp h).2 hy2Y) hforW ?_
              intro p hp q hq hpq hep heq
              have hnp := hY52_nopath T y_out y2 hTF
                ⟨y_in, mem_inter.mpr ⟨hy_inT, mem_sdiff.mpr ⟨hy_inY, hyin_nY5⟩⟩⟩
                hTdisj hT_n89 hyo_Y5 hy2Y5 hy2_ne_out.symm
                (X5' ∩ W) inter_subset_right hXW_ge5 p hp q hq hpq
                (hnbr_ST p hp hep) (hnbr_ST q hq heq)
                (mem_sdiff.mp hep).1 (mem_sdiff.mp heq).1
              exact ⟨fun h => hnp.1 (mem_sdiff.mp h).1,
                fun r hr h1 h2 => hnp.2.1 r hr (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1,
                fun r1 hr1 r2 hr2 h1 h2 h3 => hnp.2.2 r1 hr1 r2 hr2 (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 (mem_sdiff.mp h3).1⟩)
    -- Now construct M0W covering S6W (size 0, 1, or 2) AND killing any triangle/C4 in X5' ∩ W!
    -- Notice: for EVERY w ∈ S6W, |nb E w \ (T.1 ∪ {x0, y_out})| >= 6 - 3 - 1 = 2 (since x0 ∉ nb E w)!
    -- Wait: x0 ∉ nb E w is AUTOMATIC since w ∈ W!
    -- So |nb E w \ (T.1 ∪ {y_out})| >= 6 - 3 - 1 = 2!
    have hnb_w_free : ∀ w ∈ S6W, 2 ≤ (nb E w \ insert y_out T.1).card := fun w hw => by
      have hsub : nb E w ∩ insert y_out T.1 ⊆ insert y_out (T.1 ∩ nb E w) := fun z hz => by
        rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hzT
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hzT, (mem_inter.mp hz).1⟩)
      have h1 := card_sdiff_add_card_inter (nb E w) (insert y_out T.1)
      have h2 := card_le_card hsub
      have h3 := card_insert_le y_out (T.1 ∩ nb E w)
      have h4 : (T.1 ∩ nb E w).card ≤ 3 := hT_bad w hw
      have h6 : (nb E w).card = 6 := by rw [nb_card h2E w]; exact hr_eq6 w hw
      omega
    -- Check if there is an edge inside W \ T.1 that kills triangles/C4!
    -- Specifically:
    -- Case A: S6W = {s1, s2} (card = 2).
    --   - If {s1, s2} ∈ E: M0W = {{s1, s2}}!
    --   - If {s1, s2} ∉ E:
    --       Since {w8, w9} not both in T.1 and {w10, w11} not both in T.1,
    --       there is u ∈ (W \ S6W) \ T.1!
    --       If {s1, u} ∈ E (always true if W has a C4 or triangle touching s1/s2!):
    --         M0W = {{s1, u}, {s2, z2}} where z2 ∈ nb E s2 \ (T.1 ∪ {y_out, u}) (card >= 2 - 1 = 1, since s1 ∉ nb s2)!
    --       Otherwise if {s2, u} ∈ E: swap s1, s2!
    --       Otherwise u is isolated from S6W in W (so NO C4 in W, and no triangle with s1 or s2!):
    --         just pick z1 ∈ nb s1 \ (T.1 ∪ {y_out}) (>= 2), z2 ∈ nb s2 \ (T.1 ∪ {y_out, z1}) (>= 1), M0W = {{s1, z1}, {s2, z2}}!
    --         (Wait: could W still have a triangle {w8, w9, w10} when S6W = {w10, w11}? Then u ∈ {w8, w9} \ T.1 IS adjacent to w10 = s1, handled above!)
    -- Case B: S6W = {s1} (card = 1).
    --   - If ∃ u ∈ (W \ {s1}) \ T.1 with {s1, u} ∈ E:
    --       Wait: if u ∈ {w8, w9} (when s1 ∈ {w10, w11}) or u ∈ {w10, w11} (when s1 ∈ {w8, w9}):
    --       put M0W = {{s1, u}}! That covers s1 AND drops u out of X5' (killing C4 and, if u ∈ {w8, w9}, killing ALL triangles in W)!
    --       Wait: what if s1 ∈ {w8, w9}? Then hno_tri_S6 ALREADY kills ALL triangles in W! And u ∈ {w10, w11} \ T.1 drops u out of X5', killing C4!
    --   - If NO such u ∈ (W \ {s1}) \ T.1 has {s1, u} ∈ E:
    --       then NO C4 in W (since C4 would give s1 a neighbor in (W \ {s1}) \ T.1!) AND no triangle with w8, w9 if s1 ∈ {w10, w11} (since u ∈ {w8, w9} \ T.1 would be adjacent to s1)!
    --       Wait: what if s1 = w11 and {w8, w9, w10} is a triangle, while w11 misses {w8, w9} \ T.1?
    --       Then put M0W = {{w11, z1}, {u, w10}}? Better: if {w8, w9, w10} is a triangle and w8, w9 ∉ S6W,
    --       then at most one of {w8, w9, w10} is in T.1 (block_no_pair_edge), so SOME edge e_tri of {w8, w9, w10} is disjoint from T.1,
    --       and by M6 maximality, AT LEAST ONE endpoint of e_tri is covered by M6 (dropping it out of X5' since w8, w9, w10 ∉ S6W -> wait: w10 could be s1, handled above; if w10 ∉ S6W, then NONE of {w8, w9, w10} is in S6W, so M6 maximality AUTOMATICALLY drops one endpoint of e_tri out of X5'!!)!
    -- Case C: S6W = ∅ (card = 0).
    --   - Set M0W = ∅!
    --   - WAIT A SECOND! CHECK M6 MAXIMALITY WHEN S6W = ∅!!
    --     If X5' ∩ W has a triangle {w8, w9, u}: none of {w8, w9, u} is in S6W, so NONE of them can be covered by M6 (else deg' <= 4)!
    --     By block_no_pair_edge, at most 1 of {w8, w9, u} is in T.1, so at least 2 of {w8, w9, u} are in univ \ T.1 and connected by an edge of E!
    --     Contradicts M6 maximality!!
    --     If X5' ∩ W has a C4 (w8-w10-w9-w11-w8): none of {w8, w9, w10, w11} is in S6W, so NONE is covered by M6!
    --     Since ¬(w8 ∈ T.1 ∧ w9 ∈ T.1) AND ¬(w10 ∈ T.1 ∧ w11 ∈ T.1), there exist u ∈ {w8, w9} \ T.1 AND v ∈ {w10, w11} \ T.1!
    --     And {u, v} ∈ E, {u, v} ⊆ univ \ T.1, disjoint from M6! Contradicts M6 maximality!!
    --
    -- WHOA!! STOP AND CHECK THAT!!
    -- Even for Case B (|S6W| = 1) and Case A (|S6W| = 2):
    -- Whenever a vertex v ∈ W \ S6W is in X5', v CANNOT be covered by M6 (else PairDegree E' v <= 5 - 1 = 4)!
    -- So M6 maximality AUTOMATICALLY forbids ANY edge in E between two vertices of (X5' ∩ W) \ (S6W ∪ T.1)!
    have hM6_no_edge_out : ∀ (M6 : S), IsMatchIn E (univ \ T.1) M6 →
        (∀ e ∈ E, e ⊆ univ \ T.1 → Disjoint e (M6.biUnion id) → False) →
        let E' := E \ (({({x0, y_in} : B)} : S) ∪ M6)
        let X5' := univ.filter fun v => PairDegree E' v = 5
        ∀ u v : V, u ∈ X5' ∩ W → v ∈ X5' ∩ W → u ∉ S6W → v ∉ S6W → u ∉ T.1 → v ∉ T.1 → ({u, v} : B) ∉ E := by
      intro M6 hM6 hM6max E' X5' u v hu hv huS hvS huT hvT huv
      have hu_nM6 : u ∉ M6.biUnion id := fun hm => by
        obtain ⟨e6, he6M, hue6⟩ := mem_biUnion_id.mp hm
        have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := e6)
          (hM6.1 he6M) (mem_union_right _ he6M) hue6
        have h5 : PairDegree E' u = 5 := (mem_filter.mp (mem_inter.mp hu).1).2
        have hr5 : rdeg M A u ≤ 5 := by by_contra! h; exact huS (mem_filter.mpr ⟨(mem_inter.mp hu).2, h⟩)
        change PairDegree E' u + 1 ≤ rdeg M A u at hle; omega
      have hv_nM6 : v ∉ M6.biUnion id := fun hm => by
        obtain ⟨e6, he6M, hve6⟩ := mem_biUnion_id.mp hm
        have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := e6)
          (hM6.1 he6M) (mem_union_right _ he6M) hve6
        have h5 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
        have hr5 : rdeg M A v ≤ 5 := by by_contra! h; exact hvS (mem_filter.mpr ⟨(mem_inter.mp hv).2, h⟩)
        change PairDegree E' v + 1 ≤ rdeg M A v at hle; omega
      exact hM6max {u, v} huv
        (fun z hz => by rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, ‹_›⟩)
        (disjoint_left.mpr fun z hz1 hz2 => by rcases (show z = u ∨ z = v by simpa using hz1) with rfl | rfl; exact hu_nM6 hz2; exact hv_nM6 hz2)
    have hkill_tri_if_W89_not_S6_or_M0 : ∀ (M6 : S), IsMatchIn E (univ \ T.1) M6 →
        (∀ e ∈ E, e ⊆ univ \ T.1 → Disjoint e (M6.biUnion id) → False) →
        let E' := E \ (({({x0, y_in} : B)} : S) ∪ M6)
        let X5' := univ.filter fun v => PairDegree E' v = 5
        (∀ u : V, (u = w10 ∨ u = w11) → u ∈ S6W → w8 ∈ X5' ∩ W → w9 ∈ X5' ∩ W → u ∈ X5' ∩ W →
          ({w8, w9} : B) ∈ E' → ({w8, u} : B) ∈ E' → ({w9, u} : B) ∈ E' → False) →
        ∀ u : V, (u = w10 ∨ u = w11) → w8 ∈ X5' ∩ W → w9 ∈ X5' ∩ W → u ∈ X5' ∩ W →
          ({w8, w9} : B) ∈ E' → ({w8, u} : B) ∈ E' → ({w9, u} : B) ∈ E' → False := by
      intro M6 hM6 hM6max E' X5' hcaseS u hu h8m h9m hum h1 h2 h3
      have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
        have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
        have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
      by_cases h89S : 6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9
      · exact hno_tri_S6 u hu h89S (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 u hum)
          (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 (mem_sdiff.mp h3).1
      · push_neg at h89S
        have h8nS : w8 ∉ S6W := fun h => by have := (mem_filter.mp h).2; omega
        have h9nS : w9 ∉ S6W := fun h => by have := (mem_filter.mp h).2; omega
        by_cases huS : u ∈ S6W
        · exact hcaseS u hu huS h8m h9m hum h1 h2 h3
        · -- None of w8, w9, u is in S6W; at most 1 of {w8, w9, u} is in T.1 (block_no_pair_edge), so 2 are outside T.1!
          by_cases h8T : w8 ∈ T.1
          · have h9nT : w9 ∉ T.1 := fun h => block_no_pair_edge hL hM h8T h (mem_sdiff.mp h1).1
            have hunT : u ∉ T.1 := fun h => block_no_pair_edge hL hM h8T h (mem_sdiff.mp h2).1
            exact hM6_no_edge_out M6 hM6 hM6max w9 u h9m hum h9nS huS h9nT hunT (mem_sdiff.mp h3).1
          · by_cases h9T : w9 ∈ T.1
            · have hunT : u ∉ T.1 := fun h => block_no_pair_edge hL hM h9T h (mem_sdiff.mp h3).1
              exact hM6_no_edge_out M6 hM6 hM6max w8 u h8m hum h8nS huS h8T hunT (mem_sdiff.mp h2).1
            · exact hM6_no_edge_out M6 hM6 hM6max w8 w9 h8m h9m h8nS h9nS h8T h9T (mem_sdiff.mp h1).1
    -- Split on S6W.card = 0, 1, 2
    by_cases hS0 : S6W.card = 0
    · refine hfinish_with_M0W ∅ (isMatchIn_empty E (univ \ T.1)) (by simp) (by simp)
        (fun w hw => by have : 0 < S6W.card := card_pos.mpr ⟨w, hw⟩; omega)
        (fun M6 hM6 _ hM6max => by
          intro E' X5'
          have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
            have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
            have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
          refine hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5 ?_ ?_
          · exact hkill_tri_if_W89_not_S6_or_M0 M6 hM6 hM6max (fun u _ huS => by have : 0 < S6W.card := card_pos.mpr ⟨u, huS⟩; omega)
          · intro h8m h9m h10m h11m h1 h2 h3 h4
            have hnoS : ∀ w : V, w ∉ S6W := fun w hw => by have : 0 < S6W.card := card_pos.mpr ⟨w, hw⟩; omega
            have hu89 : w8 ∉ T.1 ∨ w9 ∉ T.1 := by by_contra! h; exact hT_n89 h
            have hv1011 : w10 ∉ T.1 ∨ w11 ∉ T.1 := by by_contra! h; exact hT_n1011 h
            rcases hu89 with h8nT | h9nT <;> rcases hv1011 with h10nT | h11nT
            · exact hM6_no_edge_out M6 hM6 hM6max w8 w10 h8m h10m (hnoS _) (hnoS _) h8nT h10nT (mem_sdiff.mp h1).1
            · exact hM6_no_edge_out M6 hM6 hM6max w8 w11 h8m h11m (hnoS _) (hnoS _) h8nT h11nT (pair_symm (mem_sdiff.mp h4).1)
            · exact hM6_no_edge_out M6 hM6 hM6max w9 w10 h9m h10m (hnoS _) (hnoS _) h9nT h10nT (pair_symm (mem_sdiff.mp h2).1)
            · exact hM6_no_edge_out M6 hM6 hM6max w9 w11 h9m h11m (hnoS _) (hnoS _) h9nT h11nT (mem_sdiff.mp h3).1)
    · by_cases hS1 : S6W.card = 1
      · obtain ⟨s1, hs1eq⟩ := card_eq_one.mp hS1
        have hs1S : s1 ∈ S6W := hs1eq ▸ mem_singleton_self s1
        have hs1W := (mem_filter.mp hs1S).1
        have hs1_nT : s1 ∉ T.1 := fun h => disjoint_left.mp hTdisj h hs1S
        -- Prefer u ∈ (W \ {s1}) \ T.1 with {s1, u} ∈ E!
        -- Note: if s1 ∈ {w8, w9}, u ∈ {w10, w11} \ T.1; if s1 ∈ {w10, w11}, u ∈ {w8, w9} \ T.1!
        by_cases hpartner : ∃ u ∈ (W.erase s1) \ T.1, ({s1, u} : B) ∈ E
        · obtain ⟨u, hu, hesu⟩ := hpartner
          have huW := mem_of_mem_erase (mem_sdiff.mp hu).1
          have hus1 := ne_of_mem_erase (mem_sdiff.mp hu).1
          have hu_nT := (mem_sdiff.mp hu).2
          let M0W : S := {({s1, u} : B)}
          have hM0W : IsMatchIn E (univ \ T.1) M0W := isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) hesu
            (mem_sdiff.mpr ⟨mem_univ _, hs1_nT⟩) (mem_sdiff.mpr ⟨mem_univ _, hu_nT⟩) (by simp)
          have hu_nS : u ∉ S6W := fun h => hus1 (mem_singleton.mp (hs1eq ▸ h))
          refine hfinish_with_M0W M0W hM0W
            (by intro h; obtain ⟨e, he, hx⟩ := mem_biUnion_id.mp h; rw [mem_singleton.mp he] at hx
                rcases (show x0 = s1 ∨ x0 = u by simpa using hx) with h' | h'
                · exact hW_nx0 s1 hs1W h'.symm
                · exact hW_nx0 u huW h'.symm)
            (by intro h; obtain ⟨e, he, hy⟩ := mem_biUnion_id.mp h; rw [mem_singleton.mp he] at hy
                rcases (show y_out = s1 ∨ y_out = u by simpa using hy) with h' | h'
                · exact hW_nY s1 hs1W (h' ▸ hyoY)
                · exact hW_nY u huW (h' ▸ hyoY))
            (fun w hw => by
              have hws : w = s1 := mem_singleton.mp (hs1eq ▸ hw)
              exact mem_biUnion_id.mpr ⟨{s1, u}, mem_singleton_self _, by simp [hws]⟩)
            (fun M6 hM6 hM0sub hM6max => by
              intro E' X5'
              -- u is covered by M0W ⊆ M6 and u ∉ S6W => u ∉ X5'!
              have hu_nX5 : u ∉ X5' := fun huX5 => by
                have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := {s1, u})
                  hesu (mem_union_right _ (hM0sub (mem_insert_of_mem (mem_singleton_self _)))) (mem_insert_of_mem (mem_singleton_self _))
                have h5 : PairDegree E' u = 5 := (mem_filter.mp huX5).2
                have hr5 : rdeg M A u ≤ 5 := by by_contra! h; exact hu_nS (mem_filter.mpr ⟨huW, h⟩)
                change PairDegree E' u + 1 ≤ rdeg M A u at hle; omega
              have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
                have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
                have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
              refine hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5 ?_ ?_
              · refine hkill_tri_if_W89_not_S6_or_M0 M6 hM6 hM6max (fun w hw hwS h8m h9m hwm h1 h2 h3 => ?_)
                -- w = s1 ∈ {w10, w11}, so u ∈ {w8, w9} (since {w10, w11} ∉ E) => u ∈ {w8, w9} ⊆ X5', contradicts hu_nX5!
                have hws : w = s1 := mem_singleton.mp (hs1eq ▸ hwS)
                have huW' := huW; rw [hWeq'] at huW'; simp only [mem_insert, mem_singleton] at huW'
                rcases huW' with hu' | hu' | hu' | hu' <;> rw [hu'] at hu_nX5 hus1 hesu
                · exact hu_nX5 (mem_inter.mp h8m).1
                · exact hu_nX5 (mem_inter.mp h9m).1
                · rcases hw with hw' | hw' <;> rw [hw'] at hws
                  · exact hus1 hws
                  · exact hno1011 (Finset.pair_comm w11 w10 ▸ hws ▸ hesu)
                · rcases hw with hw' | hw' <;> rw [hw'] at hws
                  · exact hno1011 (hws ▸ hesu)
                  · exact hus1 hws
              · intro h8m h9m h10m h11m _ _ _ _
                have huW' := huW; rw [hWeq'] at huW'; simp only [mem_insert, mem_singleton] at huW'
                rcases huW' with hu' | hu' | hu' | hu' <;> rw [hu'] at hu_nX5
                · exact hu_nX5 (mem_inter.mp h8m).1
                · exact hu_nX5 (mem_inter.mp h9m).1
                · exact hu_nX5 (mem_inter.mp h10m).1
                · exact hu_nX5 (mem_inter.mp h11m).1)
        · -- No u ∈ (W.erase s1) \ T.1 has {s1, u} ∈ E!
          push_neg at hpartner
          obtain ⟨z1, hz1⟩ := card_pos.mp (by have := hnb_w_free s1 hs1S; omega : 0 < (nb E s1 \ insert y_out T.1).card)
          have hz1_nb := (mem_sdiff.mp hz1).1
          have hz1_no : z1 ≠ y_out := fun h => (mem_sdiff.mp hz1).2 (mem_insert.mpr (Or.inl h))
          have hz1_nT : z1 ∉ T.1 := fun h => (mem_sdiff.mp hz1).2 (mem_insert.mpr (Or.inr h))
          have hz1_nx0 : z1 ≠ x0 := fun h => hW_nY s1 hs1W (mem_nb.mpr (Finset.pair_comm s1 x0 ▸ h ▸ mem_nb.mp hz1_nb))
          let M0W : S := {({s1, z1} : B)}
          have hM0W : IsMatchIn E (univ \ T.1) M0W := isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) (mem_nb.mp hz1_nb)
            (mem_sdiff.mpr ⟨mem_univ _, hs1_nT⟩) (mem_sdiff.mpr ⟨mem_univ _, hz1_nT⟩) (by simp)
          refine hfinish_with_M0W M0W hM0W
            (by intro h; obtain ⟨e, he, hx⟩ := mem_biUnion_id.mp h; rw [mem_singleton.mp he] at hx
                rcases (show x0 = s1 ∨ x0 = z1 by simpa using hx) with h' | h'
                · exact hW_nx0 s1 hs1W h'.symm
                · exact hz1_nx0 h'.symm)
            (by intro h; obtain ⟨e, he, hy⟩ := mem_biUnion_id.mp h; rw [mem_singleton.mp he] at hy
                rcases (show y_out = s1 ∨ y_out = z1 by simpa using hy) with h' | h'
                · exact hW_nY s1 hs1W (h' ▸ hyoY)
                · exact hz1_no h'.symm)
            (fun w hw => by
              have hws : w = s1 := mem_singleton.mp (hs1eq ▸ hw)
              exact mem_biUnion_id.mpr ⟨{s1, z1}, mem_singleton_self _, by simp [hws]⟩)
            (fun M6 hM6 _ hM6max => by
              intro E' X5'
              have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
                have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
                have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
              refine hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5 ?_ ?_
              · refine hkill_tri_if_W89_not_S6_or_M0 M6 hM6 hM6max (fun w hw hwS _ _ _ _ h2 h3 => ?_)
                have hws : w = s1 := mem_singleton.mp (hs1eq ▸ hwS)
                have hu89 : w8 ∉ T.1 ∨ w9 ∉ T.1 := by by_contra! h; exact hT_n89 h
                rcases hu89 with h8nT | h9nT
                · have h8ne : w8 ≠ s1 := by rw [← hws]; rcases hw with rfl | rfl; exact h810; exact h811
                  exact hpartner w8 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h8ne, hw8W⟩, h8nT⟩) (Finset.pair_comm w8 s1 ▸ hws ▸ (mem_sdiff.mp h2).1)
                · have h9ne : w9 ≠ s1 := by rw [← hws]; rcases hw with rfl | rfl; exact h910; exact h911
                  exact hpartner w9 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h9ne, hw9W⟩, h9nT⟩) (Finset.pair_comm w9 s1 ▸ hws ▸ (mem_sdiff.mp h3).1)
              · intro _ _ _ _ h1 h2 h3 h4
                have hu89 : w8 ∉ T.1 ∨ w9 ∉ T.1 := by by_contra! h; exact hT_n89 h
                have hv1011 : w10 ∉ T.1 ∨ w11 ∉ T.1 := by by_contra! h; exact hT_n1011 h
                rw [hWeq'] at hs1W; simp only [mem_insert, mem_singleton] at hs1W
                rcases hs1W with rfl | rfl | rfl | rfl
                · rcases hv1011 with h10nT | h11nT
                  · exact hpartner w10 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h810.symm, hw10W⟩, h10nT⟩) (mem_sdiff.mp h1).1
                  · exact hpartner w11 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h811.symm, hw11W⟩, h11nT⟩) (pair_symm (mem_sdiff.mp h4).1)
                · rcases hv1011 with h10nT | h11nT
                  · exact hpartner w10 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h910.symm, hw10W⟩, h10nT⟩) (pair_symm (mem_sdiff.mp h2).1)
                  · exact hpartner w11 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h911.symm, hw11W⟩, h11nT⟩) (mem_sdiff.mp h3).1
                · rcases hu89 with h8nT | h9nT
                  · exact hpartner w8 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h810, hw8W⟩, h8nT⟩) (pair_symm (mem_sdiff.mp h1).1)
                  · exact hpartner w9 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h910, hw9W⟩, h9nT⟩) (mem_sdiff.mp h2).1
                · rcases hu89 with h8nT | h9nT
                  · exact hpartner w8 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h811, hw8W⟩, h8nT⟩) (mem_sdiff.mp h4).1
                  · exact hpartner w9 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h911, hw9W⟩, h9nT⟩) (pair_symm (mem_sdiff.mp h3).1))
      · -- S6W.card = 2!
        have hS2 : S6W.card = 2 := by omega
        obtain ⟨s1, s2, hs12, hS2eq⟩ := card_eq_two.mp hS2
        have hs1S : s1 ∈ S6W := hS2eq ▸ mem_insert_self _ _
        have hs2S : s2 ∈ S6W := hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hs1W := (mem_filter.mp hs1S).1; have hs2W := (mem_filter.mp hs2S).1
        have hs1_nT : s1 ∉ T.1 := fun h => disjoint_left.mp hTdisj h hs1S
        have hs2_nT : s2 ∉ T.1 := fun h => disjoint_left.mp hTdisj h hs2S
        by_cases hes12 : ({s1, s2} : B) ∈ E
        · -- Put {s1, s2} in M0W! Covers BOTH s1, s2 AND removes {s1, s2} from E'!
          -- Also note: {s1, s2} ∈ E and {w10, w11} ∉ E => at least one of s1, s2 is in {w8, w9}!
          -- So hno_tri_S6 kills ALL triangles, and {s1, s2} ∉ E' kills C4 (if {s1, s2} = {w8, w9}, then C4 + {w8, w9} gives triangle {w8, w9, w10})!
          let M0W : S := {({s1, s2} : B)}
          have hM0W : IsMatchIn E (univ \ T.1) M0W := isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) hes12
            (mem_sdiff.mpr ⟨mem_univ _, hs1_nT⟩) (mem_sdiff.mpr ⟨mem_univ _, hs2_nT⟩) (by simp)
          have h89_S6 : 6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9 := by
            by_contra! h
            have h1 : s1 = w10 ∨ s1 = w11 := by
              rw [hWeq'] at hs1W; simp only [mem_insert, mem_singleton] at hs1W
              rcases hs1W with rfl | rfl | rfl | rfl
              · have := (mem_filter.mp hs1S).2; omega
              · have := (mem_filter.mp hs1S).2; omega
              · exact Or.inl rfl
              · exact Or.inr rfl
            have h2 : s2 = w10 ∨ s2 = w11 := by
              rw [hWeq'] at hs2W; simp only [mem_insert, mem_singleton] at hs2W
              rcases hs2W with rfl | rfl | rfl | rfl
              · have := (mem_filter.mp hs2S).2; omega
              · have := (mem_filter.mp hs2S).2; omega
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hs12 rfl
            · exact hno1011 hes12
            · exact hno1011 (pair_symm hes12)
            · exact hs12 rfl
          refine hfinish_with_M0W M0W hM0W
            (by intro h; obtain ⟨e, he, hx⟩ := mem_biUnion_id.mp h; rw [mem_singleton.mp he] at hx
                rcases (show x0 = s1 ∨ x0 = s2 by simpa using hx) with h' | h'
                · exact hW_nx0 s1 hs1W h'.symm
                · exact hW_nx0 s2 hs2W h'.symm)
            (by intro h; obtain ⟨e, he, hy⟩ := mem_biUnion_id.mp h; rw [mem_singleton.mp he] at hy
                rcases (show y_out = s1 ∨ y_out = s2 by simpa using hy) with h' | h'
                · exact hW_nY s1 hs1W (h' ▸ hyoY)
                · exact hW_nY s2 hs2W (h' ▸ hyoY))
            (fun w hw => by
              rw [hS2eq] at hw
              rcases (show w = s1 ∨ w = s2 by simpa using hw) with hw' | hw' <;> rw [hw']
              · exact mem_biUnion_id.mpr ⟨{s1, s2}, mem_singleton_self _, by simp⟩
              · exact mem_biUnion_id.mpr ⟨{s1, s2}, mem_singleton_self _, by simp⟩)
            (fun M6 _ hM0sub _ => by
              intro E' X5'
              have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
                have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
                have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
              have hs12_nE' : ({s1, s2} : B) ∉ E' := fun h =>
                (mem_sdiff.mp h).2 (mem_union_right _ (hM0sub (mem_insert_of_mem (mem_singleton_self _))))
              refine hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5
                (fun u hu h8m h9m hum h1 h2 h3 => hno_tri_S6 u hu h89_S6 (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 u hum)
                  (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 (mem_sdiff.mp h3).1)
                (fun h8m h9m h10m h11m h1 h2 h3 h4 => by
                  have hsymE' : ∀ {x y : V}, ({x, y} : B) ∈ E' → ({y, x} : B) ∈ E' := fun {x y} h => Finset.pair_comm x y ▸ h
                  rw [hWeq'] at hs1W hs2W; simp only [mem_insert, mem_singleton] at hs1W hs2W
                  rcases hs1W with h1' | h1' | h1' | h1' <;> rcases hs2W with h2' | h2' | h2' | h2' <;>
                    (rw [h1', h2'] at hs12 hs12_nE' hes12)
                  all_goals first
                    | exact (hs12 rfl).elim
                    | exact hs12_nE' h1 | exact hs12_nE' (hsymE' h1)
                    | exact hs12_nE' h2 | exact hs12_nE' (hsymE' h2)
                    | exact hs12_nE' h3 | exact hs12_nE' (hsymE' h3)
                    | exact hs12_nE' h4 | exact hs12_nE' (hsymE' h4)
                    | exact hno1011 hes12 | exact hno1011 (Finset.pair_comm w11 w10 ▸ hes12)
                    | exact hno_tri_S6 w10 (Or.inl rfl) h89_S6 (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 w10 h10m)
                        hes12 (mem_sdiff.mp h1).1 (Finset.pair_comm w10 w9 ▸ (mem_sdiff.mp h2).1)
                    | exact hno_tri_S6 w10 (Or.inl rfl) h89_S6 (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 w10 h10m)
                        (Finset.pair_comm w9 w8 ▸ hes12) (mem_sdiff.mp h1).1 (Finset.pair_comm w10 w9 ▸ (mem_sdiff.mp h2).1)))
        · -- {s1, s2} ∉ E!
          -- Check if some u ∈ (W \ {s1, s2}) \ T.1 is adjacent to s1 or s2!
          have hpair_u : ∀ (sa sb : V) (hsaS : sa ∈ S6W) (hsbS : sb ∈ S6W) (hsab : sa ≠ sb)
              (hno_ab : ({sa, sb} : B) ∉ E) (hSeq : S6W = {sa, sb})
              (u : V), u ∈ (W \ {sa, sb}) \ T.1 → ({sa, u} : B) ∈ E → False := by
            intro sa sb hsaS hsbS hsab hno_ab hSeq u hu hesau
            have huW := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
            have hu_nab := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
            have hu_nT := (mem_sdiff.mp hu).2
            have husa : u ≠ sa := fun h => hu_nab (by simp [h])
            have husb : u ≠ sb := fun h => hu_nab (by simp [h])
            have hu_nS : u ∉ S6W := fun h => hu_nab (hSeq ▸ h)
            have hsaW := (mem_filter.mp hsaS).1; have hsbW := (mem_filter.mp hsbS).1
            have hsa_nT : sa ∉ T.1 := fun h => disjoint_left.mp hTdisj h hsaS
            have hsb_nT : sb ∉ T.1 := fun h => disjoint_left.mp hTdisj h hsbS
            -- Pick z2 ∈ nb E sb \ (T.1 ∪ {y_out, u}) (card >= 2 - 1 = 1, and sa ∉ nb sb since {sa, sb} ∉ E!)
            have hrem_b : 1 ≤ ((nb E sb \ insert y_out T.1).erase u).card := by
              have h2 := hnb_w_free sb hsbS
              by_cases hm : u ∈ nb E sb \ insert y_out T.1; · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            obtain ⟨z2, hz2⟩ := card_pos.mp hrem_b
            have hz2_u : z2 ≠ u := ne_of_mem_erase hz2
            have hz2m := mem_of_mem_erase hz2
            have hz2_nb := (mem_sdiff.mp hz2m).1
            have hz2_no : z2 ≠ y_out := fun h => (mem_sdiff.mp hz2m).2 (mem_insert.mpr (Or.inl h))
            have hz2_nT : z2 ∉ T.1 := fun h => (mem_sdiff.mp hz2m).2 (mem_insert.mpr (Or.inr h))
            have hz2_nsa : z2 ≠ sa := fun h => hno_ab (Finset.pair_comm sb sa ▸ h ▸ mem_nb.mp hz2_nb)
            have hz2_nsb : z2 ≠ sb := fun h => not_self_nb h2E sb (h ▸ hz2_nb)
            have hz2_nx0 : z2 ≠ x0 := fun h => hW_nY sb hsbW (mem_nb.mpr (Finset.pair_comm sb x0 ▸ h ▸ mem_nb.mp hz2_nb))
            let edges : List (V × V) := [(sa, u), (sb, z2)]
            let M0W : S := (edges.map (fun p => ({p.1, p.2} : B))).toFinset
            have hM0W : IsMatchIn E (univ \ T.1) M0W := build_M0_pairs
              (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl; exact hesau; exact mem_nb.mp hz2_nb)
              (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hsa_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hu_nT⟩⟩
                  · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hsb_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hz2_nT⟩⟩)
              (by simp only [edges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
                  refine ⟨fun q hq => by rcases hq with rfl; exact ⟨hsab, hz2_nsa.symm, husb, hz2_u.symm⟩, fun _ h => False.elim h⟩)
            have hmemM0W : ∀ p ∈ edges, p.1 ∈ M0W.biUnion id ∧ p.2 ∈ M0W.biUnion id := fun p hp =>
              ⟨mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_self _ _⟩,
               mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩⟩
            refine hfinish_with_M0W M0W hM0W
              (by intro h; obtain ⟨e, he, hx⟩ := mem_biUnion_id.mp h
                  simp only [M0W, edges, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at he
                  rcases he with rfl | rfl
                  · rcases (show x0 = sa ∨ x0 = u by simpa using hx) with h' | h'
                    · exact hW_nx0 sa hsaW h'.symm
                    · exact hW_nx0 u huW h'.symm
                  · rcases (show x0 = sb ∨ x0 = z2 by simpa using hx) with h' | h'
                    · exact hW_nx0 sb hsbW h'.symm
                    · exact hz2_nx0 h'.symm)
              (by intro h; obtain ⟨e, he, hy⟩ := mem_biUnion_id.mp h
                  simp only [M0W, edges, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at he
                  rcases he with rfl | rfl
                  · rcases (show y_out = sa ∨ y_out = u by simpa using hy) with h' | h'
                    · exact hW_nY sa hsaW (h' ▸ hyoY)
                    · exact hW_nY u huW (h' ▸ hyoY)
                  · rcases (show y_out = sb ∨ y_out = z2 by simpa using hy) with h' | h'
                    · exact hW_nY sb hsbW (h' ▸ hyoY)
                    · exact hz2_no h'.symm)
              (fun w hw => by
                rw [hSeq] at hw
                rcases (show w = sa ∨ w = sb by simpa using hw) with hw' | hw' <;> rw [hw']
                · exact (hmemM0W (sa, u) (by simp [edges])).1
                · exact (hmemM0W (sb, z2) (by simp [edges])).1)
              (fun M6 hM6 hM0sub hM6max => by
                intro E' X5'
                have hu_nX5 : u ∉ X5' := fun huX5 => by
                  have hle := pairDegree_sdiff_one (E := E) (F := {({x0, y_in} : B)} ∪ M6) (e1 := {sa, u})
                    hesau (mem_union_right _ (hM0sub (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(sa, u), by simp [edges], rfl⟩))))) (mem_insert_of_mem (mem_singleton_self _))
                  have h5 : PairDegree E' u = 5 := (mem_filter.mp huX5).2
                  have hr5 : rdeg M A u ≤ 5 := by by_contra! h; exact hu_nS (mem_filter.mpr ⟨huW, h⟩)
                  change PairDegree E' u + 1 ≤ rdeg M A u at hle; omega
                have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
                  have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
                  have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
                refine hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5 ?_ ?_
                · refine hkill_tri_if_W89_not_S6_or_M0 M6 hM6 hM6max (fun w hw hwS h8m h9m hwm h1 h2 h3 => ?_)
                  -- w ∈ {w10, w11} ∩ S6W. If w8 or w9 ∈ S6W, hno_tri_S6 already killed it!
                  -- Otherwise S6W = {w10, w11}, so u ∈ W \ S6W = {w8, w9}, contradicting hu_nX5!
                  by_cases h89S : 6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9
                  · exact hno_tri_S6 w hw h89S (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 w hwm)
                      (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 (mem_sdiff.mp h3).1
                  · push_neg at h89S
                    have hS6_eq1011 : S6W = {w10, w11} := by
                      have hsub : S6W ⊆ {w10, w11} := fun z hz => by
                        have hzW : z ∈ W := (mem_filter.mp hz).1; rw [hWeq'] at hzW; simp only [mem_insert, mem_singleton] at hzW
                        rcases hzW with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                        · have := (mem_filter.mp hz).2; omega
                        · have := (mem_filter.mp hz).2; omega
                        · simp
                        · simp
                      exact eq_of_subset_of_card_le hsub (by rw [card_pair h1011]; exact hS2.ge)
                    have hu89 : u = w8 ∨ u = w9 := by
                      have huW' := huW; rw [hWeq'] at huW'; simp only [mem_insert, mem_singleton] at huW'
                      rcases huW' with hu' | hu' | hu' | hu'
                      · exact Or.inl hu'
                      · exact Or.inr hu'
                      · exact (hu_nS (by rw [hu', hS6_eq1011]; simp)).elim
                      · exact (hu_nS (by rw [hu', hS6_eq1011]; simp)).elim
                    rcases hu89 with rfl | rfl
                    · exact hu_nX5 (mem_inter.mp h8m).1
                    · exact hu_nX5 (mem_inter.mp h9m).1
                · intro h8m h9m h10m h11m _ _ _ _
                  have huW' := huW; rw [hWeq'] at huW'; simp only [mem_insert, mem_singleton] at huW'
                  rcases huW' with hu' | hu' | hu' | hu' <;> rw [hu'] at hu_nX5
                  · exact hu_nX5 (mem_inter.mp h8m).1
                  · exact hu_nX5 (mem_inter.mp h9m).1
                  · exact hu_nX5 (mem_inter.mp h10m).1
                  · exact hu_nX5 (mem_inter.mp h11m).1)
          by_cases hp1 : ∃ u ∈ (W \ {s1, s2}) \ T.1, ({s1, u} : B) ∈ E
          · obtain ⟨u, hu, he⟩ := hp1
            exact hpair_u s1 s2 hs1S hs2S hs12 hes12 hS2eq u hu he
          · by_cases hp2 : ∃ u ∈ (W \ {s1, s2}) \ T.1, ({s2, u} : B) ∈ E
            · obtain ⟨u, hu, he⟩ := hp2
              have hSeq' : S6W = {s2, s1} := hS2eq.trans (Finset.pair_comm s1 s2)
              have hu' : u ∈ (W \ {s2, s1}) \ T.1 := by rw [Finset.pair_comm s2 s1]; exact hu
              exact hpair_u s2 s1 hs2S hs1S hs12.symm (fun h => hes12 (pair_symm h)) hSeq' u hu' he
            · -- Neither s1 nor s2 has any neighbor in (W \ {s1, s2}) \ T.1!
              push_neg at hp1 hp2
              obtain ⟨z1, hz1⟩ := card_pos.mp (by have := hnb_w_free s1 hs1S; omega : 0 < (nb E s1 \ insert y_out T.1).card)
              have hrem2 : 1 ≤ ((nb E s2 \ insert y_out T.1).erase z1).card := by
                have h2 := hnb_w_free s2 hs2S
                by_cases hm : z1 ∈ nb E s2 \ insert y_out T.1; · rw [card_erase_of_mem hm]; omega
                · rw [erase_eq_of_notMem hm]; omega
              obtain ⟨z2, hz2⟩ := card_pos.mp hrem2
              have hz21 : z2 ≠ z1 := ne_of_mem_erase hz2
              have hz2m := mem_of_mem_erase hz2
              have hz1_nb := (mem_sdiff.mp hz1).1; have hz2_nb := (mem_sdiff.mp hz2m).1
              have hz1_no : z1 ≠ y_out := fun h => (mem_sdiff.mp hz1).2 (mem_insert.mpr (Or.inl h))
              have hz1_nT : z1 ∉ T.1 := fun h => (mem_sdiff.mp hz1).2 (mem_insert.mpr (Or.inr h))
              have hz2_no : z2 ≠ y_out := fun h => (mem_sdiff.mp hz2m).2 (mem_insert.mpr (Or.inl h))
              have hz2_nT : z2 ∉ T.1 := fun h => (mem_sdiff.mp hz2m).2 (mem_insert.mpr (Or.inr h))
              have hz1_ns2 : z1 ≠ s2 := fun h => hes12 (h ▸ mem_nb.mp hz1_nb)
              have hz2_ns1 : z2 ≠ s1 := fun h => hes12 (Finset.pair_comm s2 s1 ▸ h ▸ mem_nb.mp hz2_nb)
              have hz1_nx0 : z1 ≠ x0 := fun h => hW_nY s1 hs1W (mem_nb.mpr (Finset.pair_comm s1 x0 ▸ h ▸ mem_nb.mp hz1_nb))
              have hz2_nx0 : z2 ≠ x0 := fun h => hW_nY s2 hs2W (mem_nb.mpr (Finset.pair_comm s2 x0 ▸ h ▸ mem_nb.mp hz2_nb))
              let edges : List (V × V) := [(s1, z1), (s2, z2)]
              let M0W : S := (edges.map (fun p => ({p.1, p.2} : B))).toFinset
              have hM0W : IsMatchIn E (univ \ T.1) M0W := build_M0_pairs
                (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl; exact mem_nb.mp hz1_nb; exact mem_nb.mp hz2_nb)
                (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl
                    · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hs1_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hz1_nT⟩⟩
                    · exact ⟨mem_sdiff.mpr ⟨mem_univ _, hs2_nT⟩, mem_sdiff.mpr ⟨mem_univ _, hz2_nT⟩⟩)
                (by simp only [edges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
                    refine ⟨fun q hq => by rcases hq with rfl; exact ⟨hs12, hz2_ns1.symm, hz1_ns2, hz21.symm⟩, fun _ h => False.elim h⟩)
              have hmemM0W : ∀ p ∈ edges, p.1 ∈ M0W.biUnion id ∧ p.2 ∈ M0W.biUnion id := fun p hp =>
                ⟨mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_self _ _⟩,
                 mem_biUnion_id.mpr ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩⟩
              have hno_W_edge : ∀ s ∈ S6W, ∀ u ∈ (W \ S6W) \ T.1, ({s, u} : B) ∉ E := fun s hs u hu => by
                rw [hS2eq] at hs hu
                rcases (show s = s1 ∨ s = s2 by simpa using hs) with rfl | rfl
                · exact hp1 u hu
                · exact hp2 u hu
              refine hfinish_with_M0W M0W hM0W
                (by intro h; obtain ⟨e, he, hx⟩ := mem_biUnion_id.mp h
                    simp only [M0W, edges, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at he
                    rcases he with rfl | rfl
                    · rcases (show x0 = s1 ∨ x0 = z1 by simpa using hx) with h' | h'
                      · exact hW_nx0 s1 hs1W h'.symm
                      · exact hz1_nx0 h'.symm
                    · rcases (show x0 = s2 ∨ x0 = z2 by simpa using hx) with h' | h'
                      · exact hW_nx0 s2 hs2W h'.symm
                      · exact hz2_nx0 h'.symm)
                (by intro h; obtain ⟨e, he, hy⟩ := mem_biUnion_id.mp h
                    simp only [M0W, edges, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at he
                    rcases he with rfl | rfl
                    · rcases (show y_out = s1 ∨ y_out = z1 by simpa using hy) with h' | h'
                      · exact hW_nY s1 hs1W (h' ▸ hyoY)
                      · exact hz1_no h'.symm
                    · rcases (show y_out = s2 ∨ y_out = z2 by simpa using hy) with h' | h'
                      · exact hW_nY s2 hs2W (h' ▸ hyoY)
                      · exact hz2_no h'.symm)
                (fun w hw => by
                  rw [hS2eq] at hw
                  rcases (show w = s1 ∨ w = s2 by simpa using hw) with hw' | hw' <;> rw [hw']
                  · exact (hmemM0W (s1, z1) (by simp [edges])).1
                  · exact (hmemM0W (s2, z2) (by simp [edges])).1)
                (fun M6 hM6 _ hM6max => by
                  intro E' X5'
                  have hXW_ge5 : ∀ w ∈ X5' ∩ W, 5 ≤ rdeg M A w := fun w hw => by
                    have hle : PairDegree E' w ≤ rdeg M A w := card_le_card (filter_subset_filter _ sdiff_subset)
                    have h5 : PairDegree E' w = 5 := (mem_filter.mp (mem_inter.mp hw).1).2; omega
                  refine hforW_of M6 {({x0, y_in} : B)} (X5' ∩ W) inter_subset_right hXW_ge5 ?_ ?_
                  · refine hkill_tri_if_W89_not_S6_or_M0 M6 hM6 hM6max (fun w hw hwS h8m h9m hwm h1 h2 h3 => ?_)
                    by_cases h89S : 6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9
                    · exact hno_tri_S6 w hw h89S (hXW_ge5 w8 h8m) (hXW_ge5 w9 h9m) (hXW_ge5 w hwm)
                        (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 (mem_sdiff.mp h3).1
                    · push_neg at h89S
                      have h8nS : w8 ∉ S6W := fun h => by have := (mem_filter.mp h).2; omega
                      have h9nS : w9 ∉ S6W := fun h => by have := (mem_filter.mp h).2; omega
                      have hu89 : w8 ∉ T.1 ∨ w9 ∉ T.1 := by by_contra! h; exact hT_n89 h
                      rcases hu89 with h8nT | h9nT
                      · exact hno_W_edge w hwS w8 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw8W, h8nS⟩, h8nT⟩) (pair_symm (mem_sdiff.mp h2).1)
                      · exact hno_W_edge w hwS w9 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw9W, h9nS⟩, h9nT⟩) (pair_symm (mem_sdiff.mp h3).1)
                  · intro _ _ _ _ h1 h2 h3 h4
                    -- Since {s1, s2} ∉ E and we have C4 w8-w10-w9-w11-w8, {s1, s2} MUST be {w8, w9} or {w10, w11}!
                    -- In either case, the other pair has a vertex u ∉ T.1, adjacent to s1! Contradicts hno_W_edge!
                    have hno_s12 : ({s1, s2} : B) ∉ E := hes12
                    have hu89 : w8 ∉ T.1 ∨ w9 ∉ T.1 := by by_contra! h; exact hT_n89 h
                    have hv1011 : w10 ∉ T.1 ∨ w11 ∉ T.1 := by by_contra! h; exact hT_n1011 h
                    have hs1W' := hs1W; have hs2W' := hs2W
                    rw [hWeq'] at hs1W' hs2W'; simp only [mem_insert, mem_singleton] at hs1W' hs2W'
                    rcases hs1W' with h1' | h1' | h1' | h1' <;> rcases hs2W' with h2' | h2' | h2' | h2'
                    all_goals first
                      | exact (hs12 (h1'.trans h2'.symm)).elim
                      | exact hno_s12 (h1' ▸ h2' ▸ (mem_sdiff.mp h1).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ pair_symm (mem_sdiff.mp h1).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ (mem_sdiff.mp h2).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ pair_symm (mem_sdiff.mp h2).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ (mem_sdiff.mp h3).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ pair_symm (mem_sdiff.mp h3).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ (mem_sdiff.mp h4).1)
                      | exact hno_s12 (h1' ▸ h2' ▸ pair_symm (mem_sdiff.mp h4).1)
                      | (have h10nS : w10 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w10 = s1 ∨ w10 = s2 by simpa using h) with h' | h' <;> [exact h810 (h1'.symm.trans h'.symm); exact h910 (h2'.symm.trans h'.symm)]
                         have h11nS : w11 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w11 = s1 ∨ w11 = s2 by simpa using h) with h' | h' <;> [exact h811 (h1'.symm.trans h'.symm); exact h911 (h2'.symm.trans h'.symm)]
                         rcases hv1011 with h10nT | h11nT
                         · exact hno_W_edge s1 hs1S w10 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw10W, h10nS⟩, h10nT⟩) (h1' ▸ (mem_sdiff.mp h1).1)
                         · exact hno_W_edge s1 hs1S w11 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw11W, h11nS⟩, h11nT⟩) (h1' ▸ pair_symm (mem_sdiff.mp h4).1))
                      | (have h10nS : w10 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w10 = s1 ∨ w10 = s2 by simpa using h) with h' | h' <;> [exact h910 (h1'.symm.trans h'.symm); exact h810 (h2'.symm.trans h'.symm)]
                         have h11nS : w11 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w11 = s1 ∨ w11 = s2 by simpa using h) with h' | h' <;> [exact h911 (h1'.symm.trans h'.symm); exact h811 (h2'.symm.trans h'.symm)]
                         rcases hv1011 with h10nT | h11nT
                         · exact hno_W_edge s1 hs1S w10 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw10W, h10nS⟩, h10nT⟩) (h1' ▸ pair_symm (mem_sdiff.mp h2).1)
                         · exact hno_W_edge s1 hs1S w11 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw11W, h11nS⟩, h11nT⟩) (h1' ▸ (mem_sdiff.mp h3).1))
                      | (have h8nS : w8 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w8 = s1 ∨ w8 = s2 by simpa using h) with h' | h' <;> [exact h810 (h'.trans h1'); exact h811 (h'.trans h2')]
                         have h9nS : w9 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w9 = s1 ∨ w9 = s2 by simpa using h) with h' | h' <;> [exact h910 (h'.trans h1'); exact h911 (h'.trans h2')]
                         rcases hu89 with h8nT | h9nT
                         · exact hno_W_edge s1 hs1S w8 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw8W, h8nS⟩, h8nT⟩) (h1' ▸ pair_symm (mem_sdiff.mp h1).1)
                         · exact hno_W_edge s1 hs1S w9 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw9W, h9nS⟩, h9nT⟩) (h1' ▸ (mem_sdiff.mp h2).1))
                      | (have h8nS : w8 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w8 = s1 ∨ w8 = s2 by simpa using h) with h' | h' <;> [exact h811 (h'.trans h1'); exact h810 (h'.trans h2')]
                         have h9nS : w9 ∉ S6W := fun h => by rw [hS2eq] at h; rcases (show w9 = s1 ∨ w9 = s2 by simpa using h) with h' | h' <;> [exact h911 (h'.trans h1'); exact h910 (h'.trans h2')]
                         rcases hu89 with h8nT | h9nT
                         · exact hno_W_edge s1 hs1S w8 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw8W, h8nS⟩, h8nT⟩) (h1' ▸ (mem_sdiff.mp h4).1)
                         · exact hno_W_edge s1 hs1S w9 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw9W, h9nS⟩, h9nT⟩) (h1' ▸ pair_symm (mem_sdiff.mp h3).1)))

end E19K6H1_H4H4R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1

open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H4R1

private abbrev H1_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) ∧
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3 ∧
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) ∧
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2

private abbrev H2_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 →
      let W := (univ : B) \ insert x0 (nb (remaining M A) x0)
      let S6W := W.filter fun w => 6 ≤ rdeg M A w
      (S6W.card = 3 → ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1) ∧
      ((S6W = {w8, w9, w10} ∨ S6W = {w8, w9, w11}) → ∃ a b, a ∈ S6W ∧ b ∈ S6W ∧ a ≠ b ∧ ({a, b} : B) ∈ remaining M A) ∧
      (S6W = {w8, w10, w11} → ({w8, w10} : B) ∉ remaining M A → ({w8, w11} : B) ∉ remaining M A →
        ({w8, w9} : B) ∈ remaining M A ∨ ({w10, w9} : B) ∈ remaining M A ∨ ({w11, w9} : B) ∈ remaining M A)

private abbrev H3_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      ∀ u : V, (u = w10 ∨ u = w11) → (6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w9) →
      5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → 5 ≤ rdeg M A u →
      ({w8, w9} : B) ∈ remaining M A → ({w8, u} : B) ∈ remaining M A → ({w9, u} : B) ∈ remaining M A → False

private abbrev H4_prop : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ (x0 : V), rdeg M A x0 = 7 → u0MinProp M c A x0 → (used c A x0).card = 3 →
    ∀ (T0 : ↑(Triples M)) (w8 w9 w10 w11 : V) (c1 c2 : I) (b1 b2 : Bool),
      x0 ∈ T0.1 → w10 ∈ T0.1 → w11 ∈ T0.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      c T0 ≠ c1 → c T0 ≠ c2 → c1 ≠ c2 →
      (({x0, w8} : B), c1) ∈ A → (({x0, w9} : B), c2) ∈ A →
      (if b1 then (∀ y ∈ nb (remaining M A) x0, c1 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w8)) →
      (if b2 then (∀ y ∈ nb (remaining M A) x0, c2 ∈ used c A y) else ((univ : Finset I) \ used c A x0 ⊆ used c A w9)) →
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
      (∀ y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5),
        ∀ y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5), y1 ≠ y2 → ({y1, y2} : B) ∉ remaining M A) →
      ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 2 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 2 →
      (∀ (T : ↑(Triples M)) (y1 y2 : V), c T ∉ used c A x0 →
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
        y1 ∈ T.1 → y2 ∈ T.1 →
        (nb (remaining M A) y2 ∩ (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 5 ≤ rdeg M A w)).card ≤ 1) ∧
      (∀ (T : ↑(Triples M)) (y1 y2 : V),
        c T ∉ used c A x0 → (T.1 ∩ (nb (remaining M A) x0 \ {y1, y2})).Nonempty →
        Disjoint T.1 (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w) →
        ¬ (w8 ∈ T.1 ∧ w9 ∈ T.1) →
        y1 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) →
        y2 ∈ (nb (remaining M A) x0).filter (fun y => rdeg M A y = 5) → y1 ≠ y2 →
        ∀ (XW : B), XW ⊆ (univ : B) \ insert x0 (nb (remaining M A) x0) →
        (∀ w ∈ XW, 5 ≤ rdeg M A w) →
        ∀ p ∈ XW, ∀ q ∈ XW, p ≠ q →
        (6 ≤ rdeg M A p ∨ p ∈ T.1) → (6 ≤ rdeg M A q ∨ q ∈ T.1) →
        ({y2, p} : B) ∈ remaining M A → ({y2, q} : B) ∈ remaining M A →
        ({p, q} : B) ∉ remaining M A ∧
        (∀ r ∈ XW, ({p, r} : B) ∈ remaining M A → ({r, q} : B) ∉ remaining M A) ∧
        (∀ r1 ∈ XW, ∀ r2 ∈ XW, ({p, r1} : B) ∈ remaining M A → ({r1, r2} : B) ∈ remaining M A → ({r2, q} : B) ∉ remaining M A))

def H1 : Prop := H1_prop

def H2 : Prop := H2_prop

def H3 : Prop := H3_prop

def H4 : Prop := H4_prop

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
  obtain ⟨T0, w8, w9, w10, w11, c1, c2, b1, b2, hxT0, hw10T0, hw11T0,
    hw8W, hw9W, hw10W, hw11W, h89, h810, h811, h910, h911, h1011,
    hc01, hc02, hc12, hA8, hA9, hb1, hb2⟩ := exists_u3_decomp hL hM hc hA hmin hrx0 hu0
  have h2E : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hW4 : ((univ : B) \ insert x0 (nb (remaining M A) x0)).card = 4 := by
    have hc' := card_sdiff_add_card_eq_card (subset_univ (insert x0 (nb (remaining M A) x0)))
    rw [card_insert_of_notMem (not_self_nb h2E x0), nb_card h2E x0, show PairDegree (remaining M A) x0 = 7 from hrx0,
        card_univ, Fintype.card_fin] at hc'
    omega
  have hWeq : (univ : B) \ insert x0 (nb (remaining M A) x0) = {w8, w9, w10, w11} := (eq_of_subset_of_card_le
    (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    (by rw [card_insert_of_notMem (by simp [h89, h810, h811]), card_insert_of_notMem (by simp [h910, h911]),
            card_pair h1011, hW4])).symm
  obtain ⟨hYle5, hS6le3, hY5_ind, hY5le2⟩ := h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2
  obtain ⟨hS63_Y5le1, h89u_edge, h81011_ind⟩ := h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2
    hYle5 hY5_ind hY5le2
  have h91011_ind := (h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w9 w8 w10 w11 c2 c1 b2 b1 hxT0 hw10T0 hw11T0 hw9W hw8W hw10W hw11W h89.symm h910 h911 h810 h811 h1011 hc02 hc01 hc12.symm hA9 hA8 hb2 hb1
    hYle5 hY5_ind hY5le2).2.2
  have hno_tri := h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
    T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2 hYle5
  let W := (univ : B) \ insert x0 (nb (remaining M A) x0)
  let S6W := W.filter fun w => 6 ≤ rdeg M A w
  -- Check if S6W.card = 3 and S6W is independent -> killed by u3_ind_b10_contradiction!
  have hS63_edge : S6W.card = 3 → ∃ a b, a ∈ S6W ∧ b ∈ S6W ∧ a ≠ b ∧ ({a, b} : B) ∈ remaining M A := fun hS63 => by
    by_contra hno
    push_neg at hno
    have hmiss : ∃ u ∈ W, u ∉ S6W := by
      have hpos : 0 < (W \ S6W).card := by rw [card_sdiff_of_subset (filter_subset _ _), hW4]; change 0 < 4 - S6W.card; omega
      obtain ⟨u, hu⟩ := card_pos.mp hpos; exact ⟨u, (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
    obtain ⟨u, huW, hunS⟩ := hmiss
    have hotherS : ∀ v ∈ W, v ≠ u → v ∈ S6W := fun v hv hvu => by
      by_contra hvnS
      have hsub : S6W ⊆ W \ {u, v} := fun z hz => mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun h => by
        rcases (show z = u ∨ z = v by simpa using h) with rfl | rfl; exact hunS hz; exact hvnS hz⟩
      have hle := card_le_card hsub
      have huvsub : ({u, v} : B) ⊆ W := fun z hz => by rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl <;> assumption
      rw [card_sdiff_of_subset huvsub, hW4, card_pair hvu.symm] at hle; omega
    have huW' : u ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) := huW; rw [hWeq] at huW'; simp only [mem_insert, mem_singleton] at huW'
    rcases huW' with hu8 | hu9 | hu10 | hu11
    · rw [hu8] at hunS hotherS
      have hSeq : S6W = {w9, w10, w11} := (eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with hz' | hz' | hz' <;> rw [hz']; exact hotherS w9 hw9W h89.symm; exact hotherS w10 hw10W h810.symm; exact hotherS w11 hw11W h811.symm)
        (by rw [card_insert_of_notMem (by simp [h910, h911]), card_pair h1011, hS63])).symm
      have hno910 := hno w9 w10 (hotherS w9 hw9W h89.symm) (hotherS w10 hw10W h810.symm) h910
      have hno911 := hno w9 w11 (hotherS w9 hw9W h89.symm) (hotherS w11 hw11W h811.symm) h911
      have hw8nbr := h91011_ind hSeq hno910 hno911
      have hWeq' : W = {w9, w8, w10, w11} := hWeq.trans (by ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
      exact u3_ind_b10_contradiction hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0 hYle5 (hS63_Y5le1 hS63)
        hxT0 hw10T0 hw11T0 hA9 hA8 hWeq' h89.symm h910 h911 h810 h811 h1011 hSeq hno910 hno911 hw8nbr
    · rw [hu9] at hunS hotherS
      have hSeq : S6W = {w8, w10, w11} := (eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with hz' | hz' | hz' <;> rw [hz']; exact hotherS w8 hw8W h89; exact hotherS w10 hw10W h910.symm; exact hotherS w11 hw11W h911.symm)
        (by rw [card_insert_of_notMem (by simp [h810, h811]), card_pair h1011, hS63])).symm
      have hno810 := hno w8 w10 (hotherS w8 hw8W h89) (hotherS w10 hw10W h910.symm) h810
      have hno811 := hno w8 w11 (hotherS w8 hw8W h89) (hotherS w11 hw11W h911.symm) h811
      have hw9nbr := h81011_ind hSeq hno810 hno811
      exact u3_ind_b10_contradiction hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0 hYle5 (hS63_Y5le1 hS63)
        hxT0 hw10T0 hw11T0 hA8 hA9 hWeq h89 h810 h811 h910 h911 h1011 hSeq hno810 hno811 hw9nbr
    · rw [hu10] at hunS hotherS
      have hSeq : S6W = {w8, w9, w11} := (eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with hz' | hz' | hz' <;> rw [hz']; exact hotherS w8 hw8W h810; exact hotherS w9 hw9W h910; exact hotherS w11 hw11W h1011.symm)
        (by rw [card_insert_of_notMem (by simp [h89, h811]), card_pair h911, hS63])).symm
      obtain ⟨a, b, ha, hb, hab, he⟩ := h89u_edge (Or.inr hSeq)
      exact hno a b ha hb hab he
    · rw [hu11] at hunS hotherS
      have hSeq : S6W = {w8, w9, w10} := (eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with hz' | hz' | hz' <;> rw [hz']; exact hotherS w8 hw8W h811; exact hotherS w9 hw9W h911; exact hotherS w10 hw10W h1011)
        (by rw [card_insert_of_notMem (by simp [h89, h810]), card_pair h910, hS63])).symm
      obtain ⟨a, b, ha, hb, hab, he⟩ := h89u_edge (Or.inl hSeq)
      exact hno a b ha hb hab he
  by_cases hS62 : S6W.card ≤ 2
  · obtain ⟨hT12, hY52_np⟩ := h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
      T0 w8 w9 w10 w11 c1 c2 b1 b2 hxT0 hw10T0 hw11T0 hw8W hw9W hw10W hw11W h89 h810 h811 h910 h911 h1011 hc01 hc02 hc12 hA8 hA9 hb1 hb2
      hYle5 hY5_ind hY5le2 hS62
    exact u3_absorb_common hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0 hYle5 hY5_ind hY5le2
      hxT0 hw10T0 hw11T0 hA8 hA9 hWeq h89 h810 h811 h910 h911 h1011 hS6le3 hS63_Y5le1 hS63_edge hno_tri hT12 hY52_np
  · have hS63 : S6W.card = 3 := by have : S6W.card ≤ 3 := hS6le3; omega
    have hY5le1 := hS63_Y5le1 hS63
    exact u3_absorb_common hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0 hYle5 hY5_ind hY5le2
      hxT0 hw10T0 hw11T0 hA8 hA9 hWeq h89 h810 h811 h910 h911 h1011 hS6le3 hS63_Y5le1 hS63_edge hno_tri
      (fun _ y1 y2 _ hy1 hy2 hne _ _ => (hne (card_le_one.mp hY5le1 y1 hy1 y2 hy2)).elim)
      (fun _ y1 y2 _ _ _ _ hy1 hy2 hne => (hne (card_le_one.mp hY5le1 y1 hy1 y2 hy2)).elim)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1

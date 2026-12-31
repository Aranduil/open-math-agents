import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
/-! Reduction of P4.H3.R1.H3.R1.H1.R1.H4.R1.H3 (S7.card = 1, u0 = 2). -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Entry Assign Valid remaining
  rdeg phi ti ai ac tc pc used cblk csz balScore nb mem_nb nb_card pair2 mem_tc mem_pc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private State Snd State.mk State.m State.maxRd State.minU0 State.rYes State.rNo
  State.uYes State.uNo State.uLo State.rdLo State.rdHi State.aMask State.aNo State.aNbr
  State.aForb State.acCnt State.cap8 State.aEdges
  or6 or12 setRdLo setRdHi addAEdge checkStream checkStream_sound
  Snd.setRdLo_sound Snd.setRdHi_sound Snd.orRYes_sound Snd.orRNo_sound
  Snd.orUYes_sound Snd.orANo_sound Snd.orAForb_sound Snd.addAEdge_sound not_self_nb
  IsMatchIn IsForestOn absorb_one_block extend_maximal_matching forest_insert_deg_le1
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open private okFalse hok_false u0MinProp swap_recolor_alt card_bad_blocks_nb_le_one
  good_blocks_ge exists_vmap_1_7 exists_cmap_split mkBaseState snd_mkBaseState
  isMatchIn_empty isMatchIn_insert_edge pairDegree_sdiff_one pairDegree_sdiff_two mem_biUnion_id
  block_no_pair_edge block_no_assign_edge forest_of_card_le_four_no_tri_no_c4
  forest_of_subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open Finset

namespace E19K6H1_H4H3R1
open E19K6 E19K6H1 E19K6H1_H4R1

private def st_u2_Y5le1 : State :=
  let s := setRdHi (mkBaseState 2) 1 5
  (List.range 6).foldl (fun acc k => setRdHi acc (k + 2) 4) s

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

private def stANo (s : State) (a bits : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s) (State.rNo s)
    (State.uYes s) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (or6 (State.aNo s) a bits) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stAForb (s : State) (a b : Nat) : State :=
  State.mk (State.m s) (State.maxRd s) (State.minU0 s) (State.rYes s) (State.rNo s)
    (State.uYes s) (State.uNo s) (State.uLo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (or12 (State.aForb s) a b) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private def stAddBlock3 (s : State) (a b c col : Nat) : State :=
  let bit := 1 <<< col
  let s := stUYes (stANo s a bit) a bit
  let s := stUYes (stANo s b bit) b bit
  let s := stUYes (stANo s c bit) c bit
  let s := stAForb (stRNo s a b) a b
  let s := stAForb (stRNo s a c) a c
  stAForb (stRNo s b c) b c

private def stAddAEdge (s : State) (a b col : Nat) : State :=
  (addAEdge s a b col).getD s

private def stSetYBit (s : State) (bit : Nat) : State :=
  (List.range 7).foldl (fun acc k => stUYes acc (k + 1) bit) s

private lemma snd_stSetYBit {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {j : Fin 6}
    (hY : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → cmap j ∈ used c A (vmap k)) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stSetYBit s (1 <<< j.val)) := by
  have hb : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 →
      ∀ l : Fin 6, (1 <<< j.val).testBit l.val = true → cmap l ∈ used c A (vmap k) := by
    intro k hk1 hk7 l hl
    have hlj : l = j := by revert hl; fin_cases l <;> fin_cases j <;> decide
    subst hlj; exact hY k hk1 hk7
  have hs := Snd.orUYes_sound hs (a := 1) (bits := 1 <<< j.val) (hb 1 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 2) (bits := 1 <<< j.val) (hb 2 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 3) (bits := 1 <<< j.val) (hb 3 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 4) (bits := 1 <<< j.val) (hb 4 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 5) (bits := 1 <<< j.val) (hb 5 (by decide) (by decide))
  have hs := Snd.orUYes_sound hs (a := 6) (bits := 1 <<< j.val) (hb 6 (by decide) (by decide))
  exact Snd.orUYes_sound hs (a := 7) (bits := 1 <<< j.val) (hb 7 (by decide) (by decide))

private lemma snd_stAddBlock3 {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I} {A : Assign} (hA : Valid c A) {s : State}
    (hs : Snd hL hM hc maxRd minU0 m vmap cmap A s)
    {a b d : Fin 12} {j : Fin 6} {T : {b : B // b ∈ Triples M}}
    (hcT : c T = cmap j) (haT : vmap a ∈ T.1) (hbT : vmap b ∈ T.1) (hdT : vmap d ∈ T.1) :
    Snd hL hM hc maxRd minU0 m vmap cmap A (stAddBlock3 s a.val b.val d.val j.val) := by
  have hbit_u : ∀ v : Fin 12, vmap v ∈ T.1 →
      ∀ k : Fin 6, (1 <<< j.val).testBit k.val = true → cmap k ∈ used c A (vmap v) := by
    intro v hv k hk
    have hkj : k = j := by revert hk; fin_cases k <;> fin_cases j <;> decide
    subst hkj; exact mem_union_left _ (mem_tc.mpr ⟨T, hv, hcT⟩)
  have hbit_an : ∀ v : Fin 12, vmap v ∈ T.1 →
      ∀ k : Fin 6, (1 <<< j.val).testBit k.val = true → cmap k ∉ pc A (vmap v) := by
    intro v hv k hk hpc
    have hkj : k = j := by revert hk; fin_cases k <;> fin_cases j <;> decide
    subst hkj
    obtain ⟨p, hpA, hvp, hp2⟩ := mem_pc.mp hpc
    exact disjoint_left.mp ((hA.1 p hpA).2 T (hcT.trans hp2.symm)) hv hvp
  have hnoR : ∀ u v : Fin 12, vmap u ∈ T.1 → vmap v ∈ T.1 → ({vmap u, vmap v} : B) ∉ remaining M A :=
    fun u v hu hv he => block_no_pair_edge hL hM hu hv he
  have hnoA : ∀ u v : Fin 12, vmap u ∈ T.1 → vmap v ∈ T.1 → ({vmap u, vmap v} : B) ∉ A.image Prod.fst :=
    fun u v hu hv => block_no_assign_edge hL hM hA hu hv
  have hs := Snd.orANo_sound hs (a := a) (bits := 1 <<< j.val) (hbit_an a haT)
  have hs := Snd.orUYes_sound hs (a := a) (bits := 1 <<< j.val) (hbit_u a haT)
  have hs := Snd.orANo_sound hs (a := b) (bits := 1 <<< j.val) (hbit_an b hbT)
  have hs := Snd.orUYes_sound hs (a := b) (bits := 1 <<< j.val) (hbit_u b hbT)
  have hs := Snd.orANo_sound hs (a := d) (bits := 1 <<< j.val) (hbit_an d hdT)
  have hs := Snd.orUYes_sound hs (a := d) (bits := 1 <<< j.val) (hbit_u d hdT)
  have hs := Snd.orRNo_sound hs (a := a) (b := b) (hnoR a b haT hbT)
  have hs := Snd.orAForb_sound hs (a := a) (b := b) (hnoA a b haT hbT)
  have hs := Snd.orRNo_sound hs (a := a) (b := d) (hnoR a d haT hdT)
  have hs := Snd.orAForb_sound hs (a := a) (b := d) (hnoA a d haT hdT)
  have hs := Snd.orRNo_sound hs (a := b) (b := d) (hnoR b d hbT hdT)
  exact Snd.orAForb_sound hs (a := b) (b := d) (hnoA b d hbT hdT)

private lemma exists_cmap_u2_pair {U : Finset I} (hU : U.card = 2) {c4 c5 : I}
    (hc4 : c4 ∈ U) (hc5 : c5 ∈ U) (h45 : c4 ≠ c5) :
    ∃ cmap : Fin 6 ≃ I,
      cmap 4 = c4 ∧ cmap 5 = c5 ∧
      (∀ j : Fin 6, j.val < 4 → cmap j ∉ U) ∧
      (∀ j : Fin 6, 4 ≤ j.val → cmap j ∈ U) := by
  obtain ⟨cmap0, hF, hU0⟩ := exists_cmap_split hU (by omega)
  have h4U : cmap0 4 ∈ U := hU0 4 (by decide)
  have h5U : cmap0 5 ∈ U := hU0 5 (by decide)
  have hUeq : U = {c4, c5} := (eq_of_subset_of_card_le
    (fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by rw [card_pair h45, hU])).symm
  rw [hUeq] at h4U h5U
  simp only [mem_insert, mem_singleton] at h4U h5U
  rcases h4U with h4 | h4
  · rcases h5U with h5 | h5
    · exact ((show (4 : Fin 6) ≠ 5 by decide) (cmap0.injective (h4.trans h5.symm))).elim
    · exact ⟨cmap0, h4, h5, hF, hU0⟩
  · rcases h5U with h5 | h5
    · let cmap := (Equiv.swap (4 : Fin 6) 5).trans cmap0
      refine ⟨cmap, by simp [cmap, h5], by simp [cmap, h4], ?_, ?_⟩
      · intro j hj
        dsimp only [cmap, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
        exact hF j hj
      · intro j hj
        dsimp only [cmap, Equiv.trans_apply]
        have : j = 4 ∨ j = 5 := by
          have := j.isLt; have : j.val = 4 ∨ j.val = 5 := by omega
          rcases this with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)
        rcases this with rfl | rfl
        · simp [h5, hc4]
        · simp [h4, hc5]
    · exact ((show (4 : Fin 6) ≠ 5 by decide) (cmap0.injective (h4.trans h5.symm))).elim

private lemma exists_vmap_Y5_W {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7) (hu0min : u0MinProp M c A x0)
    (hu0 : (used c A x0).card = 2)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5le1 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1)
    {cmap : Fin 6 ≃ I}
    (hcF : ∀ j : Fin 6, j.val < 4 → cmap j ∉ used c A x0)
    (hcU : ∀ j : Fin 6, 4 ≤ j.val → cmap j ∈ used c A x0)
    {w8 w9 w10 w11 : V}
    (h8 : w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (h9 : w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (h10 : w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (h11 : w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (h89 : w8 ≠ w9) (h810 : w8 ≠ w10) (h811 : w8 ≠ w11)
    (h910 : w9 ≠ w10) (h911 : w9 ≠ w11) (h1011 : w10 ≠ w11) :
    ∃ vmap : Fin 12 ≃ V,
      vmap 0 = x0 ∧ vmap 8 = w8 ∧ vmap 9 = w9 ∧ vmap 10 = w10 ∧ vmap 11 = w11 ∧
      (∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ nb (remaining M A) x0) ∧
      Snd hL hM hc 7 3 1 vmap cmap A st_u2_Y5le1 := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  have h2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hxY : x0 ∉ Y := not_self_nb h2 x0
  have hY7 : Y.card = 7 := by rw [nb_card h2 x0]; exact hrx0
  have hY1 : ∃ y1 ∈ Y, ∀ y ∈ Y, y ≠ y1 → rdeg M A y ≤ 4 := by
    change (Y.filter fun y => rdeg M A y = 5).card ≤ 1 at hY5le1
    by_cases hne : (Y.filter fun y => rdeg M A y = 5).Nonempty
    · obtain ⟨y1, hy1⟩ := hne
      refine ⟨y1, (mem_filter.mp hy1).1, fun y hy hne1 => ?_⟩
      have h5 := hYle5 y hy
      by_contra! hgt
      have hy5 : rdeg M A y = 5 := by omega
      have : y = y1 := card_le_one.mp hY5le1 y (mem_filter.mpr ⟨hy, hy5⟩) y1 hy1
      exact hne1 this
    · obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < Y.card)
      refine ⟨y1, hy1, fun y hy _ => ?_⟩
      have h5 := hYle5 y hy
      by_contra! hgt
      exact hne ⟨y, mem_filter.mpr ⟨hy, by omega⟩⟩
  obtain ⟨y1, hy1Y, hy1_other⟩ := hY1
  have hY'6 : (Y.erase y1).card = 6 := by rw [card_erase_of_mem hy1Y, hY7]
  have hYeq : Nonempty (Fin 6 ≃ {v : V // v ∈ Y.erase y1}) := ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, hY'6, Fintype.card_fin])⟩
  obtain ⟨eY⟩ := hYeq
  let f : Fin 12 → V := fun i =>
    if h0 : i.val = 0 then x0
    else if h1 : i.val = 1 then y1
    else if h7 : i.val ≤ 7 then (eY ⟨i.val - 2, by omega⟩).val
    else if i.val = 8 then w8 else if i.val = 9 then w9 else if i.val = 10 then w10 else w11
  have hWmem : ∀ i : Fin 12, 8 ≤ i.val → f i ∈ W := fun i hi => by
    dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    split_ifs <;> assumption
  have hYmem : ∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 7 → f i ∈ Y := fun i hi1 hi7 => by
    dsimp only [f]; rw [dif_neg (by omega)]
    by_cases h1 : i.val = 1
    · rw [dif_pos h1]; exact hy1Y
    · rw [dif_neg h1, dif_pos hi7]; exact mem_of_mem_erase (eY _).2
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · have hfa : f a = x0 := by dsimp only [f]; exact dif_pos ha0
      by_cases hb7 : b.val ≤ 7
      · exact (hxY (hfa ▸ hab ▸ hYmem b (by omega) hb7)).elim
      · exact ((mem_sdiff.mp (hWmem b (by omega))).2 ((hfa ▸ hab) ▸ mem_insert_self _ _)).elim
    · have hfb : f b = x0 := by dsimp only [f]; exact dif_pos hb0
      by_cases ha7 : a.val ≤ 7
      · exact (hxY (hfb ▸ hab.symm ▸ hYmem a (by omega) ha7)).elim
      · exact ((mem_sdiff.mp (hWmem a (by omega))).2 ((hfb ▸ hab.symm) ▸ mem_insert_self _ _)).elim
    · by_cases ha7 : a.val ≤ 7 <;> by_cases hb7 : b.val ≤ 7
      · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
        · exact Fin.ext (by omega)
        · dsimp only [f] at hab
          rw [dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1, dif_pos hb7] at hab
          exact ((mem_erase.mp (eY ⟨b.val - 2, by omega⟩).2).1 hab.symm).elim
        · dsimp only [f] at hab
          rw [dif_neg ha0, dif_neg ha1, dif_pos ha7, dif_neg hb0, dif_pos hb1] at hab
          exact ((mem_erase.mp (eY ⟨a.val - 2, by omega⟩).2).1 hab).elim
        · dsimp only [f] at hab
          rw [dif_neg ha0, dif_neg ha1, dif_pos ha7, dif_neg hb0, dif_neg hb1, dif_pos hb7] at hab
          have h := congrArg Fin.val (eY.injective (Subtype.ext hab))
          dsimp only at h; exact Fin.ext (by omega)
      · exact ((mem_sdiff.mp (hWmem b (by omega))).2 (mem_insert_of_mem (hab ▸ hYmem a (by omega) ha7))).elim
      · exact ((mem_sdiff.mp (hWmem a (by omega))).2 (mem_insert_of_mem (hab.symm ▸ hYmem b (by omega) hb7))).elim
      · have ha8 : a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 := by
          have := a.isLt; have : a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        have hb8 : b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by
          have := b.isLt; have : b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        rcases ha8 with rfl | rfl | rfl | rfl <;> rcases hb8 with rfl | rfl | rfl | rfl
        all_goals (try rfl)
        all_goals (dsimp only [f] at hab; simp at hab)
        all_goals (
          first
            | exact (h89 hab).elim | exact (h89 hab.symm).elim
            | exact (h810 hab).elim | exact (h810 hab.symm).elim
            | exact (h811 hab).elim | exact (h811 hab.symm).elim
            | exact (h910 hab).elim | exact (h910 hab.symm).elim
            | exact (h911 hab).elim | exact (h911 hab.symm).elim
            | exact (h1011 hab).elim | exact (h1011 hab.symm).elim)
  let vmap := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)
  have hvY' : ∀ k : Fin 12, 1 ≤ k.val → k.val ≤ 7 → vmap k ∈ Y := fun k hk1 hk7 => hYmem k hk1 hk7
  have hv_le4 : ∀ k : Fin 12, 2 ≤ k.val → k.val ≤ 7 → rdeg M A (vmap k) ≤ 4 := fun k hk2 hk7 => by
    apply hy1_other (vmap k) (hvY' k (by omega) hk7)
    change f k ≠ y1; dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos hk7]
    exact (mem_erase.mp (eY _).2).1
  have hs := snd_mkBaseState hL hM hc hA hmin hle7_all hS7eq1 hrx0 hu0min hu0 (by omega)
    (by change f 0 = x0; simp [f]) hvY'
    (fun k hk8 hY' => (mem_sdiff.mp (hWmem k hk8)).2 (mem_insert_of_mem hY')) hcF hcU
  have hs := Snd.setRdHi_sound hs (a := 1) (val := 5) (hYle5 _ (hvY' 1 (by decide) (by decide)))
  have hs := Snd.setRdHi_sound hs (a := 2) (val := 4) (hv_le4 2 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 3) (val := 4) (hv_le4 3 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 4) (val := 4) (hv_le4 4 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 5) (val := 4) (hv_le4 5 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 6) (val := 4) (hv_le4 6 (by decide) (by decide))
  have hs := Snd.setRdHi_sound hs (a := 7) (val := 4) (hv_le4 7 (by decide) (by decide))
  exact ⟨vmap, by change f 0 = x0; simp [f], by change f 8 = w8; simp [f],
    by change f 9 = w9; simp [f], by change f 10 = w10; simp [f], by change f 11 = w11; simp [f], hvY', hs⟩

private lemma exists_good_T_avoiding {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {A : Assign} {R : Finset {b : B // b ∈ Triples M}} {Z : B}
    (hZ : ∀ w ∈ Z, rdeg M A w = 6)
    (hR_gt : Z.card < R.card) :
    ∃ T ∈ R, ∀ w ∈ Z, (T.1 ∩ nb (remaining M A) w).card ≤ 3 := by
  let bad := Z.biUnion fun w => R.filter fun T => 4 ≤ (T.1 ∩ nb (remaining M A) w).card
  have h2E : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hbad_le : bad.card ≤ Z.card := by
    calc bad.card ≤ ∑ w ∈ Z, (R.filter fun T => 4 ≤ (T.1 ∩ nb (remaining M A) w).card).card := card_biUnion_le
      _ ≤ ∑ _w ∈ Z, 1 := sum_le_sum fun w hw =>
          card_bad_blocks_nb_le_one hL hM R (E := remaining M A) (w := w) (by rw [nb_card h2E w]; exact hZ w hw)
      _ = Z.card := by simp
  have hpos : 0 < (R \ bad).card := by
    have := card_sdiff_add_card_inter R bad
    have h2 := card_le_card (inter_subset_right : R ∩ bad ⊆ bad)
    omega
  obtain ⟨T, hT⟩ := card_pos.mp hpos
  refine ⟨T, (mem_sdiff.mp hT).1, fun w hw => ?_⟩
  by_contra! hgt
  exact (mem_sdiff.mp hT).2 (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨(mem_sdiff.mp hT).1, hgt⟩⟩)

private lemma pick_yin_yout {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {A : Assign} {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5le1 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1)
    {T : {b : B // b ∈ Triples M}} (hTYne : (T.1 ∩ nb (remaining M A) x0).Nonempty) :
    ∃ y_in y_out : V,
      y_in ∈ T.1 ∧ y_in ∈ nb (remaining M A) x0 ∧
      y_out ∈ nb (remaining M A) x0 ∧ y_out ∉ T.1 ∧
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y = 5 → y = y_in ∨ y = y_out) := by
  let E := remaining M A
  let Y := nb E x0
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hT4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
  have hYout_ne : (Y \ T.1).Nonempty := card_pos.mp (by
    have h1 := card_le_card (inter_subset_left : T.1 ∩ Y ⊆ T.1)
    have h2' := card_sdiff_add_card_inter Y T.1
    rw [inter_comm] at h1; omega)
  change (Y.filter fun y => rdeg M A y = 5).card ≤ 1 at hY5le1
  by_cases h5 : (Y.filter fun y => rdeg M A y = 5).Nonempty
  · obtain ⟨y1, hy1⟩ := h5
    have hy1Y : y1 ∈ Y := (mem_filter.mp hy1).1
    have hy1_uniq : ∀ y ∈ Y, rdeg M A y = 5 → y = y1 := fun y hy hy5 =>
      card_le_one.mp hY5le1 y (mem_filter.mpr ⟨hy, hy5⟩) y1 hy1
    by_cases hy1T : y1 ∈ T.1
    · obtain ⟨y_out, hy_out⟩ := hYout_ne
      exact ⟨y1, y_out, hy1T, hy1Y, (mem_sdiff.mp hy_out).1, (mem_sdiff.mp hy_out).2,
        fun y hy hy5 => Or.inl (hy1_uniq y hy hy5)⟩
    · obtain ⟨y_in, hy_in⟩ := hTYne
      exact ⟨y_in, y1, (mem_inter.mp hy_in).1, (mem_inter.mp hy_in).2, hy1Y, hy1T,
        fun y hy hy5 => Or.inr (hy1_uniq y hy hy5)⟩
  · obtain ⟨y_in, hy_in⟩ := hTYne
    obtain ⟨y_out, hy_out⟩ := hYout_ne
    exact ⟨y_in, y_out, (mem_inter.mp hy_in).1, (mem_inter.mp hy_in).2,
      (mem_sdiff.mp hy_out).1, (mem_sdiff.mp hy_out).2,
      fun y hy hy5 => (h5 ⟨y, mem_filter.mpr ⟨hy, hy5⟩⟩).elim⟩

private lemma finish_absorb_u2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hle6_ne : ∀ v : V, v ≠ x0 → rdeg M A v ≤ 6)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    {T : {b : B // b ∈ Triples M}}
    (hcTF : c T ∉ used c A x0)
    (hTdisj : Disjoint T.1 (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w))
    {y_in y_out : V}
    (hy_inT : y_in ∈ T.1) (hy_inY : y_in ∈ nb (remaining M A) x0)
    (hy_outY : y_out ∈ nb (remaining M A) x0) (hy_out_notT : y_out ∉ T.1)
    (hY5_cov : ∀ y ∈ nb (remaining M A) x0, rdeg M A y = 5 → y = y_in ∨ y = y_out)
    {M0 : S} (hM0 : IsMatchIn (remaining M A) (univ \ T.1) M0)
    (hM0_x0 : ({x0, y_out} : B) ∈ M0)
    (hM0_S6 : ∀ w ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w), w ∈ M0.biUnion id)
    (hfor_all : ∀ M6 : S, IsMatchIn (remaining M A) (univ \ T.1) M6 → M0 ⊆ M6 →
      (∀ e ∈ remaining M A, e ⊆ univ \ T.1 → ¬ Disjoint e (M6.biUnion id)) →
      IsForestOn (remaining M A \ ({{x0, y_in}} ∪ M6))
        ((univ.filter fun v : V => PairDegree (remaining M A \ ({{x0, y_in}} ∪ M6)) v = 5) ∩
         ((univ : B) \ insert x0 (nb (remaining M A) x0)))) :
    False := by
  let E := remaining M A
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let S6W := W.filter fun w => 6 ≤ rdeg M A w
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  set i0 := c T
  have hT_blk : T ∈ cblk c i0 := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hx0_notT : x0 ∉ T.1 := fun hxT => hcTF (mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
  have hyin_ne_yout : y_in ≠ y_out := fun h => hy_out_notT (h ▸ hy_inT)
  let Mi0 : S := {{x0, y_in}}
  have hMi0 : IsMatchIn E univ Mi0 :=
    isMatchIn_insert_edge (isMatchIn_empty E univ) (mem_nb.mp hy_inY) (mem_univ _) (mem_univ _)
      (fun _ h => (notMem_empty _ h).elim)
  have hMi0_ok : ∀ e ∈ Mi0, ∀ v ∈ e, v ∈ T.1 ∨ i0 ∉ used c A v := fun e he v hv => by
    rw [mem_singleton.mp he] at hv
    rcases (show v = x0 ∨ v = y_in by simpa using hv) with rfl | rfl
    · exact Or.inr hcTF
    · exact Or.inl hy_inT
  obtain ⟨M6, hM0sub, hM6max⟩ := extend_maximal_matching E h2E (univ \ T.1) M0 hM0
  let E' := E \ (Mi0 ∪ M6)
  have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
  have hS6W_cov : ∀ w ∈ S6W, w ∈ M6.biUnion id := fun w hw => by
    obtain ⟨e, he, hwe⟩ := mem_biUnion_id.mp (hM0_S6 w hw)
    exact mem_biUnion_id.mpr ⟨e, hM0sub he, hwe⟩
  have hdeg_le5 : ∀ v : V, PairDegree E' v ≤ 5 := fun v => by
    by_cases hvx0 : v = x0
    · rw [hvx0]
      have hne_e : ({x0, y_in} : B) ≠ {x0, y_out} := fun h => by
        have : y_in ∈ ({x0, y_out} : B) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (show y_in = x0 ∨ y_in = y_out by simpa using this) with h' | h'
        · have : x0 ∈ Y := h' ▸ hy_inY
          exact not_self_nb h2E x0 this
        · exact hyin_ne_yout h'
      have h2' := pairDegree_sdiff_two (E := E) (F := Mi0 ∪ M6) (v := x0)
        (mem_nb.mp hy_inY) (mem_nb.mp hy_outY)
        (mem_union_left _ (mem_singleton_self _)) (mem_union_right _ (hM0sub hM0_x0))
        (mem_insert_self _ _) (mem_insert_self _ _) hne_e
      change PairDegree E' x0 + 2 ≤ rdeg M A x0 at h2'; omega
    · by_cases hvY : v ∈ Y
      · have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
        have h5 := hYle5 v hvY
        change PairDegree E' v ≤ rdeg M A v at hle; omega
      · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        by_cases hv6 : 6 ≤ rdeg M A v
        · have hvS : v ∈ S6W := mem_filter.mpr ⟨hvW, hv6⟩
          obtain ⟨e, heM6, hve⟩ := mem_biUnion_id.mp (hS6W_cov v hvS)
          have h1 := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (v := v)
            (hM6max.1.1 heM6) (mem_union_right _ heM6) hve
          have hle6 := hle6_ne v hvx0
          change PairDegree E' v + 1 ≤ rdeg M A v at h1; omega
        · have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
          change PairDegree E' v ≤ rdeg M A v at hle; omega
  let X5' := univ.filter fun v => PairDegree E' v = 5
  have hX5_sub : X5' ⊆ insert x0 W := fun v hv => by
    have hv5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
    by_cases hvx0 : v = x0
    · exact hvx0 ▸ mem_insert_self _ _
    · by_cases hvY : v ∈ Y
      · have h5 := hYle5 v hvY
        by_cases hveq5 : rdeg M A v = 5
        · rcases hY5_cov v hvY hveq5 with hveq | hveq
          · rw [hveq] at hv5 hveq5
            have h1 := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (v := y_in)
              (mem_nb.mp hy_inY) (mem_union_left _ (mem_singleton_self _)) (by simp)
            change PairDegree E' y_in + 1 ≤ rdeg M A y_in at h1; omega
          · rw [hveq] at hv5 hveq5
            have h1 := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (v := y_out)
              (mem_nb.mp hy_outY) (mem_union_right _ (hM0sub hM0_x0)) (by simp)
            change PairDegree E' y_out + 1 ≤ rdeg M A y_out at h1; omega
        · have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
          change PairDegree E' v ≤ rdeg M A v at hle; omega
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩)
  have hforW : IsForestOn E' (X5' ∩ W) := hfor_all M6 hM6max.1 hM0sub hM6max.2
  have hfor : IsForestOn E' X5' := by
    have hsub : X5' ⊆ insert x0 (X5' ∩ W) := fun v hv => by
      rcases mem_insert.mp (hX5_sub hv) with rfl | hvW
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hv, hvW⟩)
    refine forest_of_subset hsub (forest_insert_deg_le1 h2E' hforW ?_)
    have hemp : nb E' x0 ∩ (X5' ∩ W) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
      have hzE : ({x0, z} : B) ∈ E := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1
      exact (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hz).2).2).2 (mem_insert_of_mem (mem_nb.mpr hzE))
    rw [hemp]; simp
  exact absorb_one_block hM hc hA hT_blk hMi0 hMi0_ok hM6max.1 hdeg_le5 hfor

private lemma build_M0_from_T {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hle6_ne : ∀ v : V, v ≠ x0 → rdeg M A v ≤ 6)
    (hYle5 : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5)
    (hY5le1 : ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1)
    {S6W : B}
    (hS6W_sub : S6W ⊆ (univ : B) \ insert x0 (nb (remaining M A) x0))
    (hS6W_ge6 : ∀ w ∈ S6W, 6 ≤ rdeg M A w)
    {T : {b : B // b ∈ Triples M}}
    (hTYne : (T.1 ∩ nb (remaining M A) x0).Nonempty)
    (hx0_notT : x0 ∉ T.1)
    (hTdisj : Disjoint T.1 S6W)
    (hT_bad : ∀ w ∈ S6W, (T.1 ∩ nb (remaining M A) w).card ≤ 3)
    (hS6W_le3 : S6W.card ≤ 3)
    (hS6W_3 : S6W.card = 3 → ∃ a b d : V, a ∈ S6W ∧ b ∈ S6W ∧ d ∈ S6W ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ({a, b} : B) ∈ remaining M A ∧
      (({a, d} : B) ∉ remaining M A ∨ ({b, d} : B) ∉ remaining M A)) :
    ∃ y_in y_out : V, ∃ M0 : S,
      y_in ∈ T.1 ∧ y_in ∈ nb (remaining M A) x0 ∧
      y_out ∈ nb (remaining M A) x0 ∧ y_out ∉ T.1 ∧
      (∀ y ∈ nb (remaining M A) x0, rdeg M A y = 5 → y = y_in ∨ y = y_out) ∧
      IsMatchIn (remaining M A) (univ \ T.1) M0 ∧
      ({x0, y_out} : B) ∈ M0 ∧
      (∀ w ∈ S6W, w ∈ M0.biUnion id) ∧
      (S6W.card = 3 → ∃ e ∈ M0, e ⊆ S6W) := by
  let E := remaining M A
  let Y := nb E x0
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  obtain ⟨y_in, y_out, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov⟩ :=
    pick_yin_yout hL hM hrx0 hYle5 hY5le1 hTYne
  have hyout_nex0 : y_out ≠ x0 := fun h => by
    have : x0 ∈ Y := h ▸ hy_outY
    exact not_self_nb h2E x0 this
  let M0a : S := {{x0, y_out}}
  have hM0a : IsMatchIn E (univ \ T.1) M0a :=
    isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) (mem_nb.mp hy_outY)
      (mem_sdiff.mpr ⟨mem_univ _, hx0_notT⟩) (mem_sdiff.mpr ⟨mem_univ _, hy_out_notT⟩)
      (fun _ h => (notMem_empty _ h).elim)
  have hS_notx0 : ∀ w ∈ S6W, w ≠ x0 := fun w hw h => (mem_sdiff.mp (hS6W_sub hw)).2 (h ▸ mem_insert_self _ _)
  have hS_notY : ∀ w ∈ S6W, w ∉ Y := fun w hw h => (mem_sdiff.mp (hS6W_sub hw)).2 (mem_insert_of_mem h)
  have hS_notT : ∀ w ∈ S6W, w ∉ T.1 := fun w hw => disjoint_right.mp hTdisj hw
  have hS_nb_ge2 : ∀ w ∈ S6W, 2 ≤ (nb E w \ insert y_out T.1).card := fun w hw => by
    have hnb : (nb E w).card = rdeg M A w := nb_card h2E w
    have h6 := hS6W_ge6 w hw
    have hT3 : (T.1 ∩ nb E w).card ≤ 3 := hT_bad w hw
    have h1 := card_sdiff_add_card_inter (nb E w) (insert y_out T.1)
    have h2' : (nb E w ∩ insert y_out T.1).card ≤ (T.1 ∩ nb E w).card + 1 := by
      have hsub : nb E w ∩ insert y_out T.1 ⊆ insert y_out (T.1 ∩ nb E w) := fun z hz => by
        obtain ⟨hzn, hzi⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzi with rfl | hzT
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hzT, hzn⟩)
      exact (card_le_card hsub).trans (card_insert_le _ _)
    omega
  have hnb_nex0 : ∀ w ∈ S6W, ∀ z ∈ nb E w, z ≠ x0 := fun w hw z hz h =>
    hS_notY w hw (mem_nb.mpr (Finset.pair_comm w x0 ▸ (h ▸ mem_nb.mp hz)))
  by_cases hc0 : S6W.card = 0
  · refine ⟨y_in, y_out, M0a, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov, hM0a,
      mem_singleton_self _, fun w hw => by rw [card_eq_zero.mp hc0] at hw; exact (notMem_empty _ hw).elim,
      fun h => by omega⟩
  · by_cases hc1 : S6W.card = 1
    · obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hc1
      have hw1S : w1 ∈ S6W := hw1_eq ▸ mem_singleton_self w1
      obtain ⟨z1, hz1⟩ := card_pos.mp (by have := hS_nb_ge2 w1 hw1S; omega : 0 < (nb E w1 \ insert y_out T.1).card)
      have hz1_nb := (mem_sdiff.mp hz1).1
      have hz1_not := (mem_sdiff.mp hz1).2
      have hz1_ne_yout : z1 ≠ y_out := fun h => hz1_not (h ▸ mem_insert_self _ _)
      have hz1_notT : z1 ∉ T.1 := fun h => hz1_not (mem_insert_of_mem h)
      have hw1_ne_yout : w1 ≠ y_out := fun h => hS_notY w1 hw1S (h ▸ hy_outY)
      refine ⟨y_in, y_out, insert ({w1, z1} : B) M0a, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov,
        isMatchIn_insert_edge hM0a (mem_nb.mp hz1_nb)
          (mem_sdiff.mpr ⟨mem_univ _, hS_notT w1 hw1S⟩) (mem_sdiff.mpr ⟨mem_univ _, hz1_notT⟩)
          (fun f hf => by
            rw [mem_singleton.mp hf]
            exact ⟨by simp [hS_notx0 w1 hw1S, hw1_ne_yout], by simp [hnb_nex0 w1 hw1S z1 hz1_nb, hz1_ne_yout]⟩),
        mem_insert_of_mem (mem_singleton_self _),
        fun w hw => by
          have hw' : w = w1 := mem_singleton.mp (hw1_eq ▸ hw)
          rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, z1}, mem_insert_self _ _, mem_insert_self _ _⟩,
        fun h => by omega⟩
    · by_cases hc2 : S6W.card = 2
      · obtain ⟨w1, w2, h12, hS_eq⟩ := card_eq_two.mp hc2
        have hw1S : w1 ∈ S6W := hS_eq ▸ mem_insert_self _ _
        have hw2S : w2 ∈ S6W := hS_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hw1_ne_yout : w1 ≠ y_out := fun h => hS_notY w1 hw1S (h ▸ hy_outY)
        have hw2_ne_yout : w2 ≠ y_out := fun h => hS_notY w2 hw2S (h ▸ hy_outY)
        by_cases he12 : ({w1, w2} : B) ∈ E
        · refine ⟨y_in, y_out, insert ({w1, w2} : B) M0a, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov,
            isMatchIn_insert_edge hM0a he12
              (mem_sdiff.mpr ⟨mem_univ _, hS_notT w1 hw1S⟩) (mem_sdiff.mpr ⟨mem_univ _, hS_notT w2 hw2S⟩)
              (fun f hf => by
                rw [mem_singleton.mp hf]
                exact ⟨by simp [hS_notx0 w1 hw1S, hw1_ne_yout], by simp [hS_notx0 w2 hw2S, hw2_ne_yout]⟩),
            mem_insert_of_mem (mem_singleton_self _),
            fun w hw => by
              rw [hS_eq] at hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with hw' | hw'
              · rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, w2}, mem_insert_self _ _, mem_insert_self _ _⟩
              · rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, w2}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩,
            fun h => by omega⟩
        · obtain ⟨z1, hz1⟩ := card_pos.mp (by have := hS_nb_ge2 w1 hw1S; omega : 0 < (nb E w1 \ insert y_out T.1).card)
          have hz1_nb := (mem_sdiff.mp hz1).1
          have hz1_not := (mem_sdiff.mp hz1).2
          have hz1_ne_yout : z1 ≠ y_out := fun h => hz1_not (h ▸ mem_insert_self _ _)
          have hz1_notT : z1 ∉ T.1 := fun h => hz1_not (mem_insert_of_mem h)
          have hz1_ne_w1 : z1 ≠ w1 := fun h => not_self_nb h2E w1 (h ▸ hz1_nb)
          have hz1_ne_w2 : z1 ≠ w2 := fun h => he12 (h ▸ mem_nb.mp hz1_nb)
          have hpos2 : 0 < ((nb E w2 \ insert y_out T.1).erase z1).card := by
            have := hS_nb_ge2 w2 hw2S
            have h1 := card_erase_le (s := nb E w2 \ insert y_out T.1) (a := z1)
            by_cases hm : z1 ∈ nb E w2 \ insert y_out T.1
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨z2, hz2⟩ := card_pos.mp hpos2
          have hz2_ne_z1 : z2 ≠ z1 := (mem_erase.mp hz2).1
          have hz2_nb := (mem_sdiff.mp (mem_erase.mp hz2).2).1
          have hz2_not := (mem_sdiff.mp (mem_erase.mp hz2).2).2
          have hz2_ne_yout : z2 ≠ y_out := fun h => hz2_not (h ▸ mem_insert_self _ _)
          have hz2_notT : z2 ∉ T.1 := fun h => hz2_not (mem_insert_of_mem h)
          have hz2_ne_w1 : z2 ≠ w1 := fun h => he12 (Finset.pair_comm w2 w1 ▸ (h ▸ mem_nb.mp hz2_nb))
          let M0b : S := insert ({w1, z1} : B) M0a
          have hM0b : IsMatchIn E (univ \ T.1) M0b :=
            isMatchIn_insert_edge hM0a (mem_nb.mp hz1_nb)
              (mem_sdiff.mpr ⟨mem_univ _, hS_notT w1 hw1S⟩) (mem_sdiff.mpr ⟨mem_univ _, hz1_notT⟩)
              (fun f hf => by
                rw [mem_singleton.mp hf]
                exact ⟨by simp [hS_notx0 w1 hw1S, hw1_ne_yout], by simp [hnb_nex0 w1 hw1S z1 hz1_nb, hz1_ne_yout]⟩)
          refine ⟨y_in, y_out, insert ({w2, z2} : B) M0b, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov,
            isMatchIn_insert_edge hM0b (mem_nb.mp hz2_nb)
              (mem_sdiff.mpr ⟨mem_univ _, hS_notT w2 hw2S⟩) (mem_sdiff.mpr ⟨mem_univ _, hz2_notT⟩)
              (fun f hf => by
                rcases mem_insert.mp hf with rfl | hf'
                · exact ⟨by simp [h12.symm, hz1_ne_w2.symm], by simp [hz2_ne_w1, hz2_ne_z1]⟩
                · rw [mem_singleton.mp hf']
                  exact ⟨by simp [hS_notx0 w2 hw2S, hw2_ne_yout], by simp [hnb_nex0 w2 hw2S z2 hz2_nb, hz2_ne_yout]⟩),
            mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            fun w hw => by
              rw [hS_eq] at hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with hw' | hw'
              · rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, z1}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
              · rw [hw']; exact mem_biUnion_id.mpr ⟨{w2, z2}, mem_insert_self _ _, mem_insert_self _ _⟩,
            fun h => by omega⟩
      · have hc3 : S6W.card = 3 := by omega
        obtain ⟨a, b, d, haS, hbS, hdS, hab, had, hbd, habE, hnot_both⟩ := hS6W_3 hc3
        have hS_eq : S6W = {a, b, d} := (eq_of_subset_of_card_le
          (fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd, hc3])).symm
        have ha_ne_yout : a ≠ y_out := fun h => hS_notY a haS (h ▸ hy_outY)
        have hb_ne_yout : b ≠ y_out := fun h => hS_notY b hbS (h ▸ hy_outY)
        have hd_ne_yout : d ≠ y_out := fun h => hS_notY d hdS (h ▸ hy_outY)
        have hpos_d : 0 < (nb E d \ (insert y_out T.1 ∪ {a, b})).card := by
          have hsub : nb E d \ (insert y_out T.1 ∪ {a, b}) = (nb E d \ insert y_out T.1) \ {a, b} := by
            ext z; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
          rw [hsub]
          have hge2 := hS_nb_ge2 d hdS
          have hnot_mem : a ∉ nb E d \ insert y_out T.1 ∨ b ∉ nb E d \ insert y_out T.1 := by
            rcases hnot_both with hna | hnb
            · exact Or.inl fun h => hna (Finset.pair_comm d a ▸ mem_nb.mp (mem_sdiff.mp h).1)
            · exact Or.inr fun h => hnb (Finset.pair_comm d b ▸ mem_nb.mp (mem_sdiff.mp h).1)
          have hinter_le1 : ((nb E d \ insert y_out T.1) ∩ {a, b}).card ≤ 1 := by
            rcases hnot_mem with hna | hnb
            · have hsub1 : (nb E d \ insert y_out T.1) ∩ {a, b} ⊆ {b} := fun z hz => by
                obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
                rcases (show z = a ∨ z = b by simpa using hz2) with rfl | rfl
                · exact (hna hz1).elim
                · exact mem_singleton_self _
              exact (card_le_card hsub1).trans (by simp)
            · have hsub1 : (nb E d \ insert y_out T.1) ∩ {a, b} ⊆ {a} := fun z hz => by
                obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
                rcases (show z = a ∨ z = b by simpa using hz2) with rfl | rfl
                · exact mem_singleton_self _
                · exact (hnb hz1).elim
              exact (card_le_card hsub1).trans (by simp)
          have hsd := card_sdiff_add_card_inter (nb E d \ insert y_out T.1) {a, b}
          omega
        obtain ⟨zd, hzd⟩ := card_pos.mp hpos_d
        have hzd_nb := (mem_sdiff.mp hzd).1
        have hzd_not := (mem_sdiff.mp hzd).2
        have hzd_ne_yout : zd ≠ y_out := fun h => hzd_not (mem_union_left _ (h ▸ mem_insert_self _ _))
        have hzd_notT : zd ∉ T.1 := fun h => hzd_not (mem_union_left _ (mem_insert_of_mem h))
        have hzd_ne_a : zd ≠ a := fun h => hzd_not (mem_union_right _ (h ▸ mem_insert_self _ _))
        have hzd_ne_b : zd ≠ b := fun h => hzd_not (mem_union_right _ (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        let M0b : S := insert ({a, b} : B) M0a
        have hM0b : IsMatchIn E (univ \ T.1) M0b :=
          isMatchIn_insert_edge hM0a habE
            (mem_sdiff.mpr ⟨mem_univ _, hS_notT a haS⟩) (mem_sdiff.mpr ⟨mem_univ _, hS_notT b hbS⟩)
            (fun f hf => by
              rw [mem_singleton.mp hf]
              exact ⟨by simp [hS_notx0 a haS, ha_ne_yout], by simp [hS_notx0 b hbS, hb_ne_yout]⟩)
        refine ⟨y_in, y_out, insert ({d, zd} : B) M0b, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov,
          isMatchIn_insert_edge hM0b (mem_nb.mp hzd_nb)
            (mem_sdiff.mpr ⟨mem_univ _, hS_notT d hdS⟩) (mem_sdiff.mpr ⟨mem_univ _, hzd_notT⟩)
            (fun f hf => by
              rcases mem_insert.mp hf with rfl | hf'
              · exact ⟨by simp [had.symm, hbd.symm], by simp [hzd_ne_a, hzd_ne_b]⟩
              · rw [mem_singleton.mp hf']
                exact ⟨by simp [hS_notx0 d hdS, hd_ne_yout], by simp [hnb_nex0 d hdS zd hzd_nb, hzd_ne_yout]⟩),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
          fun w hw => by
            rw [hS_eq] at hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw' | hw' | hw'
            · rw [hw']; exact mem_biUnion_id.mpr ⟨{a, b}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
            · rw [hw']; exact mem_biUnion_id.mpr ⟨{a, b}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem (mem_singleton_self _)⟩
            · rw [hw']; exact mem_biUnion_id.mpr ⟨{d, zd}, mem_insert_self _ _, mem_insert_self _ _⟩,
          fun _ => ⟨{a, b}, mem_insert_of_mem (mem_insert_self _ _), fun z hz => by
            rcases (show z = a ∨ z = b by simpa using hz) with rfl | rfl <;> assumption⟩⟩


private lemma c4_of_nonedge {E : S} {u1 u2 u3 u4 a b d e : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) (h34 : u3 ≠ u4)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hsub : ({a, b, d, e} : B) ⊆ {u1, u2, u3, u4})
    (habE : ({a, b} : B) ∈ E) (hbdE : ({b, d} : B) ∈ E) (hdeE : ({d, e} : B) ∈ E) (heaE : ({e, a} : B) ∈ E)
    (hno12 : ({u1, u2} : B) ∉ E) :
    (({u1, u3} : B) ∈ E ∧ ({u3, u2} : B) ∈ E ∧ ({u2, u4} : B) ∈ E ∧ ({u4, u1} : B) ∈ E) ∧
    ((({u3, u4} : B) = {a, d}) ∨ (({u3, u4} : B) = {b, e})) := by
  have heq : ({a, b, d, e} : B) = {u1, u2, u3, u4} := eq_of_subset_of_card_le hsub (by
    rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]), card_pair h34,
        card_insert_of_notMem (by simp [hab, had, hae]), card_insert_of_notMem (by simp [hbd, hbe]), card_pair hde])
  have hmem : ∀ z : V, z ∈ ({u1, u2, u3, u4} : B) → z = a ∨ z = b ∨ z = d ∨ z = e := fun z hz => by
    rw [← heq] at hz; simpa only [mem_insert, mem_singleton] using hz
  have hbaE : ({b, a} : B) ∈ E := Finset.pair_comm a b ▸ habE
  have hdbE : ({d, b} : B) ∈ E := Finset.pair_comm b d ▸ hbdE
  have hedE : ({e, d} : B) ∈ E := Finset.pair_comm d e ▸ hdeE
  have haeE : ({a, e} : B) ∈ E := Finset.pair_comm e a ▸ heaE
  have hdiag : ({u1, u2} : B) = {a, d} ∨ ({u1, u2} : B) = {b, e} := by
    rcases hmem u1 (by simp) with h1 | h1 | h1 | h1 <;> rcases hmem u2 (by simp) with h2 | h2 | h2 | h2
    all_goals rw [h1, h2] at h12 hno12 ⊢
    · exact (h12 rfl).elim
    · exact (hno12 habE).elim
    · exact Or.inl rfl
    · exact (hno12 haeE).elim
    · exact (hno12 hbaE).elim
    · exact (h12 rfl).elim
    · exact (hno12 hbdE).elim
    · exact Or.inr rfl
    · exact Or.inl (Finset.pair_comm d a)
    · exact (hno12 hdbE).elim
    · exact (h12 rfl).elim
    · exact (hno12 hdeE).elim
    · exact (hno12 heaE).elim
    · exact Or.inr (Finset.pair_comm e b)
    · exact (hno12 hedE).elim
    · exact (h12 rfl).elim
  have hrem : ∀ p q r s : V, ({u1, u2} : B) = {p, q} →
      (∀ z : V, z ∈ ({a, b, d, e} : B) ↔ z = p ∨ z = q ∨ z = r ∨ z = s) →
      r ≠ p → r ≠ q → s ≠ p → s ≠ q → ({u3, u4} : B) = {r, s} := by
    intro p q r s hpq hset hrp hrq hsp hsq
    have hs1 : ({u1, u2, u3, u4} : B) \ {u1, u2} = {u3, u4} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hn⟩
        · exact (hn (Or.inl rfl)).elim
        · exact (hn (Or.inr rfl)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (h | h); exact h13 h.symm; exact h23 h.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (h | h); exact h14 h.symm; exact h24 h.symm⟩
    have hs2 : ({a, b, d, e} : B) \ {p, q} = {r, s} := by
      ext z; simp only [mem_sdiff, hset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hn⟩
        · exact (hn (Or.inl rfl)).elim
        · exact (hn (Or.inr rfl)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (h | h); exact hrp h; exact hrq h⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (h | h); exact hsp h; exact hsq h⟩
    rw [← hs1, ← heq, hpq, hs2]
  have hpair_eq : ∀ x y p q : V, x ≠ y → ({x, y} : B) = {p, q} → (x = p ∧ y = q) ∨ (x = q ∧ y = p) := fun x y p q hxy h => by
    have hx : x ∈ ({p, q} : B) := h ▸ mem_insert_self _ _
    have hy : y ∈ ({p, q} : B) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases (show x = p ∨ x = q by simpa using hx) with hxp | hxq <;>
      rcases (show y = p ∨ y = q by simpa using hy) with hyp | hyq
    · exact (hxy (hxp.trans hyp.symm)).elim
    · exact Or.inl ⟨hxp, hyq⟩
    · exact Or.inr ⟨hxq, hyp⟩
    · exact (hxy (hxq.trans hyq.symm)).elim
  rcases hdiag with h12ad | h12be
  · have h34be : ({u3, u4} : B) = {b, e} := hrem a d b e h12ad
      (fun z => by simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
      hab.symm hbd hae.symm hde.symm
    refine ⟨?_, Or.inr h34be⟩
    rcases hpair_eq u1 u2 a d h12 h12ad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hpair_eq u3 u4 b e h34 h34be with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨habE, hbdE, hdeE, heaE⟩
    · exact ⟨haeE, hedE, hdbE, hbaE⟩
    · exact ⟨hdbE, hbaE, haeE, hedE⟩
    · exact ⟨hdeE, heaE, habE, hbdE⟩
  · have h34ad : ({u3, u4} : B) = {a, d} := hrem b e a d h12be
      (fun z => by simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
      hab hae hbd.symm hde
    refine ⟨?_, Or.inl h34ad⟩
    rcases hpair_eq u1 u2 b e h12 h12be with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hpair_eq u3 u4 a d h34 h34ad with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨hbaE, haeE, hedE, hdbE⟩
    · exact ⟨hbdE, hdeE, heaE, habE⟩
    · exact ⟨heaE, habE, hbdE, hdeE⟩
    · exact ⟨hedE, hdbE, hbaE, haeE⟩

end E19K6H1_H4H3R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
open E19K6 E19K6H1 E19K6H1_H4R1 E19K6H1_H4H3R1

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
    ∀ x0 : V, rdeg M A x0 = 7 → u0MinProp M c A x0 →
    (used c A x0).card = 2 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1 →
    (pc A x0).card = 1 →
    ∀ (c4 : I) (w8 w9 w10 w11 : V) (T5 : {b : B // b ∈ Triples M}),
      (({x0, w8} : B), c4) ∈ A → x0 ∈ T5.1 → c T5 ≠ c4 →
      w9 ∈ T5.1 → w10 ∈ T5.1 →
      w8 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w9 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w10 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w11 ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      w8 ≠ w9 → w8 ≠ w10 → w8 ≠ w11 → w9 ≠ w10 → w9 ≠ w11 → w10 ≠ w11 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3 ∧
      (∀ a b d : V,
        a ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
        b ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
        d ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
        a ≠ b → a ≠ d → b ≠ d →
        ({a, b} : B) ∈ remaining M A ∨ ({a, d} : B) ∈ remaining M A ∨ ({b, d} : B) ∈ remaining M A) ∧
      (5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → 5 ≤ rdeg M A w10 → 5 ≤ rdeg M A w11 →
        ({w8, w9} : B) ∈ remaining M A → ({w9, w11} : B) ∈ remaining M A →
        ({w11, w10} : B) ∈ remaining M A → ({w10, w8} : B) ∈ remaining M A →
        ({w8, w11} : B) ∉ remaining M A → False) ∧
      (∀ u : V, (u = w9 ∨ u = w10) →
        (6 ≤ rdeg M A w8 ∨ 6 ≤ rdeg M A w11) →
        5 ≤ rdeg M A w8 → 5 ≤ rdeg M A u → 5 ≤ rdeg M A w11 →
        ({w8, u} : B) ∈ remaining M A → ({w8, w11} : B) ∈ remaining M A →
        ({u, w11} : B) ∈ remaining M A → False)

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
    ∀ x0 : V, rdeg M A x0 = 7 → u0MinProp M c A x0 →
    (used c A x0).card = 2 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1 →
    (pc A x0).card = 2 →
    (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3 ∧
    (∀ a b d : V,
      a ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
      b ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
      d ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
      a ≠ b → a ≠ d → b ≠ d →
      ({a, b} : B) ∈ remaining M A ∨ ({a, d} : B) ∈ remaining M A ∨ ({b, d} : B) ∈ remaining M A) ∧
    (∀ a b d : V,
      a ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      b ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      d ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      a ≠ b → a ≠ d → b ≠ d →
      5 ≤ rdeg M A a → 5 ≤ rdeg M A b → 5 ≤ rdeg M A d →
      ({a, b} : B) ∈ remaining M A → ({a, d} : B) ∈ remaining M A →
      ({b, d} : B) ∈ remaining M A → False) ∧
    (∀ a b d e : V,
      a ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      b ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      d ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      e ∈ (univ : B) \ insert x0 (nb (remaining M A) x0) →
      a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      5 ≤ rdeg M A a → 5 ≤ rdeg M A b → 5 ≤ rdeg M A d → 5 ≤ rdeg M A e →
      ({a, b} : B) ∈ remaining M A → ({b, d} : B) ∈ remaining M A →
      ({d, e} : B) ∈ remaining M A → ({e, a} : B) ∈ remaining M A →
      ({a, d} : B) ∉ remaining M A → ({b, e} : B) ∉ remaining M A → False)

set_option maxHeartbeats 600000 in

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ x0 : V, rdeg M A x0 = 7 → u0MinProp M c A x0 →
    (used c A x0).card = 2 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) ∧
    ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ x0 : V, rdeg M A x0 = 7 → u0MinProp M c A x0 →
    (used c A x0).card = 2 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    ((nb (remaining M A) x0).filter fun y => rdeg M A y = 5).card ≤ 1 →
    (pc A x0).card = 0 →
    ∀ (T4 T5 : {b : B // b ∈ Triples M}), x0 ∈ T4.1 → x0 ∈ T5.1 → c T4 ≠ c T5 →
    ∀ w8 w9 w10 w11 : V,
      w8 ∈ T4.1 → w9 ∈ T4.1 → w10 ∈ T5.1 → w11 ∈ T5.1 →
      w8 ≠ x0 → w9 ≠ x0 → w10 ≠ x0 → w11 ≠ x0 → w8 ≠ w9 → w10 ≠ w11 →
      (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 3 ∧
      ∀ a b d : V,
        a ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
        b ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
        d ∈ ((univ : B) \ insert x0 (nb (remaining M A) x0)).filter (fun w => 6 ≤ rdeg M A w) →
        a ≠ b → a ≠ d → b ≠ d →
        ({a, b} : B) ∈ remaining M A ∨ ({a, d} : B) ∈ remaining M A ∨ ({b, d} : B) ∈ remaining M A

def H3 : Prop := H3_prop

def H4 : Prop := H4_prop

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
  obtain ⟨hYle5, hY5le1⟩ := h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
  let E := remaining M A
  let F := (univ : Finset I) \ used c A x0
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let S6W := W.filter fun w => 6 ≤ rdeg M A w
  let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hxY : x0 ∉ Y := not_self_nb h2E x0
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hW4 : W.card = 4 := by
    have hc' := card_sdiff_add_card_eq_card (subset_univ (insert x0 Y))
    rw [card_insert_of_notMem hxY, hY7, card_univ, Fintype.card_fin] at hc'
    change W.card + (7 + 1) = 12 at hc'; omega
  have hle7 : ∀ v, rdeg M A v ≤ 7 := hle7_all A hA (le_refl _)
  have hle6_ne : ∀ v, v ≠ x0 → rdeg M A v ≤ 6 := fun v hv => by
    by_contra! hgt
    have hv7 : rdeg M A v = 7 := by have := hle7 v; omega
    have h2' : 2 ≤ (univ.filter fun u : V => rdeg M A u = 7).card :=
      (card_pair hv).symm ▸ card_le_card (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hv7⟩
        · exact mem_filter.mpr ⟨mem_univ _, hrx0⟩)
    omega
  have hFc : F.card = 4 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x0))
    simp only [card_univ, Fintype.card_fin] at this
    change F.card + (used c A x0).card = 6 at this; omega
  have hRg_ge := good_blocks_ge hL hM hc hA hmin hrx0 hYle5
  change F.card * 7 ≤ 4 * R_good.card + 5 * S6W.card at hRg_ge
  have hdisj_tp : Disjoint (tc c x0) (pc A x0) := disjoint_left.mpr fun i hti hpi => by
    obtain ⟨T, hxT, rfl⟩ := mem_tc.mp hti
    obtain ⟨p, hpA, hxp, hp2⟩ := mem_pc.mp hpi
    exact disjoint_left.mp ((hA.1 p hpA).2 T hp2.symm) hxT hxp
  have hsum_tp : (tc c x0).card + (pc A x0).card = 2 := by
    have := card_union_of_disjoint hdisj_tp
    change (used c A x0).card = (tc c x0).card + (pc A x0).card at this; omega
  have hblk_sub_W : ∀ T : {b : B // b ∈ Triples M}, x0 ∈ T.1 → T.1.erase x0 ⊆ W := fun T hxT z hz => by
    have hzx0 := (mem_erase.mp hz).1
    have hzT := (mem_erase.mp hz).2
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => by
      rcases mem_insert.mp h with rfl | hzY
      · exact hzx0 rfl
      · exact block_no_pair_edge hL hM hxT hzT (mem_nb.mp hzY)⟩
  have hblk_erase_ge2 : ∀ T : {b : B // b ∈ Triples M}, x0 ∈ T.1 → 2 ≤ (T.1.erase x0).card := fun T hxT => by
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    rw [card_erase_of_mem hxT]; omega
  by_cases hpc0 : (pc A x0).card = 0
  · -- ac = 0: two blocks T4, T5 through x0 partitioning W
    have htc2 : (tc c x0).card = 2 := by omega
    obtain ⟨i4, i5, h45, htc_eq⟩ := card_eq_two.mp htc2
    obtain ⟨T4, hxT4, hcT4⟩ := mem_tc.mp (htc_eq ▸ mem_insert_self i4 {i5})
    obtain ⟨T5, hxT5, hcT5⟩ := mem_tc.mp (htc_eq ▸ mem_insert_of_mem (mem_singleton_self i5))
    have hc45 : c T4 ≠ c T5 := by rw [hcT4, hcT5]; exact h45
    have hT45_ne : T4.1 ≠ T5.1 := fun h => hc45 (congrArg c (Subtype.ext h))
    have hT45_disj : Disjoint (T4.1.erase x0) (T5.1.erase x0) := disjoint_left.mpr fun z hz4 hz5 => by
      have hsub : ({x0, z} : B) ⊆ T4.1 ∩ T5.1 := fun u hu => by
        rcases (show u = x0 ∨ u = z by simpa using hu) with rfl | rfl
        · exact mem_inter.mpr ⟨hxT4, hxT5⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hz4).2, (mem_erase.mp hz5).2⟩
      have hle1 := QuadFrame.linear hL T4.1 (QuadCore.subset hM (mem_filter.mp T4.2).1) T5.1
        (QuadCore.subset hM (mem_filter.mp T5.2).1) hT45_ne
      have hge2 : 2 ≤ (T4.1 ∩ T5.1).card := by
        rw [← card_pair (mem_erase.mp hz4).1.symm]; exact card_le_card hsub
      omega
    have hT4e_2 : (T4.1.erase x0).card = 2 := by
      have h4 := hblk_erase_ge2 T4 hxT4; have h5 := hblk_erase_ge2 T5 hxT5
      have hu : (T4.1.erase x0 ∪ T5.1.erase x0).card ≤ W.card :=
        card_le_card (union_subset (hblk_sub_W T4 hxT4) (hblk_sub_W T5 hxT5))
      rw [card_union_of_disjoint hT45_disj, hW4] at hu; omega
    have hT5e_2 : (T5.1.erase x0).card = 2 := by
      have h4 := hblk_erase_ge2 T4 hxT4; have h5 := hblk_erase_ge2 T5 hxT5
      have hu : (T4.1.erase x0 ∪ T5.1.erase x0).card ≤ W.card :=
        card_le_card (union_subset (hblk_sub_W T4 hxT4) (hblk_sub_W T5 hxT5))
      rw [card_union_of_disjoint hT45_disj, hW4] at hu; omega
    obtain ⟨w8, w9, h89, hT4_eq⟩ := card_eq_two.mp hT4e_2
    obtain ⟨w10, w11, h1011, hT5_eq⟩ := card_eq_two.mp hT5e_2
    have hw8e : w8 ∈ T4.1.erase x0 := hT4_eq ▸ mem_insert_self _ _
    have hw9e : w9 ∈ T4.1.erase x0 := hT4_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hw10e : w10 ∈ T5.1.erase x0 := hT5_eq ▸ mem_insert_self _ _
    have hw11e : w11 ∈ T5.1.erase x0 := hT5_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hWeq : W = {w8, w9, w10, w11} := by
      have hu : T4.1.erase x0 ∪ T5.1.erase x0 = W := eq_of_subset_of_card_le
        (union_subset (hblk_sub_W T4 hxT4) (hblk_sub_W T5 hxT5))
        (by rw [card_union_of_disjoint hT45_disj, hT4e_2, hT5e_2, hW4])
      rw [← hu, hT4_eq, hT5_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    have h810 : w8 ≠ w10 := fun h => disjoint_left.mp hT45_disj hw8e (h ▸ hw10e)
    have h811 : w8 ≠ w11 := fun h => disjoint_left.mp hT45_disj hw8e (h ▸ hw11e)
    have h910 : w9 ≠ w10 := fun h => disjoint_left.mp hT45_disj hw9e (h ▸ hw10e)
    have h911 : w9 ≠ w11 := fun h => disjoint_left.mp hT45_disj hw9e (h ▸ hw11e)
    have hno89 : ({w8, w9} : B) ∉ E := fun h => block_no_pair_edge hL hM (mem_erase.mp hw8e).2 (mem_erase.mp hw9e).2 h
    have hno1011 : ({w10, w11} : B) ∉ E := fun h => block_no_pair_edge hL hM (mem_erase.mp hw10e).2 (mem_erase.mp hw11e).2 h
    have hnotriW : ∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, a ≠ b → a ≠ d → b ≠ d →
        ({a, b} : B) ∈ E → ({a, d} : B) ∈ E → ({b, d} : B) ∈ E → False := by
      intro a ha b hb d hd hab had hbd habE hadE hbdE
      have hpairE : ∀ x y : V, x ∈ ({a, b, d} : B) → y ∈ ({a, b, d} : B) → x ≠ y → ({x, y} : B) ∈ E := fun x y hx hy hxy => by
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact habE
        · exact hadE
        · rw [Finset.pair_comm]; exact habE
        · exact (hxy rfl).elim
        · exact hbdE
        · rw [Finset.pair_comm]; exact hadE
        · rw [Finset.pair_comm]; exact hbdE
        · exact (hxy rfl).elim
      have hsub : ({a, b, d} : B) ⊆ W := fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, b, d} : B).card = 3 := by rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd]
      have hnot89 : ¬ (w8 ∈ ({a, b, d} : B) ∧ w9 ∈ ({a, b, d} : B)) := fun ⟨h1, h2⟩ => hno89 (hpairE w8 w9 h1 h2 h89)
      have hnot1011 : ¬ (w10 ∈ ({a, b, d} : B) ∧ w11 ∈ ({a, b, d} : B)) := fun ⟨h1, h2⟩ => hno1011 (hpairE w10 w11 h1 h2 h1011)
      have hle2 : ({a, b, d} : B).card ≤ 2 := by
        have h1 : (({a, b, d} : B) ∩ {w8, w9}).card ≤ 1 := by
          by_contra! hgt
          have hsub89 : ({w8, w9} : B) ⊆ ({a, b, d} : B) ∩ {w8, w9} := (eq_of_subset_of_card_le inter_subset_right (by rw [card_pair h89]; omega)).symm.subset
          exact hnot89 ⟨(mem_inter.mp (hsub89 (by simp))).1, (mem_inter.mp (hsub89 (by simp))).1⟩
        have h2 : (({a, b, d} : B) ∩ {w10, w11}).card ≤ 1 := by
          by_contra! hgt
          have hsub1011 : ({w10, w11} : B) ⊆ ({a, b, d} : B) ∩ {w10, w11} := (eq_of_subset_of_card_le inter_subset_right (by rw [card_pair h1011]; omega)).symm.subset
          exact hnot1011 ⟨(mem_inter.mp (hsub1011 (by simp))).1, (mem_inter.mp (hsub1011 (by simp))).1⟩
        have hu : ({a, b, d} : B) ⊆ (({a, b, d} : B) ∩ {w8, w9}) ∪ (({a, b, d} : B) ∩ {w10, w11}) := fun z hz => by
          have hzW := hsub hz; rw [hWeq] at hzW; simp only [mem_insert, mem_singleton] at hzW
          rcases hzW with rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_inter.mpr ⟨hz, by simp⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hz, by simp⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hz, by simp⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hz, by simp⟩)
        exact (card_le_card hu).trans ((card_union_le _ _).trans (by omega))
      omega
    obtain ⟨hS6W_le3, hS6W_noind3⟩ := h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1
      x0 hrx0 hu0min hu0 hYle5 hY5le1 hpc0 T4 T5 hxT4 hxT5 hc45 w8 w9 w10 w11
      (mem_erase.mp hw8e).2 (mem_erase.mp hw9e).2 (mem_erase.mp hw10e).2 (mem_erase.mp hw11e).2
      (mem_erase.mp hw8e).1 (mem_erase.mp hw9e).1 (mem_erase.mp hw10e).1 (mem_erase.mp hw11e).1 h89 h1011
    change S6W.card ≤ 3 at hS6W_le3
    have hRg_gt : S6W.card < R_good.card := by omega
    obtain ⟨T, hT, hT_bad⟩ := exists_good_T_avoiding hL hM
      (fun w hw => le_antisymm (hle6_ne w (fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ mem_insert_self _ _))) (mem_filter.mp hw).2) hRg_gt
    obtain ⟨hcTF, hTYne, hTdisj⟩ := (mem_filter.mp hT).2
    have hx0_notT : x0 ∉ T.1 := fun hxT => (mem_sdiff.mp hcTF).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
    have hT_no89 : ¬ (w8 ∈ T.1 ∧ w9 ∈ T.1) := fun ⟨h8T, h9T⟩ => by
      have hne : T.1 ≠ T4.1 := fun h => (mem_sdiff.mp hcTF).2 (mem_union_left _ (mem_tc.mpr ⟨T4, hxT4, by rw [← Subtype.ext h]⟩))
      have hle1 := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) T4.1 (QuadCore.subset hM (mem_filter.mp T4.2).1) hne
      have hge2 : 2 ≤ (T.1 ∩ T4.1).card := by
        rw [← card_pair h89]
        exact card_le_card (fun z hz => by
          rcases (show z = w8 ∨ z = w9 by simpa using hz) with rfl | rfl
          · exact mem_inter.mpr ⟨h8T, (mem_erase.mp hw8e).2⟩
          · exact mem_inter.mpr ⟨h9T, (mem_erase.mp hw9e).2⟩)
      omega
    have hT_no1011 : ¬ (w10 ∈ T.1 ∧ w11 ∈ T.1) := fun ⟨h10T, h11T⟩ => by
      have hne : T.1 ≠ T5.1 := fun h => (mem_sdiff.mp hcTF).2 (mem_union_left _ (mem_tc.mpr ⟨T5, hxT5, by rw [← Subtype.ext h]⟩))
      have hle1 := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) T5.1 (QuadCore.subset hM (mem_filter.mp T5.2).1) hne
      have hge2 : 2 ≤ (T.1 ∩ T5.1).card := by
        rw [← card_pair h1011]
        exact card_le_card (fun z hz => by
          rcases (show z = w10 ∨ z = w11 by simpa using hz) with rfl | rfl
          · exact mem_inter.mpr ⟨h10T, (mem_erase.mp hw10e).2⟩
          · exact mem_inter.mpr ⟨h11T, (mem_erase.mp hw11e).2⟩)
      omega
    have hC4_edge_kill : ({w8, w10} : B) ∈ E → ({w10, w9} : B) ∈ E → ({w9, w11} : B) ∈ E → ({w11, w8} : B) ∈ E →
        ∀ M6 : S, ∀ y_in : V, (∃ e ∈ M6, e = {w8, w10} ∨ e = {w10, w9} ∨ e = {w9, w11} ∨ e = {w11, w8}) →
        IsForestOn (E \ ({{x0, y_in}} ∪ M6))
          ((univ.filter fun v => PairDegree (E \ ({{x0, y_in}} ∪ M6)) v = 5) ∩ W) := by
      intro _ _ _ _ M6 y_in ⟨e0, he0M6, he0_eq⟩
      let E' := E \ ({{x0, y_in}} ∪ M6)
      have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
      refine forest_of_card_le_four_no_tri_no_c4 h2E' ((card_le_card inter_subset_right).trans (le_of_eq hW4)) ?_ ?_
      · intro a ha b hb d hd hab had hbd habE hadE hbdE
        exact hnotriW a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 d (mem_inter.mp hd).2 hab had hbd
          (mem_sdiff.mp habE).1 (mem_sdiff.mp hadE).1 (mem_sdiff.mp hbdE).1
      · intro a ha b hb d hd e he hab had hae hbd hbe hde habE hbdE hdeE heaE _ _
        have hnotE' : e0 ∉ E' := fun h => (mem_sdiff.mp h).2 (mem_union_right _ he0M6)
        have hsub : ({a, b, d, e} : B) ⊆ {w8, w9, w10, w11} := fun z hz => by
          rw [← hWeq]; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (mem_inter.mp ha).2
          · exact (mem_inter.mp hb).2
          · exact (mem_inter.mp hd).2
          · exact (mem_inter.mp he).2
        have ⟨⟨h1, h2, h3, h4⟩, _⟩ := c4_of_nonedge h89 h810 h811 h910 h911 h1011 hab had hae hbd hbe hde hsub
          habE hbdE hdeE heaE (fun h => hno89 (mem_sdiff.mp h).1)
        rcases he0_eq with rfl | rfl | rfl | rfl
        · exact hnotE' h1
        · exact hnotE' h2
        · exact hnotE' h3
        · exact hnotE' h4
    by_cases hC4 : ({w8, w10} : B) ∈ E ∧ ({w10, w9} : B) ∈ E ∧ ({w9, w11} : B) ∈ E ∧ ({w11, w8} : B) ∈ E
    · obtain ⟨he810, he109, he911, he118⟩ := hC4
      by_cases hS0 : S6W.card = 0
      · obtain ⟨y_in, y_out, M0, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov, hM0, hM0_x0, hM0_S6, _⟩ :=
          build_M0_from_T hL hM hc hA hrx0 hle6_ne hYle5 hY5le1 (filter_subset _ _)
            (fun w hw => (mem_filter.mp hw).2) hTYne hx0_notT hTdisj hT_bad hS6W_le3 (fun h => by change S6W.card = 3 at h; omega)
        refine finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
          hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 hM0_x0 hM0_S6 (fun M6 hM6 _ hM6max => ?_)
        let E' := E \ ({{x0, y_in}} ∪ M6)
        have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
        refine forest_of_card_le_four_no_tri_no_c4 h2E' ((card_le_card inter_subset_right).trans (le_of_eq hW4)) ?_ ?_
        · intro a ha b hb d hd hab had hbd habE hadE hbdE
          exact hnotriW a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 d (mem_inter.mp hd).2 hab had hbd
            (mem_sdiff.mp habE).1 (mem_sdiff.mp hadE).1 (mem_sdiff.mp hbdE).1
        · intro a ha b hb d hd e he hab had hae hbd hbe hde _ _ _ _ _ _
          have hsubW : W ⊆ (univ.filter fun v => PairDegree E' v = 5) := by
            have heq' : ({a, b, d, e} : B) = W := eq_of_subset_of_card_le
              (fun z hz => by
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact (mem_inter.mp ha).2
                · exact (mem_inter.mp hb).2
                · exact (mem_inter.mp hd).2
                · exact (mem_inter.mp he).2)
              (by rw [card_insert_of_notMem (by simp [hab, had, hae]), card_insert_of_notMem (by simp [hbd, hbe]),
                      card_pair hde, hW4])
            intro z hz; rw [← heq'] at hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (mem_inter.mp ha).1
            · exact (mem_inter.mp hb).1
            · exact (mem_inter.mp hd).1
            · exact (mem_inter.mp he).1
          have hpair_T : ({w8, w10} : B) ⊆ univ \ T.1 ∨ ({w9, w11} : B) ⊆ univ \ T.1 := by
            by_cases h8T : w8 ∈ T.1
            · right; intro z hz; rcases (show z = w9 ∨ z = w11 by simpa using hz) with rfl | rfl
              · exact mem_sdiff.mpr ⟨mem_univ _, fun h9T => hT_no89 ⟨h8T, h9T⟩⟩
              · exact mem_sdiff.mpr ⟨mem_univ _, fun h11T => block_no_pair_edge hL hM h11T h8T he118⟩
            · by_cases h10T : w10 ∈ T.1
              · right; intro z hz; rcases (show z = w9 ∨ z = w11 by simpa using hz) with rfl | rfl
                · exact mem_sdiff.mpr ⟨mem_univ _, fun h9T => block_no_pair_edge hL hM h10T h9T he109⟩
                · exact mem_sdiff.mpr ⟨mem_univ _, fun h11T => hT_no1011 ⟨h10T, h11T⟩⟩
              · left; intro z hz; rcases (show z = w8 ∨ z = w10 by simpa using hz) with rfl | rfl
                · exact mem_sdiff.mpr ⟨mem_univ _, h8T⟩
                · exact mem_sdiff.mpr ⟨mem_univ _, h10T⟩
          have hcov_bad : ∀ u ∈ W, u ∈ M6.biUnion id → False := fun u hu huM => by
            obtain ⟨f, hfM6, huf⟩ := mem_biUnion_id.mp huM
            have h1 := pairDegree_sdiff_one (E := E) (F := {{x0, y_in}} ∪ M6) (v := u)
              (hM6.1 hfM6) (mem_union_right _ hfM6) huf
            have h5 : PairDegree E' u = 5 := (mem_filter.mp (hsubW hu)).2
            have hnot6 : ¬ 6 ≤ rdeg M A u := fun h6 => by
              have : u ∈ S6W := mem_filter.mpr ⟨hu, h6⟩
              rw [card_eq_zero.mp hS0] at this; exact notMem_empty _ this
            change PairDegree E' u + 1 ≤ rdeg M A u at h1; omega
          rcases hpair_T with hsub | hsub
          · have hnd := hM6max {w8, w10} he810 hsub
            rw [not_disjoint_iff] at hnd; obtain ⟨u, hu1, hu2⟩ := hnd
            rcases (show u = w8 ∨ u = w10 by simpa using hu1) with hu | hu
            · exact hcov_bad w8 (hWeq ▸ by simp) (hu ▸ hu2)
            · exact hcov_bad w10 (hWeq ▸ by simp) (hu ▸ hu2)
          · have hnd := hM6max {w9, w11} he911 hsub
            rw [not_disjoint_iff] at hnd; obtain ⟨u, hu1, hu2⟩ := hnd
            rcases (show u = w9 ∨ u = w11 by simpa using hu1) with hu | hu
            · exact hcov_bad w9 (hWeq ▸ by simp) (hu ▸ hu2)
            · exact hcov_bad w11 (hWeq ▸ by simp) (hu ▸ hu2)
      · by_cases hS3 : S6W.card = 3
        · obtain ⟨y_in, y_out, M0, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov, hM0, hM0_x0, hM0_S6, hM0_eW⟩ :=
            build_M0_from_T hL hM hc hA hrx0 hle6_ne hYle5 hY5le1 (filter_subset _ _)
              (fun w hw => (mem_filter.mp hw).2) hTYne hx0_notT hTdisj hT_bad hS6W_le3
              (fun hc3 => by
                obtain ⟨a, b, d, hab, had, hbd, hSeq⟩ := card_eq_three.mp hc3
                have haS : a ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
                have hbS : b ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
                have hdS : d ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
                rcases hS6W_noind3 a b d haS hbS hdS hab had hbd with habE | hadE | hbdE
                · refine ⟨a, b, d, haS, hbS, hdS, hab, had, hbd, habE, ?_⟩
                  by_contra! hboth
                  exact hnotriW a (mem_filter.mp haS).1 b (mem_filter.mp hbS).1 d (mem_filter.mp hdS).1
                    hab had hbd habE hboth.1 hboth.2
                · refine ⟨a, d, b, haS, hdS, hbS, had, hab, hbd.symm, hadE, ?_⟩
                  by_contra! hboth
                  exact hnotriW a (mem_filter.mp haS).1 d (mem_filter.mp hdS).1 b (mem_filter.mp hbS).1
                    had hab hbd.symm hadE hboth.1 hboth.2
                · refine ⟨b, d, a, hbS, hdS, haS, hbd, hab.symm, had.symm, hbdE, ?_⟩
                  by_contra! hboth
                  exact hnotriW b (mem_filter.mp hbS).1 d (mem_filter.mp hdS).1 a (mem_filter.mp haS).1
                    hbd hab.symm had.symm hbdE hboth.1 hboth.2)
          obtain ⟨e0, he0M0, he0sub⟩ := hM0_eW hS3
          have he0E : e0 ∈ E := hM0.1 he0M0
          have he0_eq : e0 = {w8, w10} ∨ e0 = {w10, w9} ∨ e0 = {w9, w11} ∨ e0 = {w11, w8} := by
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (h2E e0 he0E)
            have huW : u ∈ W := (mem_filter.mp (he0sub (mem_insert_self _ _))).1
            have hvW : v ∈ W := (mem_filter.mp (he0sub (mem_insert_of_mem (mem_singleton_self _)))).1
            rw [hWeq] at huW hvW; simp only [mem_insert, mem_singleton] at huW hvW
            rcases huW with rfl | rfl | rfl | rfl <;> rcases hvW with rfl | rfl | rfl | rfl
            · exact (huv rfl).elim
            · exact (hno89 he0E).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))
            · exact (hno89 (by rw [Finset.pair_comm]; exact he0E)).elim
            · exact (huv rfl).elim
            · exact Or.inr (Or.inl (Finset.pair_comm _ _))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl (Finset.pair_comm _ _)
            · exact Or.inr (Or.inl rfl)
            · exact (huv rfl).elim
            · exact (hno1011 he0E).elim
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
            · exact (hno1011 (by rw [Finset.pair_comm]; exact he0E)).elim
            · exact (huv rfl).elim
          exact finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
            hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 hM0_x0 hM0_S6
            (fun M6 _ hM0sub _ => hC4_edge_kill he810 he109 he911 he118 M6 y_in ⟨e0, hM0sub he0M0, he0_eq⟩)
        · -- |S6W| ∈ {1, 2} and W is C4: pick an edge {w1, u} of C4 with w1 ∈ S6W, u ∉ T.1!
          obtain ⟨y_in, y_out, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov⟩ :=
            pick_yin_yout hL hM hrx0 hYle5 hY5le1 hTYne
          let M0a : S := {{x0, y_out}}
          have hM0a : IsMatchIn E (univ \ T.1) M0a :=
            isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) (mem_nb.mp hy_outY)
              (mem_sdiff.mpr ⟨mem_univ _, hx0_notT⟩) (mem_sdiff.mpr ⟨mem_univ _, hy_out_notT⟩)
              (fun _ h => (notMem_empty _ h).elim)
          have hS_notx0 : ∀ w ∈ S6W, w ≠ x0 := fun w hw h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ mem_insert_self _ _)
          have hS_notY : ∀ w ∈ S6W, w ∉ Y := fun w hw h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_insert_of_mem h)
          have hS_notT : ∀ w ∈ S6W, w ∉ T.1 := fun w hw => disjoint_right.mp hTdisj hw
          have hW_nbr_out : ∀ w ∈ W, ∃ u ∈ W, u ∉ T.1 ∧ ({w, u} : B) ∈ E ∧
              (({w, u} : B) = {w8, w10} ∨ ({w, u} : B) = {w10, w9} ∨ ({w, u} : B) = {w9, w11} ∨ ({w, u} : B) = {w11, w8}) := by
            intro w hw; rw [hWeq] at hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw' | hw' | hw' | hw' <;> rw [hw']
            · by_cases h10T : w10 ∈ T.1
              · exact ⟨w11, hWeq ▸ by simp, fun h11T => hT_no1011 ⟨h10T, h11T⟩, Finset.pair_comm w11 w8 ▸ he118,
                  Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))⟩
              · exact ⟨w10, hWeq ▸ by simp, h10T, he810, Or.inl rfl⟩
            · by_cases h10T : w10 ∈ T.1
              · exact ⟨w11, hWeq ▸ by simp, fun h11T => hT_no1011 ⟨h10T, h11T⟩, he911, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨w10, hWeq ▸ by simp, h10T, Finset.pair_comm w10 w9 ▸ he109, Or.inr (Or.inl (Finset.pair_comm _ _))⟩
            · by_cases h8T : w8 ∈ T.1
              · exact ⟨w9, hWeq ▸ by simp, fun h9T => hT_no89 ⟨h8T, h9T⟩, he109, Or.inr (Or.inl rfl)⟩
              · exact ⟨w8, hWeq ▸ by simp, h8T, Finset.pair_comm w8 w10 ▸ he810, Or.inl (Finset.pair_comm _ _)⟩
            · by_cases h8T : w8 ∈ T.1
              · exact ⟨w9, hWeq ▸ by simp, fun h9T => hT_no89 ⟨h8T, h9T⟩, Finset.pair_comm w9 w11 ▸ he911, Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))⟩
              · exact ⟨w8, hWeq ▸ by simp, h8T, he118, Or.inr (Or.inr (Or.inr rfl))⟩
          by_cases hS1 : S6W.card = 1
          · obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hS1
            have hw1S : w1 ∈ S6W := hw1_eq ▸ mem_singleton_self w1
            obtain ⟨u, huW, hu_notT, hewu, hewu_eq⟩ := hW_nbr_out w1 (mem_filter.mp hw1S).1
            have hu_nex0 : u ≠ x0 := fun h => (mem_sdiff.mp huW).2 (h ▸ mem_insert_self _ _)
            have hu_ne_yout : u ≠ y_out := fun h => (mem_sdiff.mp huW).2 (mem_insert_of_mem (h ▸ hy_outY))
            have hw1_ne_yout : w1 ≠ y_out := fun h => hS_notY w1 hw1S (h ▸ hy_outY)
            let M0 : S := insert ({w1, u} : B) M0a
            have hM0 : IsMatchIn E (univ \ T.1) M0 :=
              isMatchIn_insert_edge hM0a hewu
                (mem_sdiff.mpr ⟨mem_univ _, hS_notT w1 hw1S⟩) (mem_sdiff.mpr ⟨mem_univ _, hu_notT⟩)
                (fun f hf => by
                  rw [mem_singleton.mp hf]
                  exact ⟨by simp [hS_notx0 w1 hw1S, hw1_ne_yout], by simp [hu_nex0, hu_ne_yout]⟩)
            exact finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
              hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 (mem_insert_of_mem (mem_singleton_self _))
              (fun w hw => by
                change w ∈ S6W at hw
                have hw' : w = w1 := mem_singleton.mp (hw1_eq ▸ hw)
                rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, u}, mem_insert_self _ _, mem_insert_self _ _⟩)
              (fun M6 _ hM0sub _ => hC4_edge_kill he810 he109 he911 he118 M6 y_in ⟨{w1, u}, hM0sub (mem_insert_self _ _), hewu_eq⟩)
          · have hS2 : S6W.card = 2 := by omega
            obtain ⟨w1, w2, h12, hS_eq⟩ := card_eq_two.mp hS2
            have hw1S : w1 ∈ S6W := hS_eq ▸ mem_insert_self _ _
            have hw2S : w2 ∈ S6W := hS_eq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hw1_ne_yout : w1 ≠ y_out := fun h => hS_notY w1 hw1S (h ▸ hy_outY)
            have hw2_ne_yout : w2 ≠ y_out := fun h => hS_notY w2 hw2S (h ▸ hy_outY)
            by_cases he12 : ({w1, w2} : B) ∈ E
            · have he12_eq : ({w1, w2} : B) = {w8, w10} ∨ ({w1, w2} : B) = {w10, w9} ∨ ({w1, w2} : B) = {w9, w11} ∨ ({w1, w2} : B) = {w11, w8} := by
                have h1W := (mem_filter.mp hw1S).1; have h2W := (mem_filter.mp hw2S).1
                rw [hWeq] at h1W h2W; simp only [mem_insert, mem_singleton] at h1W h2W
                rcases h1W with rfl | rfl | rfl | rfl <;> rcases h2W with rfl | rfl | rfl | rfl
                · exact (h12 rfl).elim
                · exact (hno89 he12).elim
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))
                · exact (hno89 (by rw [Finset.pair_comm]; exact he12)).elim
                · exact (h12 rfl).elim
                · exact Or.inr (Or.inl (Finset.pair_comm _ _))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inl (Finset.pair_comm _ _)
                · exact Or.inr (Or.inl rfl)
                · exact (h12 rfl).elim
                · exact (hno1011 he12).elim
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
                · exact (hno1011 (by rw [Finset.pair_comm]; exact he12)).elim
                · exact (h12 rfl).elim
              let M0 : S := insert ({w1, w2} : B) M0a
              have hM0 : IsMatchIn E (univ \ T.1) M0 :=
                isMatchIn_insert_edge hM0a he12
                  (mem_sdiff.mpr ⟨mem_univ _, hS_notT w1 hw1S⟩) (mem_sdiff.mpr ⟨mem_univ _, hS_notT w2 hw2S⟩)
                  (fun f hf => by
                    rw [mem_singleton.mp hf]
                    exact ⟨by simp [hS_notx0 w1 hw1S, hw1_ne_yout], by simp [hS_notx0 w2 hw2S, hw2_ne_yout]⟩)
              exact finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
                hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 (mem_insert_of_mem (mem_singleton_self _))
                (fun w hw => by
                  change w ∈ S6W at hw; rw [hS_eq] at hw; simp only [mem_insert, mem_singleton] at hw
                  rcases hw with hw' | hw'
                  · rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, w2}, mem_insert_self _ _, mem_insert_self _ _⟩
                  · rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, w2}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩)
                (fun M6 _ hM0sub _ => hC4_edge_kill he810 he109 he911 he118 M6 y_in ⟨{w1, w2}, hM0sub (mem_insert_self _ _), he12_eq⟩)
            · obtain ⟨u, huW, hu_notT, hewu, hewu_eq⟩ := hW_nbr_out w1 (mem_filter.mp hw1S).1
              have hu_ne_w1 : u ≠ w1 := fun h => not_self_nb h2E u (mem_nb.mpr (h ▸ hewu))
              have hu_ne_w2 : u ≠ w2 := fun h => he12 (h ▸ hewu)
              have hu_nex0 : u ≠ x0 := fun h => (mem_sdiff.mp huW).2 (h ▸ mem_insert_self _ _)
              have hu_ne_yout : u ≠ y_out := fun h => (mem_sdiff.mp huW).2 (mem_insert_of_mem (h ▸ hy_outY))
              have hge2 : 2 ≤ (nb E w2 \ insert y_out T.1).card := by
                have hnb : (nb E w2).card = rdeg M A w2 := nb_card h2E w2
                have h6 := (mem_filter.mp hw2S).2
                have hT3 : (T.1 ∩ nb E w2).card ≤ 3 := hT_bad w2 hw2S
                have h1 := card_sdiff_add_card_inter (nb E w2) (insert y_out T.1)
                have h2' : (nb E w2 ∩ insert y_out T.1).card ≤ (T.1 ∩ nb E w2).card + 1 := by
                  have hsub : nb E w2 ∩ insert y_out T.1 ⊆ insert y_out (T.1 ∩ nb E w2) := fun z hz => by
                    obtain ⟨hzn, hzi⟩ := mem_inter.mp hz
                    rcases mem_insert.mp hzi with rfl | hzT
                    · exact mem_insert_self _ _
                    · exact mem_insert_of_mem (mem_inter.mpr ⟨hzT, hzn⟩)
                  exact (card_le_card hsub).trans (card_insert_le _ _)
                omega
              have hpos2 : 0 < ((nb E w2 \ insert y_out T.1).erase u).card := by
                by_cases hm : u ∈ nb E w2 \ insert y_out T.1
                · rw [card_erase_of_mem hm]; omega
                · rw [erase_eq_of_notMem hm]; omega
              obtain ⟨z2, hz2⟩ := card_pos.mp hpos2
              have hz2_ne_u : z2 ≠ u := (mem_erase.mp hz2).1
              have hz2_nb := (mem_sdiff.mp (mem_erase.mp hz2).2).1
              have hz2_not := (mem_sdiff.mp (mem_erase.mp hz2).2).2
              have hz2_ne_yout : z2 ≠ y_out := fun h => hz2_not (h ▸ mem_insert_self _ _)
              have hz2_notT : z2 ∉ T.1 := fun h => hz2_not (mem_insert_of_mem h)
              have hz2_ne_w1 : z2 ≠ w1 := fun h => he12 (Finset.pair_comm w2 w1 ▸ (h ▸ mem_nb.mp hz2_nb))
              have hz2_nex0 : z2 ≠ x0 := fun h => hS_notY w2 hw2S (mem_nb.mpr (Finset.pair_comm w2 x0 ▸ (h ▸ mem_nb.mp hz2_nb)))
              let M0b : S := insert ({w1, u} : B) M0a
              have hM0b : IsMatchIn E (univ \ T.1) M0b :=
                isMatchIn_insert_edge hM0a hewu
                  (mem_sdiff.mpr ⟨mem_univ _, hS_notT w1 hw1S⟩) (mem_sdiff.mpr ⟨mem_univ _, hu_notT⟩)
                  (fun f hf => by
                    rw [mem_singleton.mp hf]
                    exact ⟨by simp [hS_notx0 w1 hw1S, hw1_ne_yout], by simp [hu_nex0, hu_ne_yout]⟩)
              let M0 : S := insert ({w2, z2} : B) M0b
              have hM0 : IsMatchIn E (univ \ T.1) M0 :=
                isMatchIn_insert_edge hM0b (mem_nb.mp hz2_nb)
                  (mem_sdiff.mpr ⟨mem_univ _, hS_notT w2 hw2S⟩) (mem_sdiff.mpr ⟨mem_univ _, hz2_notT⟩)
                  (fun f hf => by
                    rcases mem_insert.mp hf with rfl | hf'
                    · exact ⟨by simp [h12.symm, hu_ne_w2.symm], by simp [hz2_ne_w1, hz2_ne_u]⟩
                    · rw [mem_singleton.mp hf']
                      exact ⟨by simp [hS_notx0 w2 hw2S, hw2_ne_yout], by simp [hz2_nex0, hz2_ne_yout]⟩)
              exact finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
                hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                (fun w hw => by
                  change w ∈ S6W at hw; rw [hS_eq] at hw; simp only [mem_insert, mem_singleton] at hw
                  rcases hw with hw' | hw'
                  · rw [hw']; exact mem_biUnion_id.mpr ⟨{w1, u}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
                  · rw [hw']; exact mem_biUnion_id.mpr ⟨{w2, z2}, mem_insert_self _ _, mem_insert_self _ _⟩)
                (fun M6 _ hM0sub _ => hC4_edge_kill he810 he109 he911 he118 M6 y_in ⟨{w1, u}, hM0sub (mem_insert_of_mem (mem_insert_self _ _)), hewu_eq⟩)
    · -- W is NOT the C4, so E[W] has no triangle and no C4!
      obtain ⟨y_in, y_out, M0, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov, hM0, hM0_x0, hM0_S6, _⟩ :=
        build_M0_from_T hL hM hc hA hrx0 hle6_ne hYle5 hY5le1 (filter_subset _ _)
          (fun w hw => (mem_filter.mp hw).2) hTYne hx0_notT hTdisj hT_bad hS6W_le3
          (fun hc3 => by
            obtain ⟨a, b, d, hab, had, hbd, hSeq⟩ := card_eq_three.mp hc3
            have haS : a ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
            have hbS : b ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
            have hdS : d ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
            rcases hS6W_noind3 a b d haS hbS hdS hab had hbd with habE | hadE | hbdE
            · refine ⟨a, b, d, haS, hbS, hdS, hab, had, hbd, habE, ?_⟩
              by_contra! hboth
              exact hnotriW a (mem_filter.mp haS).1 b (mem_filter.mp hbS).1 d (mem_filter.mp hdS).1
                hab had hbd habE hboth.1 hboth.2
            · refine ⟨a, d, b, haS, hdS, hbS, had, hab, hbd.symm, hadE, ?_⟩
              by_contra! hboth
              exact hnotriW a (mem_filter.mp haS).1 d (mem_filter.mp hdS).1 b (mem_filter.mp hbS).1
                had hab hbd.symm hadE hboth.1 hboth.2
            · refine ⟨b, d, a, hbS, hdS, haS, hbd, hab.symm, had.symm, hbdE, ?_⟩
              by_contra! hboth
              exact hnotriW b (mem_filter.mp hbS).1 d (mem_filter.mp hdS).1 a (mem_filter.mp haS).1
                hbd hab.symm had.symm hbdE hboth.1 hboth.2)
      refine finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
        hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 hM0_x0 hM0_S6 (fun M6 _ _ _ => ?_)
      let E' := E \ ({{x0, y_in}} ∪ M6)
      have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
      refine forest_of_card_le_four_no_tri_no_c4 h2E' ((card_le_card inter_subset_right).trans (le_of_eq hW4)) ?_ ?_
      · intro a ha b hb d hd hab had hbd habE hadE hbdE
        exact hnotriW a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 d (mem_inter.mp hd).2 hab had hbd
          (mem_sdiff.mp habE).1 (mem_sdiff.mp hadE).1 (mem_sdiff.mp hbdE).1
      · intro a ha b hb d hd e he hab had hae hbd hbe hde habE hbdE hdeE heaE _ _
        have hsub : ({a, b, d, e} : B) ⊆ {w8, w9, w10, w11} := fun z hz => by
          rw [← hWeq]; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (mem_inter.mp ha).2
          · exact (mem_inter.mp hb).2
          · exact (mem_inter.mp hd).2
          · exact (mem_inter.mp he).2
        have ⟨h4e, _⟩ := c4_of_nonedge h89 h810 h811 h910 h911 h1011 hab had hae hbd hbe hde hsub
          (mem_sdiff.mp habE).1 (mem_sdiff.mp hbdE).1 (mem_sdiff.mp hdeE).1 (mem_sdiff.mp heaE).1 hno89
        exact hC4 h4e
  · by_cases hpc1 : (pc A x0).card = 1
    · -- ac = 1: one A-edge ({x0, w8}, c4) and one block T5 with {x0, w9, w10} ⊆ T5.1
      have htc1 : (tc c x0).card = 1 := by omega
      obtain ⟨c4, hpc_eq⟩ := card_eq_one.mp hpc1
      obtain ⟨c5, htc_eq⟩ := card_eq_one.mp htc1
      obtain ⟨p4, hp4A, hxp4, hp4c⟩ := mem_pc.mp (hpc_eq ▸ mem_singleton_self c4)
      obtain ⟨T5, hxT5, hcT5⟩ := mem_tc.mp (htc_eq ▸ mem_singleton_self c5)
      have hc54 : c T5 ≠ c4 := fun h => disjoint_left.mp hdisj_tp
        (htc_eq ▸ mem_singleton_self c5) (hpc_eq ▸ (hcT5.symm.trans h) ▸ mem_singleton_self c4)
      obtain ⟨a4, b4, hab4, hp4_eq⟩ := card_eq_two.mp (pair2 (hA.1 p4 hp4A).1)
      have hw8_ex : ∃ w8 : V, p4.1 = {x0, w8} ∧ w8 ≠ x0 := by
        rw [hp4_eq] at hxp4; simp only [mem_insert, mem_singleton] at hxp4
        rcases hxp4 with hx | hx
        · exact ⟨b4, hx ▸ hp4_eq, fun h => hab4 (hx.symm.trans h.symm)⟩
        · exact ⟨a4, hx ▸ hp4_eq.trans (Finset.pair_comm a4 b4), fun h => hab4 (h.trans hx)⟩
      obtain ⟨w8, hp4_pair, hw8_nex0⟩ := hw8_ex
      have hA_x0w8 : (({x0, w8} : B), c4) ∈ A := by
        have : p4 = ({x0, w8}, c4) := Prod.ext hp4_pair hp4c
        exact this ▸ hp4A
      have hw8W : w8 ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun h => by
        rcases mem_insert.mp h with h' | hw8Y
        · exact hw8_nex0 h'
        · exact (mem_sdiff.mp (mem_nb.mp hw8Y)).2 (mem_image.mpr ⟨p4, hp4A, hp4_pair⟩)⟩
      have hw8_notT5 : w8 ∉ T5.1 := fun h8T5 =>
        block_no_assign_edge hL hM hA hxT5 h8T5 (mem_image.mpr ⟨({x0, w8}, c4), hA_x0w8, rfl⟩)
      have hT5e_ge2 := hblk_erase_ge2 T5 hxT5
      obtain ⟨w9, hw9e⟩ := card_pos.mp (by omega : 0 < (T5.1.erase x0).card)
      obtain ⟨w10, hw10e⟩ := card_pos.mp (by rw [card_erase_of_mem hw9e]; omega : 0 < ((T5.1.erase x0).erase w9).card)
      have hw9_10 : w9 ≠ w10 := (mem_erase.mp hw10e).1.symm
      have hw10e' : w10 ∈ T5.1.erase x0 := mem_of_mem_erase hw10e
      have hw9W : w9 ∈ W := hblk_sub_W T5 hxT5 hw9e
      have hw10W : w10 ∈ W := hblk_sub_W T5 hxT5 hw10e'
      have h89 : w8 ≠ w9 := fun h => hw8_notT5 (h ▸ (mem_erase.mp hw9e).2)
      have h810 : w8 ≠ w10 := fun h => hw8_notT5 (h ▸ (mem_erase.mp hw10e').2)
      have hpos11 : 0 < (W \ {w8, w9, w10}).card := by
        have hsub : ({w8, w9, w10} : B) ⊆ W := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub, hW4, card_insert_of_notMem (by simp [h89, h810]), card_pair hw9_10]; omega
      obtain ⟨w11, hw11⟩ := card_pos.mp hpos11
      have hw11W := (mem_sdiff.mp hw11).1
      have hw11not := (mem_sdiff.mp hw11).2
      have h811 : w8 ≠ w11 := fun h => hw11not (by simp [h])
      have h911 : w9 ≠ w11 := fun h => hw11not (by simp [h])
      have h1011 : w10 ≠ w11 := fun h => hw11not (by simp [h])
      have hWeq : W = {w8, w9, w10, w11} := (eq_of_subset_of_card_le
        (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
        (by rw [card_insert_of_notMem (by simp [h89, h810, h811]), card_insert_of_notMem (by simp [hw9_10, h911]),
                card_pair h1011, hW4])).symm
      have hno910 : ({w9, w10} : B) ∉ E := fun h => block_no_pair_edge hL hM (mem_erase.mp hw9e).2 (mem_erase.mp hw10e').2 h
      obtain ⟨hS6W_le3, hS6W_noind3, hnoC4, hnotri_S6⟩ := h3 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1
        x0 hrx0 hu0min hu0 hYle5 hY5le1 hpc1 c4 w8 w9 w10 w11 T5 hA_x0w8 hxT5 hc54
        (mem_erase.mp hw9e).2 (mem_erase.mp hw10e').2 hw8W hw9W hw10W hw11W h89 h810 h811 hw9_10 h911 h1011
      change S6W.card ≤ 3 at hS6W_le3
      have hRg_gt : S6W.card < R_good.card := by omega
      obtain ⟨T, hT, hT_bad⟩ := exists_good_T_avoiding hL hM
        (fun w hw => le_antisymm (hle6_ne w (fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ mem_insert_self _ _))) (mem_filter.mp hw).2) hRg_gt
      obtain ⟨hcTF, hTYne, hTdisj⟩ := (mem_filter.mp hT).2
      have hx0_notT : x0 ∉ T.1 := fun hxT => (mem_sdiff.mp hcTF).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
      have htri_in_W : ∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, a ≠ b → a ≠ d → b ≠ d →
          ({a, b} : B) ∈ E → ({a, d} : B) ∈ E → ({b, d} : B) ∈ E →
          ({a, b, d} : B) = {w8, w9, w11} ∨ ({a, b, d} : B) = {w8, w10, w11} := by
        intro a ha b hb d hd hab had hbd habE hadE hbdE
        have hpairE : ∀ x y : V, x ∈ ({a, b, d} : B) → y ∈ ({a, b, d} : B) → x ≠ y → ({x, y} : B) ∈ E := fun x y hx hy hxy => by
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact habE
          · exact hadE
          · rw [Finset.pair_comm]; exact habE
          · exact (hxy rfl).elim
          · exact hbdE
          · rw [Finset.pair_comm]; exact hadE
          · rw [Finset.pair_comm]; exact hbdE
          · exact (hxy rfl).elim
        have hsub : ({a, b, d} : B) ⊆ W := fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hcard3 : ({a, b, d} : B).card = 3 := by rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd]
        by_cases h9m : w9 ∈ ({a, b, d} : B)
        · left
          have h10n : w10 ∉ ({a, b, d} : B) := fun h10m => hno910 (hpairE w9 w10 h9m h10m hw9_10)
          apply eq_of_subset_of_card_le
          · intro z hz; have hzW := hsub hz; rw [hWeq] at hzW; simp only [mem_insert, mem_singleton] at hzW ⊢
            rcases hzW with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact (h10n hz).elim
            · exact Or.inr (Or.inr rfl)
          · rw [card_insert_of_notMem (by simp [h89, h811]), card_pair h911, hcard3]
        · right
          apply eq_of_subset_of_card_le
          · intro z hz; have hzW := hsub hz; rw [hWeq] at hzW; simp only [mem_insert, mem_singleton] at hzW ⊢
            rcases hzW with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (h9m hz).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rw [card_insert_of_notMem (by simp [h810, h811]), card_pair h1011, hcard3]
      have hC4_kill : ∀ (M6 : S) (y_in : V),
          IsMatchIn E (univ \ T.1) M6 →
          (∀ a ∈ (univ.filter fun v => PairDegree (E \ ({{x0, y_in}} ∪ M6)) v = 5) ∩ W,
            ∀ b ∈ (univ.filter fun v => PairDegree (E \ ({{x0, y_in}} ∪ M6)) v = 5) ∩ W,
            ∀ d ∈ (univ.filter fun v => PairDegree (E \ ({{x0, y_in}} ∪ M6)) v = 5) ∩ W,
            a ≠ b → a ≠ d → b ≠ d →
            ({a, b} : B) ∈ E \ ({{x0, y_in}} ∪ M6) → ({a, d} : B) ∈ E \ ({{x0, y_in}} ∪ M6) →
            ({b, d} : B) ∈ E \ ({{x0, y_in}} ∪ M6) → False) →
          IsForestOn (E \ ({{x0, y_in}} ∪ M6))
            ((univ.filter fun v => PairDegree (E \ ({{x0, y_in}} ∪ M6)) v = 5) ∩ W) := by
        intro M6 y_in hM6 hnotri'
        let E' := E \ ({{x0, y_in}} ∪ M6)
        have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
        refine forest_of_card_le_four_no_tri_no_c4 h2E' ((card_le_card inter_subset_right).trans (le_of_eq hW4)) hnotri' ?_
        intro a ha b hb d hd e he hab had hae hbd hbe hde habE hbdE hdeE heaE hno_ad hno_be
        have hge5 : ∀ v ∈ (univ.filter fun v => PairDegree E' v = 5) ∩ W, 5 ≤ rdeg M A v := fun v hv => by
          have h5 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
          have hle := card_le_card (filter_subset_filter (fun f => v ∈ f) (sdiff_subset : E' ⊆ E))
          change PairDegree E' v ≤ rdeg M A v at hle; omega
        have hno_chord_811 : ({w8, w11} : B) ∉ E →
            5 ≤ rdeg M A w8 → 5 ≤ rdeg M A w9 → 5 ≤ rdeg M A w10 → 5 ≤ rdeg M A w11 →
            ({w8, w9} : B) ∈ E → ({w9, w11} : B) ∈ E → ({w11, w10} : B) ∈ E → ({w10, w8} : B) ∈ E → False :=
          fun h1' h2' h3' h4' h5' h6' h7' h8' h9' => hnoC4 h2' h3' h4' h5' h6' h7' h8' h9' h1'
        have hchord_notE : ∀ u v : V,
            u ∈ (univ.filter fun v => PairDegree E' v = 5) ∩ W →
            v ∈ (univ.filter fun v => PairDegree E' v = 5) ∩ W →
            ({u, v} : B) ∉ E' → ({u, v} : B) = {w8, w11} →
            ({w8, w9} : B) ∈ E → ({w9, w11} : B) ∈ E → ({w8, w11} : B) ∉ E := by
          intro u v hu hv hnotE' huv_eq he89 he911 he811
          have hmem : ({w8, w11} : B) ∈ {{x0, y_in}} ∪ M6 := by
            by_contra hnot; exact hnotE' (huv_eq ▸ mem_sdiff.mpr ⟨he811, hnot⟩)
          have hnotMi0 : ({w8, w11} : B) ∉ ({{x0, y_in}} : S) := fun h => by
            have : x0 ∈ ({w8, w11} : B) := (mem_singleton.mp h) ▸ mem_insert_self _ _
            rcases (show x0 = w8 ∨ x0 = w11 by simpa using this) with h' | h'
            · exact (mem_sdiff.mp hw8W).2 (h' ▸ mem_insert_self _ _)
            · exact (mem_sdiff.mp hw11W).2 (h' ▸ mem_insert_self _ _)
          have hM6_811 : ({w8, w11} : B) ∈ M6 := (mem_union.mp hmem).resolve_left hnotMi0
          have hw8_5 : PairDegree E' w8 = 5 := by
            have : w8 ∈ ({u, v} : B) := huv_eq ▸ mem_insert_self _ _
            rcases (show w8 = u ∨ w8 = v by simpa using this) with rfl | rfl
            · exact (mem_filter.mp (mem_inter.mp hu).1).2
            · exact (mem_filter.mp (mem_inter.mp hv).1).2
          have hw8_6 : 6 ≤ rdeg M A w8 := by
            have h1 := pairDegree_sdiff_one (E := E) (F := {{x0, y_in}} ∪ M6) (v := w8) he811 (mem_union_right _ hM6_811) (by simp)
            change PairDegree E' w8 + 1 ≤ rdeg M A w8 at h1; omega
          have hw9_5 : 5 ≤ rdeg M A w9 := by
            have hWsub : W ⊆ {a, b, d, e} := (eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
                              · exact (mem_inter.mp ha).2
                              · exact (mem_inter.mp hb).2
                              · exact (mem_inter.mp hd).2
                              · exact (mem_inter.mp he).2)
              (by rw [card_insert_of_notMem (by simp [hab, had, hae]), card_insert_of_notMem (by simp [hbd, hbe]),
                      card_pair hde, hW4])).symm.subset
            have h9m := hWsub hw9W; simp only [mem_insert, mem_singleton] at h9m
            rcases h9m with rfl | rfl | rfl | rfl <;> exact hge5 _ (by assumption)
          have hw11_5 : 5 ≤ rdeg M A w11 := by
            have : w11 ∈ ({u, v} : B) := huv_eq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (show w11 = u ∨ w11 = v by simpa using this) with rfl | rfl
            · exact hge5 _ hu
            · exact hge5 _ hv
          exact hnotri_S6 w9 (Or.inl rfl) (Or.inl hw8_6) (by omega) hw9_5 hw11_5 he89 he811 he911
        have hsub : ({a, b, d, e} : B) ⊆ {w9, w10, w8, w11} := fun z hz => by
          have hzW : z ∈ W := by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (mem_inter.mp ha).2
            · exact (mem_inter.mp hb).2
            · exact (mem_inter.mp hd).2
            · exact (mem_inter.mp he).2
          rw [hWeq] at hzW; simp only [mem_insert, mem_singleton] at hzW ⊢; rcases hzW with rfl | rfl | rfl | rfl <;> simp
        have hWsub : W ⊆ {a, b, d, e} := (eq_of_subset_of_card_le
          (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
                          · exact (mem_inter.mp ha).2
                          · exact (mem_inter.mp hb).2
                          · exact (mem_inter.mp hd).2
                          · exact (mem_inter.mp he).2)
          (by rw [card_insert_of_notMem (by simp [hab, had, hae]), card_insert_of_notMem (by simp [hbd, hbe]),
                  card_pair hde, hW4])).symm.subset
        have hWge5 : ∀ v ∈ W, 5 ≤ rdeg M A v := fun v hv => by
          have hm := hWsub hv; simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> exact hge5 _ (by assumption)
        obtain ⟨⟨he98, he810', he1011', he119⟩, hdiag⟩ := c4_of_nonedge hw9_10 h89.symm h911 h810.symm h1011 h811
          hab had hae hbd hbe hde hsub
          (mem_sdiff.mp habE).1 (mem_sdiff.mp hbdE).1 (mem_sdiff.mp hdeE).1 (mem_sdiff.mp heaE).1 hno910
        have he89 : ({w8, w9} : B) ∈ E := Finset.pair_comm w9 w8 ▸ he98
        have he911 : ({w9, w11} : B) ∈ E := Finset.pair_comm w11 w9 ▸ he119
        have he1110 : ({w11, w10} : B) ∈ E := Finset.pair_comm w10 w11 ▸ he1011'
        have hno811 : ({w8, w11} : B) ∉ E := by
          rcases hdiag with h811_ad | h811_be
          · exact hchord_notE a d ha hd hno_ad h811_ad.symm he89 he911
          · exact hchord_notE b e hb he hno_be h811_be.symm he89 he911
        exact hno_chord_811 hno811 (hWge5 w8 hw8W) (hWge5 w9 hw9W) (hWge5 w10 hw10W) (hWge5 w11 hw11W)
          he89 he911 he1110 (Finset.pair_comm w8 w10 ▸ he810')
      by_cases h_badtri : ∃ w_s ∈ S6W, (w_s = w9 ∨ w_s = w10) ∧
          ({w8, w_s} : B) ∈ E ∧ ({w8, w11} : B) ∈ E ∧ ({w_s, w11} : B) ∈ E ∧
          w8 ∉ S6W ∧ w11 ∉ S6W
      · -- Put {w_s, u} (u ∈ {w8, w11} \ T.1) into M0 so u ∉ X5', killing ALL triangles in X5' ∩ W!
        obtain ⟨w_s, hwsS, hws_910, he8s, he811, hes11, hw8_notS, hw11_notS⟩ := h_badtri
        obtain ⟨y_in, y_out, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov⟩ :=
          pick_yin_yout hL hM hrx0 hYle5 hY5le1 hTYne
        let M0a : S := {{x0, y_out}}
        have hM0a : IsMatchIn E (univ \ T.1) M0a :=
          isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) (mem_nb.mp hy_outY)
            (mem_sdiff.mpr ⟨mem_univ _, hx0_notT⟩) (mem_sdiff.mpr ⟨mem_univ _, hy_out_notT⟩)
            (fun _ h => (notMem_empty _ h).elim)
        have hS_sub910 : S6W ⊆ {w9, w10} := fun z hz => by
          have hzW := (mem_filter.mp hz).1; rw [hWeq] at hzW; simp only [mem_insert, mem_singleton] at hzW
          rcases hzW with rfl | rfl | rfl | rfl
          · exact (hw8_notS hz).elim
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact (hw11_notS hz).elim
        have hu_ex : ∃ u : V, (u = w8 ∨ u = w11) ∧ u ∉ T.1 ∧ ({w_s, u} : B) ∈ E ∧ u ∉ S6W ∧ u ∈ W := by
          by_cases h8T : w8 ∈ T.1
          · exact ⟨w11, Or.inr rfl, fun h11T => block_no_pair_edge hL hM h8T h11T he811, hes11, hw11_notS, hw11W⟩
          · exact ⟨w8, Or.inl rfl, h8T, Finset.pair_comm w8 w_s ▸ he8s, hw8_notS, hw8W⟩
        obtain ⟨u, hu811, hu_notT, hesu, hu_notS, huW⟩ := hu_ex
        have hS_notx0 : ∀ w ∈ S6W, w ≠ x0 := fun w hw h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ mem_insert_self _ _)
        have hS_notY : ∀ w ∈ S6W, w ∉ Y := fun w hw h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_insert_of_mem h)
        have hS_notT : ∀ w ∈ S6W, w ∉ T.1 := fun w hw => disjoint_right.mp hTdisj hw
        have hu_nex0 : u ≠ x0 := fun h => (mem_sdiff.mp huW).2 (h ▸ mem_insert_self _ _)
        have hu_ne_yout : u ≠ y_out := fun h => (mem_sdiff.mp huW).2 (mem_insert_of_mem (h ▸ hy_outY))
        have hws_ne_yout : w_s ≠ y_out := fun h => hS_notY w_s hwsS (h ▸ hy_outY)
        let M0b : S := insert ({w_s, u} : B) M0a
        have hM0b : IsMatchIn E (univ \ T.1) M0b :=
          isMatchIn_insert_edge hM0a hesu
            (mem_sdiff.mpr ⟨mem_univ _, hS_notT w_s hwsS⟩) (mem_sdiff.mpr ⟨mem_univ _, hu_notT⟩)
            (fun f hf => by
              rw [mem_singleton.mp hf]
              exact ⟨by simp [hS_notx0 w_s hwsS, hws_ne_yout], by simp [hu_nex0, hu_ne_yout]⟩)
        have hM0_fin : ∃ M0 : S, IsMatchIn E (univ \ T.1) M0 ∧ ({x0, y_out} : B) ∈ M0 ∧
            ({w_s, u} : B) ∈ M0 ∧ ∀ w ∈ S6W, w ∈ M0.biUnion id := by
          by_cases hS1 : S6W = {w_s}
          · exact ⟨M0b, hM0b, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _,
              fun w hw => by change w ∈ S6W at hw; rw [hS1] at hw; rw [mem_singleton.mp hw]; exact mem_biUnion_id.mpr ⟨{w_s, u}, mem_insert_self _ _, mem_insert_self _ _⟩⟩
          · have hwo_ex : ∃ w_o : V, S6W = {w_s, w_o} ∧ w_o ≠ w_s ∧ ({w_s, w_o} : B) ∉ E := by
              rcases hws_910 with hws' | hws'
              · have hw10S : w10 ∈ S6W := by
                  by_contra h10; apply hS1; ext z; simp only [mem_singleton]
                  constructor
                  · intro hz; rcases (show z = w9 ∨ z = w10 by simpa using hS_sub910 hz) with hz' | hz'; exact hz'.trans hws'.symm; exact (h10 (hz' ▸ hz)).elim
                  · intro hz; exact hz ▸ hwsS
                refine ⟨w10, by rw [hws']; apply eq_of_subset_of_card_le hS_sub910; rw [card_pair hw9_10]; have := card_le_card (show ({w9, w10} : B) ⊆ S6W from fun z hz => by rcases (show z = w9 ∨ z = w10 by simpa using hz) with rfl | rfl; exact hws' ▸ hwsS; exact hw10S); rw [card_pair hw9_10] at this; exact this, by rw [hws']; exact hw9_10.symm, by rw [hws']; exact hno910⟩
              · have hw9S : w9 ∈ S6W := by
                  by_contra h9; apply hS1; ext z; simp only [mem_singleton]
                  constructor
                  · intro hz; rcases (show z = w9 ∨ z = w10 by simpa using hS_sub910 hz) with hz' | hz'; exact (h9 (hz' ▸ hz)).elim; exact hz'.trans hws'.symm
                  · intro hz; exact hz ▸ hwsS
                refine ⟨w9, by rw [hws', Finset.pair_comm]; apply eq_of_subset_of_card_le hS_sub910; rw [card_pair hw9_10]; have := card_le_card (show ({w9, w10} : B) ⊆ S6W from fun z hz => by rcases (show z = w9 ∨ z = w10 by simpa using hz) with rfl | rfl; exact hw9S; exact hws' ▸ hwsS); rw [card_pair hw9_10] at this; exact this, by rw [hws']; exact hw9_10, by rw [hws', Finset.pair_comm]; exact hno910⟩
            obtain ⟨w_o, hS_eq, hwo_ne, hno_so⟩ := hwo_ex
            have hwoS : w_o ∈ S6W := hS_eq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hwo_ne_yout : w_o ≠ y_out := fun h => hS_notY w_o hwoS (h ▸ hy_outY)
            have hwo_ne_u : w_o ≠ u := fun h => hu_notS (h ▸ hwoS)
            have hge2 : 2 ≤ (nb E w_o \ insert y_out T.1).card := by
              have hnb : (nb E w_o).card = rdeg M A w_o := nb_card h2E w_o
              have h6 := (mem_filter.mp hwoS).2
              have hT3 : (T.1 ∩ nb E w_o).card ≤ 3 := hT_bad w_o hwoS
              have h1 := card_sdiff_add_card_inter (nb E w_o) (insert y_out T.1)
              have h2' : (nb E w_o ∩ insert y_out T.1).card ≤ (T.1 ∩ nb E w_o).card + 1 := by
                have hsub : nb E w_o ∩ insert y_out T.1 ⊆ insert y_out (T.1 ∩ nb E w_o) := fun z hz => by
                  obtain ⟨hzn, hzi⟩ := mem_inter.mp hz
                  rcases mem_insert.mp hzi with rfl | hzT
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨hzT, hzn⟩)
                exact (card_le_card hsub).trans (card_insert_le _ _)
              omega
            have hpos2 : 0 < ((nb E w_o \ insert y_out T.1).erase u).card := by
              by_cases hm : u ∈ nb E w_o \ insert y_out T.1
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            obtain ⟨zo, hzo⟩ := card_pos.mp hpos2
            have hzo_ne_u : zo ≠ u := (mem_erase.mp hzo).1
            have hzo_nb := (mem_sdiff.mp (mem_erase.mp hzo).2).1
            have hzo_not := (mem_sdiff.mp (mem_erase.mp hzo).2).2
            have hzo_ne_yout : zo ≠ y_out := fun h => hzo_not (h ▸ mem_insert_self _ _)
            have hzo_notT : zo ∉ T.1 := fun h => hzo_not (mem_insert_of_mem h)
            have hzo_ne_ws : zo ≠ w_s := fun h => hno_so (Finset.pair_comm w_o w_s ▸ (h ▸ mem_nb.mp hzo_nb))
            have hzo_nex0 : zo ≠ x0 := fun h => hS_notY w_o hwoS (mem_nb.mpr (Finset.pair_comm w_o x0 ▸ (h ▸ mem_nb.mp hzo_nb)))
            refine ⟨insert ({w_o, zo} : B) M0b,
              isMatchIn_insert_edge hM0b (mem_nb.mp hzo_nb)
                (mem_sdiff.mpr ⟨mem_univ _, hS_notT w_o hwoS⟩) (mem_sdiff.mpr ⟨mem_univ _, hzo_notT⟩)
                (fun f hf => by
                  rcases mem_insert.mp hf with rfl | hf'
                  · exact ⟨by simp [hwo_ne, hwo_ne_u], by simp [hzo_ne_ws, hzo_ne_u]⟩
                  · rw [mem_singleton.mp hf']
                    exact ⟨by simp [hS_notx0 w_o hwoS, hwo_ne_yout], by simp [hzo_nex0, hzo_ne_yout]⟩),
              mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
              mem_insert_of_mem (mem_insert_self _ _),
              fun w hw => by
                change w ∈ S6W at hw; rw [hS_eq] at hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with hw' | hw'
                · rw [hw']; exact mem_biUnion_id.mpr ⟨{w_s, u}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
                · rw [hw']; exact mem_biUnion_id.mpr ⟨{w_o, zo}, mem_insert_self _ _, mem_insert_self _ _⟩⟩
        obtain ⟨M0, hM0, hM0_x0, hM0_su, hM0_S6⟩ := hM0_fin
        refine finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
          hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 hM0_x0 hM0_S6 (fun M6 hM6 hM0sub _ => ?_)
        refine hC4_kill M6 y_in hM6 (fun a ha b hb d hd hab had hbd habE hadE hbdE => ?_)
        have hu_notX5 : u ∉ (univ.filter fun v => PairDegree (E \ ({{x0, y_in}} ∪ M6)) v = 5) := fun huX5 => by
          have h1 := pairDegree_sdiff_one (E := E) (F := {{x0, y_in}} ∪ M6) (v := u)
            hesu (mem_union_right _ (hM0sub hM0_su)) (by simp)
          have h5 : PairDegree (E \ ({{x0, y_in}} ∪ M6)) u = 5 := (mem_filter.mp huX5).2
          have hlt6 : rdeg M A u < 6 := by
            by_contra! h6; exact hu_notS (mem_filter.mpr ⟨huW, h6⟩)
          change PairDegree (E \ ({{x0, y_in}} ∪ M6)) u + 1 ≤ rdeg M A u at h1; omega
        have hu_in_tri : u ∈ ({a, b, d} : B) := by
          rcases htri_in_W a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 d (mem_inter.mp hd).2 hab had hbd
            (mem_sdiff.mp habE).1 (mem_sdiff.mp hadE).1 (mem_sdiff.mp hbdE).1 with h | h
          · rw [h]; rcases hu811 with rfl | rfl <;> simp
          · rw [h]; rcases hu811 with rfl | rfl <;> simp
        simp only [mem_insert, mem_singleton] at hu_in_tri
        rcases hu_in_tri with rfl | rfl | rfl
        · exact hu_notX5 (mem_inter.mp ha).1
        · exact hu_notX5 (mem_inter.mp hb).1
        · exact hu_notX5 (mem_inter.mp hd).1
      · -- No triangle touching S6W exists! Use build_M0_from_T directly!
        have hnotri_touch : ∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, a ≠ b → a ≠ d → b ≠ d →
            5 ≤ rdeg M A a → 5 ≤ rdeg M A b → 5 ≤ rdeg M A d →
            (a ∈ S6W ∨ b ∈ S6W ∨ d ∈ S6W) →
            ({a, b} : B) ∈ E → ({a, d} : B) ∈ E → ({b, d} : B) ∈ E → False := by
          intro a ha b hb d hd hab had hbd hra hrb hrd htouch habE hadE hbdE
          have hsub_ge5 : ∀ z ∈ ({a, b, d} : B), 5 ≤ rdeg M A z := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
          have hpairE : ∀ x y : V, x ∈ ({a, b, d} : B) → y ∈ ({a, b, d} : B) → x ≠ y → ({x, y} : B) ∈ E := by
            intro x y hx hy hxy
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hxy rfl).elim
            · exact habE
            · exact hadE
            · rw [Finset.pair_comm]; exact habE
            · exact (hxy rfl).elim
            · exact hbdE
            · rw [Finset.pair_comm]; exact hadE
            · rw [Finset.pair_comm]; exact hbdE
            · exact (hxy rfl).elim
          have hS_in : ∃ z ∈ ({a, b, d} : B), z ∈ S6W := by
            rcases htouch with h | h | h
            · exact ⟨a, by simp, h⟩
            · exact ⟨b, by simp, h⟩
            · exact ⟨d, by simp, h⟩
          rcases htri_in_W a ha b hb d hd hab had hbd habE hadE hbdE with hEq | hEq
          · have h8m : w8 ∈ ({a, b, d} : B) := hEq ▸ by simp
            have h9m : w9 ∈ ({a, b, d} : B) := hEq ▸ by simp
            have h11m : w11 ∈ ({a, b, d} : B) := hEq ▸ by simp
            by_cases h811S : w8 ∈ S6W ∨ w11 ∈ S6W
            · exact hnotri_S6 w9 (Or.inl rfl)
                (h811S.elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2))
                (hsub_ge5 w8 h8m) (hsub_ge5 w9 h9m) (hsub_ge5 w11 h11m)
                (hpairE w8 w9 h8m h9m h89) (hpairE w8 w11 h8m h11m h811) (hpairE w9 w11 h9m h11m h911)
            · push_neg at h811S
              obtain ⟨z, hzm, hzS⟩ := hS_in
              rw [hEq] at hzm; simp only [mem_insert, mem_singleton] at hzm
              rcases hzm with hz' | hz' | hz'
              · exact h811S.1 (hz' ▸ hzS)
              · exact h_badtri ⟨w9, hz' ▸ hzS, Or.inl rfl, hpairE w8 w9 h8m h9m h89,
                  hpairE w8 w11 h8m h11m h811, hpairE w9 w11 h9m h11m h911, h811S.1, h811S.2⟩
              · exact h811S.2 (hz' ▸ hzS)
          · have h8m : w8 ∈ ({a, b, d} : B) := hEq ▸ by simp
            have h10m : w10 ∈ ({a, b, d} : B) := hEq ▸ by simp
            have h11m : w11 ∈ ({a, b, d} : B) := hEq ▸ by simp
            by_cases h811S : w8 ∈ S6W ∨ w11 ∈ S6W
            · exact hnotri_S6 w10 (Or.inr rfl)
                (h811S.elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2))
                (hsub_ge5 w8 h8m) (hsub_ge5 w10 h10m) (hsub_ge5 w11 h11m)
                (hpairE w8 w10 h8m h10m h810) (hpairE w8 w11 h8m h11m h811) (hpairE w10 w11 h10m h11m h1011)
            · push_neg at h811S
              obtain ⟨z, hzm, hzS⟩ := hS_in
              rw [hEq] at hzm; simp only [mem_insert, mem_singleton] at hzm
              rcases hzm with hz' | hz' | hz'
              · exact h811S.1 (hz' ▸ hzS)
              · exact h_badtri ⟨w10, hz' ▸ hzS, Or.inr rfl, hpairE w8 w10 h8m h10m h810,
                  hpairE w8 w11 h8m h11m h811, hpairE w10 w11 h10m h11m h1011, h811S.1, h811S.2⟩
              · exact h811S.2 (hz' ▸ hzS)
        obtain ⟨y_in, y_out, M0, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov, hM0, hM0_x0, hM0_S6, _⟩ :=
          build_M0_from_T hL hM hc hA hrx0 hle6_ne hYle5 hY5le1 (filter_subset _ _)
            (fun w hw => (mem_filter.mp hw).2) hTYne hx0_notT hTdisj hT_bad hS6W_le3
            (fun hc3 => by
              obtain ⟨a, b, d, hab, had, hbd, hSeq⟩ := card_eq_three.mp hc3
              have haS : a ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
              have hbS : b ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
              have hdS : d ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
              have hra := (mem_filter.mp haS).2; have hrb := (mem_filter.mp hbS).2; have hrd := (mem_filter.mp hdS).2
              rcases hS6W_noind3 a b d haS hbS hdS hab had hbd with habE | hadE | hbdE
              · refine ⟨a, b, d, haS, hbS, hdS, hab, had, hbd, habE, ?_⟩
                by_contra! hboth
                exact hnotri_touch a (mem_filter.mp haS).1 b (mem_filter.mp hbS).1 d (mem_filter.mp hdS).1
                  hab had hbd (by omega) (by omega) (by omega) (Or.inl haS) habE hboth.1 hboth.2
              · refine ⟨a, d, b, haS, hdS, hbS, had, hab, hbd.symm, hadE, ?_⟩
                by_contra! hboth
                exact hnotri_touch a (mem_filter.mp haS).1 d (mem_filter.mp hdS).1 b (mem_filter.mp hbS).1
                  had hab hbd.symm (by omega) (by omega) (by omega) (Or.inl haS) hadE hboth.1 hboth.2
              · refine ⟨b, d, a, hbS, hdS, haS, hbd, hab.symm, had.symm, hbdE, ?_⟩
                by_contra! hboth
                exact hnotri_touch b (mem_filter.mp hbS).1 d (mem_filter.mp hdS).1 a (mem_filter.mp haS).1
                  hbd hab.symm had.symm (by omega) (by omega) (by omega) (Or.inl hbS) hbdE hboth.1 hboth.2)
        refine finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
          hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 hM0_x0 hM0_S6 (fun M6 hM6 _ hM6max => ?_)
        refine hC4_kill M6 y_in hM6 (fun a ha b hb d hd hab had hbd habE hadE hbdE => ?_)
        let E' := E \ ({{x0, y_in}} ∪ M6)
        have hge5 : ∀ v ∈ (univ.filter fun v => PairDegree E' v = 5) ∩ W, 5 ≤ rdeg M A v := fun v hv => by
          have h5 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
          have hle := card_le_card (filter_subset_filter (fun f => v ∈ f) (sdiff_subset : E' ⊆ E))
          change PairDegree E' v ≤ rdeg M A v at hle; omega
        have h6_of_M6 : ∀ v ∈ (univ.filter fun v => PairDegree E' v = 5) ∩ W, v ∈ M6.biUnion id → v ∈ S6W := fun v hv hvM => by
          obtain ⟨f, hfM6, hvf⟩ := mem_biUnion_id.mp hvM
          have h1 := pairDegree_sdiff_one (E := E) (F := {{x0, y_in}} ∪ M6) (v := v) (hM6.1 hfM6) (mem_union_right _ hfM6) hvf
          have h5 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
          change PairDegree E' v + 1 ≤ rdeg M A v at h1
          exact mem_filter.mpr ⟨(mem_inter.mp hv).2, by omega⟩
        have hpcov : ∀ u v : V, u ∈ (univ.filter fun z => PairDegree E' z = 5) ∩ W →
            v ∈ (univ.filter fun z => PairDegree E' z = 5) ∩ W → ({u, v} : B) ∈ E →
            u ∉ T.1 → v ∉ T.1 → u ∈ S6W ∨ v ∈ S6W := fun u v hu hv huvE huT hvT => by
          have hnd := hM6max {u, v} huvE (fun z hz => by
            rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl
            · exact mem_sdiff.mpr ⟨mem_univ _, huT⟩
            · exact mem_sdiff.mpr ⟨mem_univ _, hvT⟩)
          rw [not_disjoint_iff] at hnd; obtain ⟨z, hzu, hzM⟩ := hnd
          rcases (show z = u ∨ z = v by simpa using hzu) with hz' | hz'
          · exact Or.inl (h6_of_M6 u hu (hz' ▸ hzM))
          · exact Or.inr (h6_of_M6 v hv (hz' ▸ hzM))
        have htouch : a ∈ S6W ∨ b ∈ S6W ∨ d ∈ S6W := by
          by_cases haT : a ∈ T.1
          · have hbT : b ∉ T.1 := fun h => block_no_pair_edge hL hM haT h (mem_sdiff.mp habE).1
            have hdT : d ∉ T.1 := fun h => block_no_pair_edge hL hM haT h (mem_sdiff.mp hadE).1
            rcases hpcov b d hb hd (mem_sdiff.mp hbdE).1 hbT hdT with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · by_cases hbT : b ∈ T.1
            · have hdT : d ∉ T.1 := fun h => block_no_pair_edge hL hM hbT h (mem_sdiff.mp hbdE).1
              rcases hpcov a d ha hd (mem_sdiff.mp hadE).1 haT hdT with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rcases hpcov a b ha hb (mem_sdiff.mp habE).1 haT hbT with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
        exact hnotri_touch a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 d (mem_inter.mp hd).2 hab had hbd
          (hge5 a ha) (hge5 b hb) (hge5 d hd) htouch
          (mem_sdiff.mp habE).1 (mem_sdiff.mp hadE).1 (mem_sdiff.mp hbdE).1
    · -- ac = 2: H4 directly forbids all triangles and chordless C4s in W5!
      have hpc2 : (pc A x0).card = 2 := by omega
      obtain ⟨hS6W_le3, hS6W_noind3, hnotriW, hnoC4W⟩ := h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1
        x0 hrx0 hu0min hu0 hYle5 hY5le1 hpc2
      change S6W.card ≤ 3 at hS6W_le3
      have hRg_gt : S6W.card < R_good.card := by omega
      obtain ⟨T, hT, hT_bad⟩ := exists_good_T_avoiding hL hM
        (fun w hw => le_antisymm (hle6_ne w (fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ mem_insert_self _ _))) (mem_filter.mp hw).2) hRg_gt
      obtain ⟨hcTF, hTYne, hTdisj⟩ := (mem_filter.mp hT).2
      have hx0_notT : x0 ∉ T.1 := fun hxT => (mem_sdiff.mp hcTF).2 (mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
      obtain ⟨y_in, y_out, M0, hy_inT, hy_inY, hy_outY, hy_out_notT, hY5_cov, hM0, hM0_x0, hM0_S6, _⟩ :=
        build_M0_from_T hL hM hc hA hrx0 hle6_ne hYle5 hY5le1 (filter_subset _ _)
          (fun w hw => (mem_filter.mp hw).2) hTYne hx0_notT hTdisj hT_bad hS6W_le3
          (fun hc3 => by
            obtain ⟨a, b, d, hab, had, hbd, hSeq⟩ := card_eq_three.mp hc3
            have haS : a ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
            have hbS : b ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
            have hdS : d ∈ S6W := by change S6W = _ at hSeq; rw [hSeq]; simp
            have hra := (mem_filter.mp haS).2; have hrb := (mem_filter.mp hbS).2; have hrd := (mem_filter.mp hdS).2
            rcases hS6W_noind3 a b d haS hbS hdS hab had hbd with habE | hadE | hbdE
            · refine ⟨a, b, d, haS, hbS, hdS, hab, had, hbd, habE, ?_⟩
              by_contra! hboth
              exact hnotriW a b d (mem_filter.mp haS).1 (mem_filter.mp hbS).1 (mem_filter.mp hdS).1
                hab had hbd (by omega) (by omega) (by omega) habE hboth.1 hboth.2
            · refine ⟨a, d, b, haS, hdS, hbS, had, hab, hbd.symm, hadE, ?_⟩
              by_contra! hboth
              exact hnotriW a d b (mem_filter.mp haS).1 (mem_filter.mp hdS).1 (mem_filter.mp hbS).1
                had hab hbd.symm (by omega) (by omega) (by omega) hadE hboth.1 hboth.2
            · refine ⟨b, d, a, hbS, hdS, haS, hbd, hab.symm, had.symm, hbdE, ?_⟩
              by_contra! hboth
              exact hnotriW b d a (mem_filter.mp hbS).1 (mem_filter.mp hdS).1 (mem_filter.mp haS).1
                hbd hab.symm had.symm (by omega) (by omega) (by omega) hbdE hboth.1 hboth.2)
      refine finish_absorb_u2 hL hM hc hA hrx0 hle6_ne hYle5 (mem_sdiff.mp hcTF).2 hTdisj
        hy_inT hy_inY hy_outY hy_out_notT hY5_cov hM0 hM0_x0 hM0_S6 (fun M6 _ _ _ => ?_)
      let E' := E \ ({{x0, y_in}} ∪ M6)
      have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
      have hge5 : ∀ v ∈ (univ.filter fun v => PairDegree E' v = 5) ∩ W, 5 ≤ rdeg M A v := fun v hv => by
        have h5 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
        have hle := card_le_card (filter_subset_filter (fun f => v ∈ f) (sdiff_subset : E' ⊆ E))
        change PairDegree E' v ≤ rdeg M A v at hle; omega
      refine forest_of_card_le_four_no_tri_no_c4 h2E' ((card_le_card inter_subset_right).trans (le_of_eq hW4)) ?_ ?_
      · intro a ha b hb d hd hab had hbd habE hadE hbdE
        exact hnotriW a b d (mem_inter.mp ha).2 (mem_inter.mp hb).2 (mem_inter.mp hd).2 hab had hbd
          (hge5 a ha) (hge5 b hb) (hge5 d hd) (mem_sdiff.mp habE).1 (mem_sdiff.mp hadE).1 (mem_sdiff.mp hbdE).1
      · intro a ha b hb d hd e he hab had hae hbd hbe hde habE hbdE hdeE heaE _ _
        have hno_adE : ({a, d} : B) ∉ E := fun h => hnotriW a b d (mem_inter.mp ha).2 (mem_inter.mp hb).2
          (mem_inter.mp hd).2 hab had hbd (hge5 a ha) (hge5 b hb) (hge5 d hd) (mem_sdiff.mp habE).1 h (mem_sdiff.mp hbdE).1
        have hno_beE : ({b, e} : B) ∉ E := fun h => hnotriW a b e (mem_inter.mp ha).2 (mem_inter.mp hb).2
          (mem_inter.mp he).2 hab hae hbe (hge5 a ha) (hge5 b hb) (hge5 e he) (mem_sdiff.mp habE).1
          (Finset.pair_comm e a ▸ (mem_sdiff.mp heaE).1) h
        exact hnoC4W a b d e (mem_inter.mp ha).2 (mem_inter.mp hb).2 (mem_inter.mp hd).2 (mem_inter.mp he).2
          hab had hae hbd hbe hde (hge5 a ha) (hge5 b hb) (hge5 d hd) (hge5 e he)
          (mem_sdiff.mp habE).1 (mem_sdiff.mp hbdE).1 (mem_sdiff.mp hdeE).1 (mem_sdiff.mp heaE).1 hno_adE hno_beE

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1

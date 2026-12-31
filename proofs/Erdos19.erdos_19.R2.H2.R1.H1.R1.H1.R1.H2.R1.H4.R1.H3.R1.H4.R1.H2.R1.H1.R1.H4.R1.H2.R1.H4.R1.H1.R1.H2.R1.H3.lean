import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-! Proof of H2.R1.H3: A0 (rdeg=6, ac=3, td=0) with Y5.card >= 4 is impossible (pure arithmetic). -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private a0_AY a0_Y5 a0_b2n a0_bit a0_mask5 a0_perm5 a0_applyPerm a0_pick3 a0_key a0_isCanon
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

namespace E19H4Absorb7Pd9H2_H3
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 E19H4Absorb7Pd9H2
open scoped Classical

private lemma h2h3_sum5_ind (a b c d e : Nat) (h : 1 ≤ a + b + c + d + e) :
    1 ≤ (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) + (if 0 < c then 1 else 0) +
        (if 0 < d then 1 else 0) + (if 0 < e then 1 else 0) := by
  split_ifs <;> omega

private lemma h2h3_case1
    (y5 yr pdY5 pdYr pd0 pd1 pd2 pd3 pd4 dYr d0 d1 d2 d3 d4 : Nat)
    (hy5 : 5 ≤ y5) (hyr : y5 + yr = 6)
    (hpd : 9 + pdY5 + pdYr + (pd0 + pd1 + pd2 + pd3 + pd4) ≤ 72)
    (hdeg : 4 * y5 ≤ dYr + (d0 + d1 + d2 + d3 + d4))
    (hY5 : 7 * y5 ≤ pdY5) (hYr : 2 * dYr + yr ≤ pdYr)
    (h0 : 2 * d0 + 1 ≤ pd0) (h1 : 2 * d1 + 1 ≤ pd1)
    (h2 : d2 + 1 ≤ pd2) (hd2 : d2 ≤ y5)
    (h3 : 2 * d3 ≤ pd3 + 5) (h4 : 2 * d4 ≤ pd4 + 5) : False := by
  have hs1 := Nat.add_le_add hY5 hYr
  have hs2 := Nat.add_le_add h0 (Nat.add_le_add h1 h2)
  have hs3 := Nat.add_le_add h3 h4
  have hs := Nat.add_le_add hs1 (Nat.add_le_add hs2 hs3)
  clear hY5 hYr h0 h1 h2 h3 h4 hs1 hs2 hs3
  omega

private lemma h2h3_case2_step
    (pdY5 pdz0 pdz1 pd0 pd1 pd2 pd3 pd4 dz0 dz1 d0 d1 d2 d3 d4 a0 a1 c0 c1 c2 c3 c4 k0 : Nat)
    (hpd : 9 + pdY5 + (pdz0 + pdz1) + (pd0 + pd1 + pd2 + pd3 + pd4) ≤ 72)
    (hY5 : 36 - 2 * k0 ≤ pdY5) (hk0 : k0 ≤ 4)
    (hdeg : 16 ≤ (dz0 + dz1) + (d0 + d1 + d2 + d3 + d4))
    (hz0 : 2 * dz0 + 1 + a0 ≤ pdz0) (hz1 : 2 * dz1 + 1 + a1 ≤ pdz1)
    (hw0 : 2 * d0 + 1 + c0 ≤ pd0) (hw1 : 2 * d1 + 1 + c1 ≤ pd1) (hw2 : 2 * d2 + 1 + c2 ≤ pd2)
    (hw3 : 2 * d3 + c3 ≤ pd3 + 4) (hw4 : 2 * d4 + c4 ≤ pd4 + 4) :
    a0 + a1 + c0 + c1 + c2 + c3 + c4 + 74 ≤ 72 + 2 * k0 := by
  have s1 := Nat.add_le_add hz0 hz1
  have s2 := Nat.add_le_add hw0 (Nat.add_le_add hw1 hw2)
  have s3 := Nat.add_le_add hw3 hw4
  have s := Nat.add_le_add s1 (Nat.add_le_add s2 s3)
  clear hz0 hz1 hw0 hw1 hw2 hw3 hw4 s1 s2 s3
  omega

private lemma h2h3_case2_final
    (dz0 dz1 d0 d1 d2 d3 d4 bz0 bz1 bw0 bw1 bw2 bw3 bw4 k0 : Nat)
    (hk0 : k0 ≤ 4)
    (hdeg0 : 4 * k0 ≤ dz0 + dz1 + d0 + d1 + d2 + d3 + d4)
    (h0 : 2 * dz0 ≤ bz0) (h1 : 2 * dz1 ≤ bz1)
    (h2 : 2 * d0 ≤ 3 * bw0) (h3 : 2 * d1 ≤ 3 * bw1) (h4 : 2 * d2 ≤ 3 * bw2)
    (h5 : d3 ≤ k0 * bw3) (h6 : d4 ≤ k0 * bw4)
    (hbw3 : bw3 ≤ 1) (hbw4 : bw4 ≤ 1)
    (hsum : bz0 + bz1 + bw0 + bw1 + bw2 + bw3 + bw4 + 74 ≤ 72 + 2 * k0) : False := by
  have s01 := Nat.add_le_add h0 h1
  have s234 := Nat.add_le_add h2 (Nat.add_le_add h3 h4)
  have s56 := Nat.add_le_add h5 h6
  clear h0 h1 h2 h3 h4 h5 h6
  have hk : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma h2h3_final
    (pdr pda pdb pd3 pd4 pdz0 pdz1 dr da db d3 d4
     pzr pza pzb pz3 pz4 airz0 airz1 aira airb air3 air4 i0 i1 i2 i3 i4 a55 af5 air5 : Nat)
    (hpd : 9 + 36 + (pdz0 + pdz1) + (pdr + pda + pdb + pd3 + pd4) ≤ 72)
    (hdeg : 16 ≤ dr + da + db + d3 + d4)
    (hdr : dr ≤ 4) (hd3 : d3 ≤ 4) (hd4 : d4 ≤ 4)
    (ha55 : a55 ≤ 6) (hsplit : 16 = 2 * a55 + af5 + air5)
    (hpz : pzr + pza + pzb + pz3 + pz4 = af5)
    (hair : airz0 + airz1 + aira + airb + air3 + air4 = air5)
    (hi : 1 ≤ i0 + i1 + i2 + i3 + i4)
    (hz0 : 1 + airz0 ≤ pdz0) (hz1 : 1 + airz1 ≤ pdz1)
    (hr : dr + 1 + i0 + pzr ≤ pdr)
    (ha : 2 * da + 1 + i1 + pza + aira ≤ pda)
    (hb : 2 * db + 1 + i2 + pzb + airb ≤ pdb)
    (h3 : d3 + i3 + pz3 + air3 ≤ pd3)
    (h4 : d4 + i4 + pz4 + air4 ≤ pd4) : False := by
  have hsum_pd : (dr + da + db + d3 + d4) + (da + db) + 5 + (i0 + i1 + i2 + i3 + i4) +
      (pzr + pza + pzb + pz3 + pz4) + (airz0 + airz1 + aira + airb + air3 + air4) ≤
      (pdz0 + pdz1) + (pdr + pda + pdb + pd3 + pd4) := by
    have h1 := Nat.add_le_add hz0 hz1
    have h2 := Nat.add_le_add hr ha
    have h3' := Nat.add_le_add hb (Nat.add_le_add h3 h4)
    have h4' := Nat.add_le_add h1 (Nat.add_le_add h2 h3')
    clear hz0 hz1 hr ha hb h3 h4 hpd hdeg hdr hd3 hd4 ha55 hsplit hpz hair hi h1 h2 h3'
    omega
  rw [hpz, hair] at hsum_pd
  clear hz0 hz1 hr ha hb h3 h4 hpz hair
  omega

set_option maxHeartbeats 4000000 in
private lemma a0_nY5_ge4 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    (hr6 : ∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0)
    (hY5_ge4 : 4 ≤ (a0_Y5 M c A x).card) : False := by
  let E := remaining M A
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  let Y := nb E x
  have hYcard : Y.card = 6 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  let W := (univ : B) \ insert x Y
  have hWcard : W.card = 5 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hYcard] at h1
    change W.card + 7 = 12 at h1; omega
  obtain ⟨ws, is, Bs, TxL, hws_inj, his_inj, hws_W, hWeq, husedx, hTxL, hTxL_notM, hTxL_ws,
    _, hA_xw, hBs_c, _, _, _⟩ := a0_setup hL hM hc hpos hA hrx hacx htdx
  let AY := a0_AY M c A x
  let Y5 := a0_Y5 M c A x
  change 4 ≤ Y5.card at hY5_ge4
  let Yrest := Y \ Y5
  have hY5_sub : Y5 ⊆ Y := filter_subset _ _
  have hY5_le6 : Y5.card ≤ 6 := hYcard ▸ card_le_card hY5_sub
  have hYrest_card : Yrest.card = 6 - Y5.card := by
    have h1 := card_sdiff_add_card_eq_card hY5_sub
    change Yrest.card + Y5.card = Y.card at h1; omega
  have hux_card : (used c A x).card = 3 := by rw [used_card hc hA x, htdx, hacx]
  have hF0_card : ((univ : Finset I) \ used c A x).card = 4 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    rw [card_univ, Fintype.card_fin, hux_card] at this; omega
  have hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ := fun y hy => no_add hA hmin (mem_nb.mp hy)
  have hF0_sub_Y : ∀ y ∈ Y, (univ : Finset I) \ used c A x ⊆ used c A y := fun y hy col hcol =>
    (mem_union.mp (hfull y hy ▸ mem_univ col)).resolve_left (mem_sdiff.mp hcol).2
  -- Sum of pd M v <= 72
  have hpd72 : ∑ v : V, pd M v ≤ 72 := sum_pd_le_72 hL hM
  have hpdx : pd M x = 9 := by have := residual_split hA x; omega
  -- Partition of univ into {x}, Y5, Yrest, W
  have hsum_pd_part : ∑ v : V, pd M v =
      9 + (∑ y ∈ Y5, pd M y) + (∑ z ∈ Yrest, pd M z) + (∑ w ∈ W, pd M w) := by
    have h1 : Disjoint (insert x Y) W := disjoint_sdiff_self_right
    have hu1 : insert x Y ∪ W = univ := by ext v; simp only [W, mem_union, mem_sdiff, mem_univ, true_and, em]
    have h2 : Disjoint Y5 Yrest := disjoint_sdiff_self_right
    have hu2 : Y5 ∪ Yrest = Y := union_sdiff_of_subset hY5_sub
    rw [← hu1, sum_union h1, sum_insert hxY, ← hu2, sum_union h2, hpdx]; omega
  -- Handshaking for edges from Y5 to Yrest ∪ W
  have hdegY5 : 4 * Y5.card ≤ (∑ z ∈ Yrest, (nb E z ∩ Y5).card) + (∑ w ∈ W, (nb E w ∩ Y5).card) := by
    have hy4 : ∀ y ∈ Y5, 4 ≤ (nb E y ∩ Yrest).card + (nb E y ∩ W).card := by
      intro y hy
      have hry := (a0_y5_props hM hc hA hmin hrx hacx htdx hy).1
      have hsub : nb E y ⊆ insert x ((nb E y ∩ Yrest) ∪ (nb E y ∩ W)) := by
        intro v hv
        by_cases hvx : v = x
        · exact hvx ▸ mem_insert_self _ _
        · apply mem_insert_of_mem
          by_cases hvY : v ∈ Y
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hvY, fun hv5 =>
              a0_y5_indep hM hc hA hmin hrx hacx htdx hy hv5 (mem_nb.mp hv)⟩⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩)
      have hc' := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      rw [nb_card hE2 y] at hc'; change rdeg M A y ≤ _ at hc'; omega
    have hsum := sum_le_sum hy4
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib] at hsum
    have hcomm (S0 : B) : ∑ y ∈ Y5, (nb E y ∩ S0).card = ∑ v ∈ S0, (nb E v ∩ Y5).card := by
      calc ∑ y ∈ Y5, (nb E y ∩ S0).card
          = ∑ y ∈ Y5, ∑ v ∈ S0, if ({y, v} : B) ∈ E then 1 else 0 := sum_congr rfl fun y _ => by
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, mem_filter, mem_nb, and_comm]
        _ = ∑ v ∈ S0, ∑ y ∈ Y5, if ({y, v} : B) ∈ E then 1 else 0 := sum_comm
        _ = ∑ v ∈ S0, (nb E v ∩ Y5).card := sum_congr rfl fun v _ => by
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
    rw [hcomm Yrest, hcomm W] at hsum; exact hsum
  -- Recolorable indices in Fin 3
  let isRec (j : Fin 3) : Prop := ∃ f : I, f ∉ used c A x ∧ f ∉ used c A (ws ⟨j.1, by omega⟩)
  have hrec_card : (univ.filter isRec).card ≤ 1 := by
    by_contra! hgt
    obtain ⟨j1, hj1, j2, hj2, hj12⟩ := one_lt_card.mp hgt
    obtain ⟨f1, hf1x, hf1w⟩ := (mem_filter.mp hj1).2
    obtain ⟨f2, hf2x, hf2w⟩ := (mem_filter.mp hj2).2
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Y5.card)
    have hyY : y ∈ Y := hY5_sub hy
    have hi1 : is j1 ∈ used c A y := a0_recolor_mem hA hmin (hA_xw j1) hf1x hf1w (mem_nb.mp hyY)
    have hi2 : is j2 ∈ used c A y := a0_recolor_mem hA hmin (hA_xw j2) hf2x hf2w (mem_nb.mp hyY)
    have hsub : ({is j1, is j2} : Finset I) ⊆ used c A y ∩ used c A x := by
      intro col hcol
      rcases (show col = is j1 ∨ col = is j2 by simpa using hcol) with rfl | rfl
      · exact mem_inter.mpr ⟨hi1, by rw [husedx]; fin_cases j1 <;> simp⟩
      · exact mem_inter.mpr ⟨hi2, by rw [husedx]; fin_cases j2 <;> simp⟩
    have hc' := (card_le_card hsub).trans (a0_y5_props hM hc hA hmin hrx hacx htdx hy).2.1
    rw [card_pair (his_inj.ne hj12)] at hc'; omega
  -- Helper bounds on vertices of Yrest and W
  have hpd_z (z : V) (hz : z ∈ Yrest) :
      let dz := (nb E z ∩ Y5).card
      1 ≤ pd M z ∧ (0 < dz → dz ≤ 3 ∧ 2 * dz + 3 ≤ pd M z) ∧
      ((∃ y ∈ nb E z ∩ Y5, (used c A y ∩ used c A x).card = 0) → dz ≤ 2 ∧ 2 * dz + 5 ≤ pd M z) := by
    intro dz
    have hzY : z ∈ Y := (mem_sdiff.mp hz).1
    have hxz : x ∈ nb E z := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hzY)
    have hxn5 : x ∉ Y5 := fun h => hxY (hY5_sub h)
    have hrz_ge : 1 + dz ≤ rdeg M A z := by
      have hsub : insert x (nb E z ∩ Y5) ⊆ nb E z := insert_subset hxz inter_subset_left
      have hc' := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hxn5 (mem_inter.mp h).2), nb_card hE2 z] at hc'
      change dz + 1 ≤ rdeg M A z at hc'; omega
    have hsp := residual_split hA z
    have huc := used_card hc hA z
    have hdb := d_bound hM z
    have hru := rdeg_add_used_le_ten hM hc hA z
    refine ⟨by omega, ?_, ?_⟩
    · intro hpos
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      have hy5 := (mem_inter.mp hy).2
      have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
      have hyu := (a0_y5_props hM hc hA hmin hrx hacx htdx hy5).2.1
      have hUsub : used c A x \ (used c A y ∩ used c A x) ⊆ used c A z ∩ used c A x := by
        intro col hcol
        have hc1 := (mem_sdiff.mp hcol).1
        have hny : col ∉ used c A y := fun h => (mem_sdiff.mp hcol).2 (mem_inter.mpr ⟨h, hc1⟩)
        exact mem_inter.mpr ⟨(mem_union.mp (hun ▸ mem_univ col)).resolve_right hny, hc1⟩
      have hU2 : 2 ≤ (used c A z ∩ used c A x).card := by
        have hs := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := used c A y) (s₂ := used c A x))
        have hc' := card_le_card hUsub; omega
      have hdisj : Disjoint (used c A z ∩ used c A x) ((univ : Finset I) \ used c A x) :=
        disjoint_left.mpr fun col h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hu6 : 6 ≤ (used c A z).card := by
        have hsub : (used c A z ∩ used c A x) ∪ ((univ : Finset I) \ used c A x) ⊆ used c A z :=
          union_subset inter_subset_left (hF0_sub_Y z hzY)
        have hc' := card_le_card hsub; rw [card_union_of_disjoint hdisj, hF0_card] at hc'; omega
      omega
    · rintro ⟨y, hy, hy0⟩
      have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
      have hUsub : used c A x ⊆ used c A z := fun col hcol =>
        (mem_union.mp (hun ▸ mem_univ col)).resolve_right fun h =>
          by have : 0 < (used c A y ∩ used c A x).card := card_pos.mpr ⟨col, mem_inter.mpr ⟨h, hcol⟩⟩; omega
      have hu7 : (used c A z).card = 7 := by
        have hsub : used c A x ∪ ((univ : Finset I) \ used c A x) ⊆ used c A z :=
          union_subset hUsub (hF0_sub_Y z hzY)
        have hle := card_le_card hsub
        rw [union_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle
        have hge : (used c A z).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
        omega
      omega
  have hpd_w_nonrec (j : Fin 3) (hnot : ¬ isRec j) :
      let w := ws ⟨j.1, by omega⟩
      let dw := (nb E w ∩ Y5).card
      2 * dw + 1 ≤ pd M w ∧
      (0 < dw → dw ≤ 4) ∧
      ((∃ y ∈ nb E w ∩ Y5, (used c A y ∩ used c A x).card = 0) → dw ≤ 3 ∧ 2 * dw + 3 ≤ pd M w) := by
    intro w dw
    have hF0w : (univ : Finset I) \ used c A x ⊆ used c A w := fun f hf => by
      by_contra hfw; exact hnot ⟨f, (mem_sdiff.mp hf).2, hfw⟩
    have haw1 : 1 ≤ ac A w := card_pos.mpr ⟨_, mem_filter.mpr ⟨hA_xw j, by simp [w]⟩⟩
    have hrw_ge : dw ≤ rdeg M A w :=
      (card_le_card inter_subset_left).trans (nb_card hE2 w).le
    have hsp := residual_split hA w
    have huc := used_card hc hA w
    have hdb := d_bound hM w
    have hru := rdeg_add_used_le_ten hM hc hA w
    have hbase : 2 * dw + 1 ≤ pd M w ∧ (0 < dw → dw ≤ 4) := by
      by_cases hpos : 0 < dw
      · obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hy5 := (mem_inter.mp hy).2
        have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
        have hyu := (a0_y5_props hM hc hA hmin hrx hacx htdx hy5).2.1
        have hUsub : used c A x \ (used c A y ∩ used c A x) ⊆ used c A w ∩ used c A x := by
          intro col hcol
          have hc1 := (mem_sdiff.mp hcol).1
          have hny : col ∉ used c A y := fun h => (mem_sdiff.mp hcol).2 (mem_inter.mpr ⟨h, hc1⟩)
          exact mem_inter.mpr ⟨(mem_union.mp (hun ▸ mem_univ col)).resolve_right hny, hc1⟩
        have hU2 : 2 ≤ (used c A w ∩ used c A x).card := by
          have hs := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := used c A y) (s₂ := used c A x))
          have hc' := card_le_card hUsub; omega
        have hdisj : Disjoint (used c A w ∩ used c A x) ((univ : Finset I) \ used c A x) :=
          disjoint_left.mpr fun col h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hu6 : 6 ≤ (used c A w).card := by
          have hsub : (used c A w ∩ used c A x) ∪ ((univ : Finset I) \ used c A x) ⊆ used c A w :=
            union_subset inter_subset_left hF0w
          have hc' := card_le_card hsub; rw [card_union_of_disjoint hdisj, hF0_card] at hc'; omega
        exact ⟨by omega, fun _ => by omega⟩
      · exact ⟨by omega, fun h => absurd h hpos⟩
    refine ⟨hbase.1, hbase.2, ?_⟩
    rintro ⟨y, hy, hy0⟩
    have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
    have hUsub : used c A x ⊆ used c A w := fun col hcol =>
      (mem_union.mp (hun ▸ mem_univ col)).resolve_right fun h =>
        by have : 0 < (used c A y ∩ used c A x).card := card_pos.mpr ⟨col, mem_inter.mpr ⟨h, hcol⟩⟩; omega
    have hu7 : (used c A w).card = 7 := by
      have hsub : used c A x ∪ ((univ : Finset I) \ used c A x) ⊆ used c A w := union_subset hUsub hF0w
      have hle := card_le_card hsub
      rw [union_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle
      have hge : (used c A w).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
      omega
    omega
  have hpd_w_any (j : Fin 3) :
      let w := ws ⟨j.1, by omega⟩
      (nb E w ∩ Y5).card + 1 ≤ pd M w ∧ (nb E w ∩ Y5).card ≤ Y5.card := by
    intro w
    have haw1 : 1 ≤ ac A w := card_pos.mpr ⟨_, mem_filter.mpr ⟨hA_xw j, by simp [w]⟩⟩
    have hrw_ge : (nb E w ∩ Y5).card ≤ rdeg M A w := (card_le_card inter_subset_left).trans (nb_card hE2 w).le
    have hsp := residual_split hA w
    exact ⟨by omega, card_le_card inter_subset_right⟩
  have hpd_w34 (k : Fin 5) (hk : k = 3 ∨ k = 4) :
      let w := ws k
      let dw := (nb E w ∩ Y5).card
      dw ≤ Y5.card ∧ dw ≤ pd M w ∧ 2 * dw ≤ pd M w + 5 ∧
      ((∃ y ∈ nb E w ∩ Y5, (used c A y ∩ used c A x).card = 0) → 2 * dw ≤ pd M w + 3) := by
    intro w dw
    have hwTxL : w ∈ TxL := by rw [hTxL_ws]; rcases hk with rfl | rfl <;> simp [w]
    have hdbx := a0_d_bound_ex hM hTxL hTxL_notM w
    rw [if_pos hwTxL] at hdbx
    have hsp := residual_split hA w
    have huc := used_card hc hA w
    have hrw_ge : dw ≤ rdeg M A w := (card_le_card inter_subset_left).trans (nb_card hE2 w).le
    have hleY : dw ≤ Y5.card := card_le_card inter_subset_right
    have h2m5 : 2 * dw ≤ pd M w + 5 := by
      by_cases hpos : 0 < dw
      · obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hy5 := (mem_inter.mp hy).2
        have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
        have hyu := (a0_y5_props hM hc hA hmin hrx hacx htdx hy5).2.1
        have hUsub : used c A x \ (used c A y ∩ used c A x) ⊆ used c A w := by
          intro col hcol
          have hc1 := (mem_sdiff.mp hcol).1
          have hny : col ∉ used c A y := fun h => (mem_sdiff.mp hcol).2 (mem_inter.mpr ⟨h, hc1⟩)
          exact (mem_union.mp (hun ▸ mem_univ col)).resolve_right hny
        have hu2 : 2 ≤ (used c A w).card := by
          have hs := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := used c A y) (s₂ := used c A x))
          have hc' := card_le_card hUsub; omega
        omega
      · omega
    refine ⟨hleY, by omega, h2m5, ?_⟩
    rintro ⟨y, hy, hy0⟩
    have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
    have hUsub : used c A x ⊆ used c A w := fun col hcol =>
      (mem_union.mp (hun ▸ mem_univ col)).resolve_right fun h =>
        by have : 0 < (used c A y ∩ used c A x).card := card_pos.mpr ⟨col, mem_inter.mpr ⟨h, hcol⟩⟩; omega
    have hu3 : 3 ≤ (used c A w).card := by rw [← hux_card]; exact card_le_card hUsub
    omega
  -- Helper: expand sum over W as 5 terms
  have hsum_W (f : V → Nat) : ∑ w ∈ W, f w = f (ws 0) + f (ws 1) + f (ws 2) + f (ws 3) + f (ws 4) := by
    dsimp only [W]
    rw [hWeq,
      sum_insert (by simp [hws_inj.ne]),
      sum_insert (by simp [hws_inj.ne]),
      sum_insert (by simp [hws_inj.ne]),
      sum_pair (hws_inj.ne (by decide))]
    omega
  -- Case 1: Y5.card >= 5 (immediate arithmetic contradiction!)
  by_cases hY5_5 : 5 ≤ Y5.card
  · have hsum_Y5 : 7 * Y5.card ≤ ∑ y ∈ Y5, pd M y := by
      calc 7 * Y5.card = ∑ _y ∈ Y5, 7 := by simp [mul_comm]
        _ ≤ ∑ y ∈ Y5, pd M y := sum_le_sum fun y hy => (a0_y5_props hM hc hA hmin hrx hacx htdx hy).2.2.2.1
    have hsum_Yr : 2 * (∑ z ∈ Yrest, (nb E z ∩ Y5).card) + Yrest.card ≤ ∑ z ∈ Yrest, pd M z := by
      have hlhs : 2 * (∑ z ∈ Yrest, (nb E z ∩ Y5).card) + Yrest.card =
          ∑ z ∈ Yrest, (2 * (nb E z ∩ Y5).card + 1) := by
        rw [mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      rw [hlhs]
      refine sum_le_sum fun z hz => ?_
      have h := hpd_z z hz
      by_cases hp : 0 < (nb E z ∩ Y5).card
      · have := h.2.1 hp; omega
      · omega
    have h0a := hpd_w_any 0; have h1a := hpd_w_any 1; have h2a := hpd_w_any 2
    have h3 := hpd_w34 3 (Or.inl rfl); have h4 := hpd_w34 4 (Or.inr rfl)
    have hW_pd : ∑ w ∈ W, pd M w = pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4) := hsum_W _
    have hW_d : ∑ w ∈ W, (nb E w ∩ Y5).card =
        (nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card +
        (nb E (ws 3) ∩ Y5).card + (nb E (ws 4) ∩ Y5).card := hsum_W _
    -- At least two of {0,1,2} are non-recolorable
    have htwo : (¬ isRec 0 ∧ ¬ isRec 1) ∨ (¬ isRec 0 ∧ ¬ isRec 2) ∨ (¬ isRec 1 ∧ ¬ isRec 2) := by
      by_contra h
      push_neg at h
      by_cases h0 : isRec 0
      · by_cases h1 : isRec 1
        · have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆ univ.filter isRec := by
            intro j hj; rcases (show j = 0 ∨ j = 1 by simpa using hj) with rfl | rfl <;> simp [h0, h1]
          have := card_le_card hsub; rw [card_pair (by decide)] at this; omega
        · have h2 := h.2.2 h1
          have hsub : ({(0 : Fin 3), 2} : Finset (Fin 3)) ⊆ univ.filter isRec := by
            intro j hj; rcases (show j = 0 ∨ j = 2 by simpa using hj) with rfl | rfl <;> simp [h0, h2]
          have := card_le_card hsub; rw [card_pair (by decide)] at this; omega
      · have h1 := h.1 h0; have h2 := h.2.1 h0
        have hsub : ({(1 : Fin 3), 2} : Finset (Fin 3)) ⊆ univ.filter isRec := by
          intro j hj; rcases (show j = 1 ∨ j = 2 by simpa using hj) with rfl | rfl <;> simp [h1, h2]
        have := card_le_card hsub; rw [card_pair (by decide)] at this; omega
    have hpd72' : 9 + (∑ y ∈ Y5, pd M y) + (∑ z ∈ Yrest, pd M z) +
        (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) ≤ 72 := by
      rw [← hW_pd, ← hsum_pd_part]; exact hpd72
    have hdegY5' : 4 * Y5.card ≤ (∑ z ∈ Yrest, (nb E z ∩ Y5).card) +
        ((nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card +
         (nb E (ws 3) ∩ Y5).card + (nb E (ws 4) ∩ Y5).card) := by
      rw [← hW_d]; exact hdegY5
    rcases htwo with ⟨hn0, hn1⟩ | ⟨hn0, hn2⟩ | ⟨hn1, hn2⟩
    · have q0 := hpd_w_nonrec 0 hn0; have q1 := hpd_w_nonrec 1 hn1
      exact h2h3_case1 Y5.card Yrest.card (∑ y ∈ Y5, pd M y) (∑ z ∈ Yrest, pd M z)
        (pd M (ws 0)) (pd M (ws 1)) (pd M (ws 2)) (pd M (ws 3)) (pd M (ws 4))
        (∑ z ∈ Yrest, (nb E z ∩ Y5).card) (nb E (ws 0) ∩ Y5).card (nb E (ws 1) ∩ Y5).card
        (nb E (ws 2) ∩ Y5).card (nb E (ws 3) ∩ Y5).card (nb E (ws 4) ∩ Y5).card
        hY5_5 (by omega) hpd72' hdegY5' hsum_Y5 hsum_Yr q0.1 q1.1 h2a.1 h2a.2 h3.2.2.1 h4.2.2.1
    · have q0 := hpd_w_nonrec 0 hn0; have q2 := hpd_w_nonrec 2 hn2
      exact h2h3_case1 Y5.card Yrest.card (∑ y ∈ Y5, pd M y) (∑ z ∈ Yrest, pd M z)
        (pd M (ws 0)) (pd M (ws 2)) (pd M (ws 1)) (pd M (ws 3)) (pd M (ws 4))
        (∑ z ∈ Yrest, (nb E z ∩ Y5).card) (nb E (ws 0) ∩ Y5).card (nb E (ws 2) ∩ Y5).card
        (nb E (ws 1) ∩ Y5).card (nb E (ws 3) ∩ Y5).card (nb E (ws 4) ∩ Y5).card
        hY5_5 (by omega) (by rw [show pd M (ws 0) + pd M (ws 2) + pd M (ws 1) = pd M (ws 0) + pd M (ws 1) + pd M (ws 2) by omega]; exact hpd72')
        (by rw [show (nb E (ws 0) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card = (nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card by omega]; exact hdegY5')
        hsum_Y5 hsum_Yr q0.1 q2.1 h1a.1 h1a.2 h3.2.2.1 h4.2.2.1
    · have q1 := hpd_w_nonrec 1 hn1; have q2 := hpd_w_nonrec 2 hn2
      exact h2h3_case1 Y5.card Yrest.card (∑ y ∈ Y5, pd M y) (∑ z ∈ Yrest, pd M z)
        (pd M (ws 1)) (pd M (ws 2)) (pd M (ws 0)) (pd M (ws 3)) (pd M (ws 4))
        (∑ z ∈ Yrest, (nb E z ∩ Y5).card) (nb E (ws 1) ∩ Y5).card (nb E (ws 2) ∩ Y5).card
        (nb E (ws 0) ∩ Y5).card (nb E (ws 3) ∩ Y5).card (nb E (ws 4) ∩ Y5).card
        hY5_5 (by omega) (by rw [show pd M (ws 1) + pd M (ws 2) + pd M (ws 0) = pd M (ws 0) + pd M (ws 1) + pd M (ws 2) by omega]; exact hpd72')
        (by rw [show (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card + (nb E (ws 0) ∩ Y5).card = (nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card by omega]; exact hdegY5')
        hsum_Y5 hsum_Yr q1.1 q2.1 h0a.1 h0a.2 h3.2.2.1 h4.2.2.1
  -- Now Y5.card = 4 and Yrest.card = 2!
  have hY5_4 : Y5.card = 4 := by omega
  have hYrest_2 : Yrest.card = 2 := by omega
  obtain ⟨z0, z1, hz01, hYr_eq⟩ := card_eq_two.mp hYrest_2
  have hz0 : z0 ∈ Yrest := by rw [hYr_eq]; simp
  have hz1 : z1 ∈ Yrest := by rw [hYr_eq]; simp
  have hYr_pd : ∑ z ∈ Yrest, pd M z = pd M z0 + pd M z1 := by rw [hYr_eq, sum_pair hz01]
  have hYr_d : ∑ z ∈ Yrest, (nb E z ∩ Y5).card = (nb E z0 ∩ Y5).card + (nb E z1 ∩ Y5).card := by
    rw [hYr_eq, sum_pair hz01]
  have hW_pd : ∑ w ∈ W, pd M w = pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4) := hsum_W _
  have hW_d : ∑ w ∈ W, (nb E w ∩ Y5).card =
      (nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card +
      (nb E (ws 3) ∩ Y5).card + (nb E (ws 4) ∩ Y5).card := hsum_W _
  -- Split by recW.card = 0 vs recW.card = 1
  by_cases hrec0 : (univ.filter isRec).card = 0
  · -- Case 2: Y5.card = 4, nB = 0
    have hnotRec : ∀ j : Fin 3, ¬ isRec j := fun j hj => by
      have : 0 < (univ.filter isRec).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩; omega
    let Y5_0 := Y5.filter fun y => (used c A y ∩ used c A x).card = 0
    let Y5_1 := Y5 \ Y5_0
    let k0 := Y5_0.card
    have hk0_le : k0 ≤ 4 := hY5_4 ▸ card_le_card (filter_subset _ _)
    have hsum_Y5 : 36 - 2 * k0 ≤ ∑ y ∈ Y5, pd M y := by
      have hdisj : Disjoint Y5_0 Y5_1 := disjoint_sdiff_self_right
      have hun : Y5_0 ∪ Y5_1 = Y5 := union_sdiff_of_subset (filter_subset _ _)
      have hc1 : Y5_1.card = 4 - k0 := by
        have h1 := card_sdiff_add_card_eq_card (filter_subset (fun y => (used c A y ∩ used c A x).card = 0) Y5)
        change Y5_1.card + k0 = Y5.card at h1; omega
      rw [← hun, sum_union hdisj]
      have h0 : 7 * k0 ≤ ∑ y ∈ Y5_0, pd M y := by
        calc 7 * k0 = ∑ _y ∈ Y5_0, 7 := by simp [k0, mul_comm]
          _ ≤ ∑ y ∈ Y5_0, pd M y := sum_le_sum fun y hy => (a0_y5_props hM hc hA hmin hrx hacx htdx (mem_filter.mp hy).1).2.2.2.1
      have h1 : 9 * Y5_1.card ≤ ∑ y ∈ Y5_1, pd M y := by
        calc 9 * Y5_1.card = ∑ _y ∈ Y5_1, 9 := by simp [mul_comm]
          _ ≤ ∑ y ∈ Y5_1, pd M y := sum_le_sum fun y hy => by
            have hy5 : y ∈ Y5 := (mem_sdiff.mp hy).1
            have hyne : (used c A y ∩ used c A x).card ≠ 0 := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hy5, h⟩)
            have hp := a0_y5_props hM hc hA hmin hrx hacx htdx hy5
            have hdisjF : Disjoint (used c A y ∩ used c A x) ((univ : Finset I) \ used c A x) :=
              disjoint_left.mpr fun col ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
            have hu5 : 5 ≤ (used c A y).card := by
              have hsub : (used c A y ∩ used c A x) ∪ ((univ : Finset I) \ used c A x) ⊆ used c A y :=
                union_subset inter_subset_left (hF0_sub_Y y (hY5_sub hy5))
              have hc' := card_le_card hsub; rw [card_union_of_disjoint hdisjF, hF0_card] at hc'; omega
            have hsp := residual_split hA y; have huc := used_card hc hA y; have hdb := d_bound hM y
            omega
      omega
    -- Handshaking for Y5_0
    have hdeg0 : 4 * k0 ≤ (nb E z0 ∩ Y5_0).card + (nb E z1 ∩ Y5_0).card +
        (nb E (ws 0) ∩ Y5_0).card + (nb E (ws 1) ∩ Y5_0).card + (nb E (ws 2) ∩ Y5_0).card +
        (nb E (ws 3) ∩ Y5_0).card + (nb E (ws 4) ∩ Y5_0).card := by
      have hy4 : ∀ y ∈ Y5_0, 4 ≤ (nb E y ∩ Yrest).card + (nb E y ∩ W).card := by
        intro y hy
        have hy5 := (mem_filter.mp hy).1
        have hry := (a0_y5_props hM hc hA hmin hrx hacx htdx hy5).1
        have hsub : nb E y ⊆ insert x ((nb E y ∩ Yrest) ∪ (nb E y ∩ W)) := by
          intro v hv
          by_cases hvx : v = x
          · exact hvx ▸ mem_insert_self _ _
          · apply mem_insert_of_mem
            by_cases hvY : v ∈ Y
            · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hvY, fun hv5 =>
                a0_y5_indep hM hc hA hmin hrx hacx htdx hy5 hv5 (mem_nb.mp hv)⟩⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩⟩)
        have hc' := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
        rw [nb_card hE2 y] at hc'; change rdeg M A y ≤ _ at hc'; omega
      have hsum := sum_le_sum hy4
      rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib] at hsum
      have hcomm (S0 : B) : ∑ y ∈ Y5_0, (nb E y ∩ S0).card = ∑ v ∈ S0, (nb E v ∩ Y5_0).card := by
        calc ∑ y ∈ Y5_0, (nb E y ∩ S0).card
            = ∑ y ∈ Y5_0, ∑ v ∈ S0, if ({y, v} : B) ∈ E then 1 else 0 := sum_congr rfl fun y _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, mem_filter, mem_nb, and_comm]
          _ = ∑ v ∈ S0, ∑ y ∈ Y5_0, if ({y, v} : B) ∈ E then 1 else 0 := sum_comm
          _ = ∑ v ∈ S0, (nb E v ∩ Y5_0).card := sum_congr rfl fun v _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
      rw [hcomm Yrest, hcomm W, hYr_eq, sum_pair hz01, hsum_W] at hsum; omega
    -- Extract bonus per vertex from Y5_0 neighbors
    have hbz (z : V) (hz : z ∈ Yrest) :
        let d0 := (nb E z ∩ Y5_0).card
        d0 ≤ k0 ∧ d0 ≤ 2 ∧
        2 * (nb E z ∩ Y5).card + 1 + (if 0 < d0 then 4 else 0) ≤ pd M z := by
      intro d0
      have h := hpd_z z hz
      have hle_k : d0 ≤ k0 := card_le_card inter_subset_right
      have hle_d : d0 ≤ (nb E z ∩ Y5).card := card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
      by_cases hpos : 0 < d0
      · obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hy5 := (mem_filter.mp (mem_inter.mp hy).2).1
        have hy0 := (mem_filter.mp (mem_inter.mp hy).2).2
        have h5 := h.2.2 ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, hy5⟩, hy0⟩
        exact ⟨hle_k, by omega, by simp [hpos]; omega⟩
      · have hpos' : ¬ (0 < d0) := hpos
        by_cases hp : 0 < (nb E z ∩ Y5).card
        · have := h.2.1 hp; exact ⟨hle_k, by omega, by simp [hpos']; omega⟩
        · exact ⟨hle_k, by omega, by simp [hpos']; omega⟩
    have hbw (j : Fin 3) :
        let w := ws ⟨j.1, by omega⟩
        let d0 := (nb E w ∩ Y5_0).card
        d0 ≤ k0 ∧ d0 ≤ 3 ∧
        2 * (nb E w ∩ Y5).card + 1 + (if 0 < d0 then 2 else 0) ≤ pd M w := by
      intro w d0
      have h := hpd_w_nonrec j (hnotRec j)
      have hle_k : d0 ≤ k0 := card_le_card inter_subset_right
      have hle_d : d0 ≤ (nb E w ∩ Y5).card := card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
      by_cases hpos : 0 < d0
      · obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hy5 := (mem_filter.mp (mem_inter.mp hy).2).1
        have hy0 := (mem_filter.mp (mem_inter.mp hy).2).2
        have h3 := h.2.2 ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, hy5⟩, hy0⟩
        change (nb E w ∩ Y5).card ≤ 3 ∧ 2 * (nb E w ∩ Y5).card + 3 ≤ pd M w at h3
        exact ⟨hle_k, by omega, by simp [hpos]; omega⟩
      · exact ⟨hle_k, by omega, by simp [hpos]; exact h.1⟩
    have hbw34 (k : Fin 5) (hk : k = 3 ∨ k = 4) :
        let w := ws k
        let d0 := (nb E w ∩ Y5_0).card
        d0 ≤ k0 ∧
        2 * (nb E w ∩ Y5).card + (if 0 < d0 then 1 else 0) ≤ pd M w + 4 := by
      intro w d0
      have h := hpd_w34 k hk
      have hle_k : d0 ≤ k0 := card_le_card inter_subset_right
      by_cases hpos : 0 < d0
      · obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hy5 := (mem_filter.mp (mem_inter.mp hy).2).1
        have hy0 := (mem_filter.mp (mem_inter.mp hy).2).2
        have h3 := h.2.2.2 ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, hy5⟩, hy0⟩
        exact ⟨hle_k, by simp [hpos]; omega⟩
      · have hle4 : (nb E w ∩ Y5).card ≤ 4 := hY5_4 ▸ h.1
        have hlepd : (nb E w ∩ Y5).card ≤ pd M w := h.2.1
        exact ⟨hle_k, by simp [hpos]; omega⟩
    have hz0b := hbz z0 hz0; have hz1b := hbz z1 hz1
    have hw0b := hbw 0; have hw1b := hbw 1; have hw2b := hbw 2
    change (nb E (ws 0) ∩ Y5_0).card ≤ k0 ∧ (nb E (ws 0) ∩ Y5_0).card ≤ 3 ∧ _ at hw0b
    change (nb E (ws 1) ∩ Y5_0).card ≤ k0 ∧ (nb E (ws 1) ∩ Y5_0).card ≤ 3 ∧ _ at hw1b
    change (nb E (ws 2) ∩ Y5_0).card ≤ k0 ∧ (nb E (ws 2) ∩ Y5_0).card ≤ 3 ∧ _ at hw2b
    have hw3b := hbw34 3 (Or.inl rfl); have hw4b := hbw34 4 (Or.inr rfl)
    -- Use opaque bonus variables so omega never splits 7 ifs!
    let b_z0 := if 0 < (nb E z0 ∩ Y5_0).card then 4 else 0
    let b_z1 := if 0 < (nb E z1 ∩ Y5_0).card then 4 else 0
    let b_w0 := if 0 < (nb E (ws 0) ∩ Y5_0).card then 2 else 0
    let b_w1 := if 0 < (nb E (ws 1) ∩ Y5_0).card then 2 else 0
    let b_w2 := if 0 < (nb E (ws 2) ∩ Y5_0).card then 2 else 0
    let b_w3 := if 0 < (nb E (ws 3) ∩ Y5_0).card then 1 else 0
    let b_w4 := if 0 < (nb E (ws 4) ∩ Y5_0).card then 1 else 0
    have hb_sum : b_z0 + b_z1 + b_w0 + b_w1 + b_w2 + b_w3 + b_w4 + 74 ≤ 72 + 2 * k0 := by
      have hpd72' : 9 + (∑ y ∈ Y5, pd M y) + (pd M z0 + pd M z1) +
          (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) ≤ 72 := by
        rw [← hYr_pd, ← hW_pd, ← hsum_pd_part]; exact hpd72
      have hdegY5' : 16 ≤ ((nb E z0 ∩ Y5).card + (nb E z1 ∩ Y5).card) +
          ((nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card +
           (nb E (ws 3) ∩ Y5).card + (nb E (ws 4) ∩ Y5).card) := by
        rw [← hYr_d, ← hW_d]; rw [hY5_4] at hdegY5; exact hdegY5
      exact h2h3_case2_step (∑ y ∈ Y5, pd M y) (pd M z0) (pd M z1)
        (pd M (ws 0)) (pd M (ws 1)) (pd M (ws 2)) (pd M (ws 3)) (pd M (ws 4))
        (nb E z0 ∩ Y5).card (nb E z1 ∩ Y5).card (nb E (ws 0) ∩ Y5).card (nb E (ws 1) ∩ Y5).card
        (nb E (ws 2) ∩ Y5).card (nb E (ws 3) ∩ Y5).card (nb E (ws 4) ∩ Y5).card
        b_z0 b_z1 b_w0 b_w1 b_w2 b_w3 b_w4 k0
        hpd72' hsum_Y5 hk0_le hdegY5' hz0b.2.2 hz1b.2.2 hw0b.2.2 hw1b.2.2 hw2b.2.2 hw3b.2 hw4b.2
    have hlin_z0 : 2 * (nb E z0 ∩ Y5_0).card ≤ b_z0 := by dsimp only [b_z0]; split_ifs <;> omega
    have hlin_z1 : 2 * (nb E z1 ∩ Y5_0).card ≤ b_z1 := by dsimp only [b_z1]; split_ifs <;> omega
    have hlin_w0 : 2 * (nb E (ws 0) ∩ Y5_0).card ≤ 3 * b_w0 := by dsimp only [b_w0]; split_ifs <;> omega
    have hlin_w1 : 2 * (nb E (ws 1) ∩ Y5_0).card ≤ 3 * b_w1 := by dsimp only [b_w1]; split_ifs <;> omega
    have hlin_w2 : 2 * (nb E (ws 2) ∩ Y5_0).card ≤ 3 * b_w2 := by dsimp only [b_w2]; split_ifs <;> omega
    have hlin_w3 : (nb E (ws 3) ∩ Y5_0).card ≤ k0 * b_w3 := by
      dsimp only [b_w3]; split_ifs
      · simpa using hw3b.1
      · omega
    have hlin_w4 : (nb E (ws 4) ∩ Y5_0).card ≤ k0 * b_w4 := by
      dsimp only [b_w4]; split_ifs
      · simpa using hw4b.1
      · omega
    have hbw3_le1 : b_w3 ≤ 1 := by dsimp only [b_w3]; split_ifs <;> omega
    have hbw4_le1 : b_w4 ≤ 1 := by dsimp only [b_w4]; split_ifs <;> omega
    exact h2h3_case2_final
      (nb E z0 ∩ Y5_0).card (nb E z1 ∩ Y5_0).card
      (nb E (ws 0) ∩ Y5_0).card (nb E (ws 1) ∩ Y5_0).card (nb E (ws 2) ∩ Y5_0).card
      (nb E (ws 3) ∩ Y5_0).card (nb E (ws 4) ∩ Y5_0).card
      b_z0 b_z1 b_w0 b_w1 b_w2 b_w3 b_w4 k0
      hk0_le hdeg0 hlin_z0 hlin_z1 hlin_w0 hlin_w1 hlin_w2 hlin_w3 hlin_w4 hbw3_le1 hbw4_le1 hb_sum
  · -- Case 3: Y5.card = 4, nB = 1
    have hrec1 : (univ.filter isRec).card = 1 := by omega
    obtain ⟨r, hr_eq⟩ := card_eq_one.mp hrec1
    have hrec_r : isRec r := (mem_filter.mp (hr_eq ▸ mem_singleton_self r)).2
    have hnot_other : ∀ j : Fin 3, j ≠ r → ¬ isRec j := fun j hjr hj =>
      hjr (mem_singleton.mp (hr_eq ▸ mem_filter.mpr ⟨mem_univ j, hj⟩))
    obtain ⟨fr, hfrx, hfrw⟩ := hrec_r
    let ir := is r
    let wr := ws ⟨r.1, by omega⟩
    -- Every y in Y has ir in used(y)
    have hir_Y : ∀ y ∈ Y, ir ∈ used c A y := fun y hy => a0_recolor_mem hA hmin (hA_xw r) hfrx hfrw (mem_nb.mp hy)
    -- Every y in Y5 has rdeg=5, |used|=5, used = insert ir F0, ac=4, pd=9!
    have hY5_exact : ∀ y ∈ Y5,
        rdeg M A y = 5 ∧ (used c A y).card = 5 ∧
        used c A y = insert ir ((univ : Finset I) \ used c A x) ∧
        ac A y = 4 ∧ pd M y = 9 := by
      intro y hy
      have hyY := hY5_sub hy
      have hp := a0_y5_props hM hc hA hmin hrx hacx htdx hy
      have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
      have hsub : insert ir ((univ : Finset I) \ used c A x) ⊆ used c A y :=
        insert_subset (hir_Y y hyY) (hF0_sub_Y y hyY)
      have hcard5 : (insert ir ((univ : Finset I) \ used c A x)).card = 5 := by
        rw [card_insert_of_notMem (by simp [hir_U]), hF0_card]
      have hu5 : 5 ≤ (used c A y).card := hcard5 ▸ card_le_card hsub
      have hru := rdeg_add_used_le_ten hM hc hA y
      have huc := used_card hc hA y
      have hsp := residual_split hA y
      have hdb := d_bound hM y
      have hpd9 := pd_le_nine hM y
      have heq : used c A y = insert ir ((univ : Finset I) \ used c A x) :=
        (eq_of_subset_of_card_le hsub (by omega)).symm
      exact ⟨by omega, by omega, heq, by omega, by omega⟩
    have hsum_Y5_pd : ∑ y ∈ Y5, pd M y = 36 := by
      calc ∑ y ∈ Y5, pd M y = ∑ _y ∈ Y5, 9 := sum_congr rfl fun y hy => (hY5_exact y hy).2.2.2.2
        _ = 36 := by simp [hY5_4]
    have hsum_Y5_ac : ∑ y ∈ Y5, ac A y = 16 := by
      calc ∑ y ∈ Y5, ac A y = ∑ _y ∈ Y5, 4 := sum_congr rfl fun y hy => (hY5_exact y hy).2.2.2.1
        _ = 16 := by simp [hY5_4]
    -- For any z in Yrest with dz > 0: used(z) = univ, so dz <= 2 and 2*dz + 5 <= pd M z!
    have hz_strong (z : V) (hz : z ∈ Yrest) (hpos : 0 < (nb E z ∩ Y5).card) :
        2 * (nb E z ∩ Y5).card + 5 ≤ pd M z := by
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      have hy5 := (mem_inter.mp hy).2
      have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
      have hyU := (hY5_exact y hy5).2.2.1
      have hzY := (mem_sdiff.mp hz).1
      have hu_univ : used c A z = univ := by
        ext col; simp only [mem_univ, iff_true]
        by_cases hcU : col ∈ used c A x
        · by_cases hcir : col = ir
          · exact hcir ▸ hir_Y z hzY
          · have hny : col ∉ used c A y := by rw [hyU]; simp [hcir, hcU]
            exact (mem_union.mp (hun ▸ mem_univ col)).resolve_right hny
        · exact hF0_sub_Y z hzY (mem_sdiff.mpr ⟨mem_univ col, hcU⟩)
      have hu7 : (used c A z).card = 7 := by rw [hu_univ, card_univ, Fintype.card_fin]
      have hxz : x ∈ nb E z := mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hzY)
      have hxn5 : x ∉ Y5 := fun h => hxY (hY5_sub h)
      have hrz_ge : 1 + (nb E z ∩ Y5).card ≤ rdeg M A z := by
        have hsub : insert x (nb E z ∩ Y5) ⊆ nb E z := insert_subset hxz inter_subset_left
        have hc' := card_le_card hsub
        rw [card_insert_of_notMem (fun h => hxn5 (mem_inter.mp h).2), nb_card hE2 z] at hc'
        change (nb E z ∩ Y5).card + 1 ≤ rdeg M A z at hc'; omega
      have hsp := residual_split hA z; have huc := used_card hc hA z; have hdb := d_bound hM z
      omega
    -- Pick the two non-rec indices a, b in Fin 3 \ {r}
    have hex_ab : ∃ a b : Fin 3, a ≠ b ∧ a ≠ r ∧ b ≠ r ∧
        ∀ f : Fin 3 → Nat, f 0 + f 1 + f 2 = f r + f a + f b := by
      fin_cases r
      · exact ⟨1, 2, by decide, by decide, by decide, fun f => by show f 0 + f 1 + f 2 = f 0 + f 1 + f 2; omega⟩
      · exact ⟨0, 2, by decide, by decide, by decide, fun f => by show f 0 + f 1 + f 2 = f 1 + f 0 + f 2; omega⟩
      · exact ⟨0, 1, by decide, by decide, by decide, fun f => by show f 0 + f 1 + f 2 = f 2 + f 0 + f 1; omega⟩
    obtain ⟨ja, jb, hjab, hjar, hjbr, hsum3⟩ := hex_ab
    let wa := ws ⟨ja.1, by have := ja.2; omega⟩
    let wb := ws ⟨jb.1, by have := jb.2; omega⟩
    have hwa_nr := hpd_w_nonrec ja (hnot_other ja hjar)
    have hwb_nr := hpd_w_nonrec jb (hnot_other jb hjbr)
    have hwr_a := hpd_w_any r
    have h3 := hpd_w34 3 (Or.inl rfl); have h4 := hpd_w34 4 (Or.inr rfl)
    have hz0p := hpd_z z0 hz0; have hz1p := hpd_z z1 hz1
    have hW_pd' : ∑ w ∈ W, pd M w = pd M wr + pd M wa + pd M wb + pd M (ws 3) + pd M (ws 4) := by
      have h := hsum3 (fun j => pd M (ws ⟨j.1, by have := j.2; omega⟩))
      change pd M (ws 0) + pd M (ws 1) + pd M (ws 2) = pd M wr + pd M wa + pd M wb at h
      omega
    have hW_d' : ∑ w ∈ W, (nb E w ∩ Y5).card =
        (nb E wr ∩ Y5).card + (nb E wa ∩ Y5).card + (nb E wb ∩ Y5).card +
        (nb E (ws 3) ∩ Y5).card + (nb E (ws 4) ∩ Y5).card := by
      have h := hsum3 (fun j => (nb E (ws ⟨j.1, by have := j.2; omega⟩) ∩ Y5).card)
      change (nb E (ws 0) ∩ Y5).card + (nb E (ws 1) ∩ Y5).card + (nb E (ws 2) ∩ Y5).card =
        (nb E wr ∩ Y5).card + (nb E wa ∩ Y5).card + (nb E wb ∩ Y5).card at h
      rw [hW_d, h]
    have hwa1 : 2 * (nb E wa ∩ Y5).card + 1 ≤ pd M wa := hwa_nr.1
    have hwb1 : 2 * (nb E wb ∩ Y5).card + 1 ≤ pd M wb := hwb_nr.1
    have hwr1 : (nb E wr ∩ Y5).card + 1 ≤ pd M wr := hwr_a.1
    have hwr2 : (nb E wr ∩ Y5).card ≤ 4 := hY5_4 ▸ hwr_a.2
    have h3_le : 2 * (nb E (ws 3) ∩ Y5).card ≤ pd M (ws 3) + 4 := by
      have := h3.1; have := h3.2.1; omega
    have h4_le : 2 * (nb E (ws 4) ∩ Y5).card ≤ pd M (ws 4) + 4 := by
      have := h4.1; have := h4.2.1; omega
    -- First deduce dz0 = 0 and dz1 = 0!
    have hdz0 : (nb E z0 ∩ Y5).card = 0 := by
      by_contra hne
      have hz0s := hz_strong z0 hz0 (by omega)
      have hz1b : 2 * (nb E z1 ∩ Y5).card + 1 ≤ pd M z1 := by
        by_cases h1 : 0 < (nb E z1 ∩ Y5).card
        · have := hz1p.2.1 h1; omega
        · have := hz1p.1; omega
      omega
    have hdz1 : (nb E z1 ∩ Y5).card = 0 := by
      by_contra hne
      have hz1s := hz_strong z1 hz1 (by omega)
      have hz0b : 2 * (nb E z0 ∩ Y5).card + 1 ≤ pd M z0 := by
        have := hz0p.1; omega
      omega
    -- Partition A-edges touching Y5 into:
    -- (1) A55: both endpoints in Y5 (at most c2(4) = 6!)
    -- (2) AF5W: color in F0, one endpoint in Y5 and one in W
    -- (3) Air5O: color = ir, one endpoint in Y5 and one in V \ Y5 (at most 3!)
    let A5 := A.filter fun p => (p.1 ∩ Y5).Nonempty
    let A55 := A5.filter fun p => p.1 ⊆ Y5
    let AF5W := A5.filter fun p => p.2 ∉ used c A x ∧ ¬ (p.1 ⊆ Y5)
    let Air5O := A5.filter fun p => p.2 = ir ∧ ¬ (p.1 ⊆ Y5)
    -- Every p in A5 has p.2 in F0 ∪ {ir}
    have hA5_col (p : Entry) (hp : p ∈ A5) : p.2 ∉ used c A x ∨ p.2 = ir := by
      obtain ⟨hpA, y, hy⟩ := mem_filter.mp hp
      have hpU : p.2 ∈ used c A y := mem_union_right _ (mem_pc.mpr ⟨p, hpA, (mem_inter.mp hy).1, rfl⟩)
      rw [(hY5_exact y (mem_inter.mp hy).2).2.2.1] at hpU
      rcases mem_insert.mp hpU with h | h
      · exact Or.inr h
      · exact Or.inl (mem_sdiff.mp h).2
    -- Every p in AF5W has one endpoint in Y5 and one in W!
    have hAF5W_end (p : Entry) (hp : p ∈ AF5W) :
        ∃ y ∈ Y5, ∃ w ∈ W, p.1 = {y, w} := by
      obtain ⟨hp5, hpcol, hnsub⟩ := mem_filter.mp hp
      obtain ⟨hpA, y, hy⟩ := mem_filter.mp hp5
      have hyP := (mem_inter.mp hy).1; have hy5 := (mem_inter.mp hy).2
      obtain ⟨v, hvy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
      have hv_not5 : v ∉ Y5 := fun hv5 => hnsub (fun u hu => by
        rw [hpeq] at hu; rcases (show u = y ∨ u = v by simpa using hu) with rfl | rfl <;> assumption)
      have hvx : v ≠ x := fun h => hpcol (h ▸ mem_union_right _ (mem_pc.mpr ⟨p, hpA, by simp [hpeq], rfl⟩))
      have hv_notY : v ∉ Y := fun hvY => by
        have hpAY : p ∈ AY := mem_filter.mpr ⟨hpA, hpcol, fun u hu => by
          rw [hpeq] at hu; rcases (show u = y ∨ u = v by simpa using hu) with rfl | rfl; exact hY5_sub hy5; exact hvY⟩
        exact hv_not5 (mem_filter.mpr ⟨hvY, p, hpAY, by simp [hpeq]⟩)
      exact ⟨y, hy5, v, mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hv_notY]⟩, hpeq⟩
    -- Every p in Air5O has one endpoint in Y5 and one in (W \ {wr}) ∪ Yrest!
    have hAir5O_end (p : Entry) (hp : p ∈ Air5O) :
        ∃ y ∈ Y5, ∃ v ∈ (W \ {wr}) ∪ Yrest, p.1 = {y, v} := by
      obtain ⟨hp5, hpir, hnsub⟩ := mem_filter.mp hp
      obtain ⟨hpA, y, hy⟩ := mem_filter.mp hp5
      have hyP := (mem_inter.mp hy).1; have hy5 := (mem_inter.mp hy).2
      obtain ⟨v, hvy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyP
      have hv_not5 : v ∉ Y5 := fun hv5 => hnsub (fun u hu => by
        rw [hpeq] at hu; rcases (show u = y ∨ u = v by simpa using hu) with rfl | rfl <;> assumption)
      have hp_ne_xwr : p ≠ (({x, wr} : B), ir) := fun h => by
        have hx5 : x ∈ Y5 := by
          have : y ∈ ({x, wr} : B) := by rw [h] at hyP; exact hyP
          rcases (show y = x ∨ y = wr by simpa using this) with rfl | rfl
          · exact hy5
          · exact absurd (hY5_sub hy5) (fun hY => (mem_sdiff.mp (hws_W ⟨r.1, by omega⟩)).2 (mem_insert_of_mem hY))
        exact hxY (hY5_sub hx5)
      have hdisj_xwr := (hA.2 p hpA _ (hA_xw r) hp_ne_xwr).2 hpir
      have hvx : v ≠ x := fun h => disjoint_left.mp hdisj_xwr (by simp [hpeq] : v ∈ p.1) (by simp [h])
      have hvwr : v ≠ wr := fun h => disjoint_left.mp hdisj_xwr (by simp [hpeq] : v ∈ p.1) (by simp [h, wr])
      by_cases hvY : v ∈ Y
      · exact ⟨y, hy5, v, mem_union_right _ (mem_sdiff.mpr ⟨hvY, hv_not5⟩), hpeq⟩
      · exact ⟨y, hy5, v, mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, by simp [hvx, hvY]⟩, by simp [hvwr]⟩), hpeq⟩
    -- Bounds: A55.card <= 6, Air5O.card <= 3, 16 = 2*A55.card + AF5W.card + Air5O.card
    have hA55_le6 : A55.card ≤ 6 := by
      have hch : (Y5.powersetCard 2).card = 6 := by rw [card_powersetCard, hY5_4]; decide
      rw [← hch]
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp; exact mem_powersetCard.mpr ⟨(mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1⟩
      · intro p hp q hq heq; by_contra hne
        exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).1 heq
    have hAir5O_le3 : Air5O.card ≤ 3 := by
      -- Every p in Air5O is disjoint from {x, wr} and from (Bs r).1, and pairwise disjoint!
      let Br := (Bs r).1
      have hBr_card : 3 ≤ Br.card := (mem_filter.mp (Bs r).2).2
      have hBr_disj : Disjoint ({x, wr} : B) Br := ((hA.1 _ (hA_xw r)).2 (Bs r) (hBs_c r)).symm
      have hxwr_ne : x ≠ wr := fun h => (mem_sdiff.mp (hws_W ⟨r.1, by omega⟩)).2 (by change wr ∈ _; rw [← h]; exact mem_insert_self _ _)
      have hU_card : (({x, wr} : B) ∪ Br).card ≥ 5 := by
        rw [card_union_of_disjoint hBr_disj, card_pair hxwr_ne]; omega
      have hbi : (Air5O.biUnion Prod.fst).card = 2 * Air5O.card := by
        rw [card_biUnion]
        · calc ∑ p ∈ Air5O, p.1.card = ∑ _p ∈ Air5O, 2 :=
                sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
            _ = 2 * Air5O.card := by simp [mul_comm]
        · intro p hp q hq hne
          exact (hA.2 p (mem_filter.mp (mem_filter.mp hp).1).1 q (mem_filter.mp (mem_filter.mp hq).1).1 hne).2
            ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
      have hsub : Air5O.biUnion Prod.fst ⊆ (univ : B) \ (({x, wr} : B) ∪ Br) := by
        intro v hv
        obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).1
        have hpir := (mem_filter.mp hp).2.1
        refine mem_sdiff.mpr ⟨mem_univ v, fun hmem => ?_⟩
        rcases mem_union.mp hmem with h1 | h2
        · have hne : p ≠ (({x, wr} : B), ir) := by
            obtain ⟨y, hy5, _, _, hpeq⟩ := hAir5O_end p hp
            intro heq
            have : y ∈ ({x, wr} : B) := by have hfst : p.1 = ({x, wr} : B) := congrArg Prod.fst heq; rw [← hfst, hpeq]; exact mem_insert_self _ _
            rcases (show y = x ∨ y = wr by simpa using this) with rfl | rfl
            · exact hxY (hY5_sub hy5)
            · exact (mem_sdiff.mp (hws_W ⟨r.1, by omega⟩)).2 (mem_insert_of_mem (hY5_sub hy5))
          exact disjoint_left.mp ((hA.2 p hpA _ (hA_xw r) hne).2 hpir) hvp h1
        · exact disjoint_left.mp ((hA.1 p hpA).2 (Bs r) ((hBs_c r).trans hpir.symm)) h2 hvp
      have hc' := card_le_card hsub
      have hsd := card_sdiff_add_card_eq_card (subset_univ (({x, wr} : B) ∪ Br))
      rw [card_univ, Fintype.card_fin] at hsd
      omega
    have hsum_ac_split : 16 = 2 * A55.card + AF5W.card + Air5O.card := by
      have hpart : A5 = A55 ∪ (AF5W ∪ Air5O) := by
        ext p; simp only [A55, AF5W, Air5O, mem_union, mem_filter]
        constructor
        · intro hp
          by_cases hs : p.1 ⊆ Y5
          · exact Or.inl ⟨hp, hs⟩
          · rcases hA5_col p hp with hf | hir
            · exact Or.inr (Or.inl ⟨hp, hf, hs⟩)
            · exact Or.inr (Or.inr ⟨hp, hir, hs⟩)
        · rintro (⟨hp, _⟩ | ⟨hp, _, _⟩ | ⟨hp, _, _⟩) <;> exact hp
      have hd1 : Disjoint A55 (AF5W ∪ Air5O) := disjoint_left.mpr fun p h1 h2 => by
        rcases mem_union.mp h2 with h | h <;> exact (mem_filter.mp h).2.2 (mem_filter.mp h1).2
      have hd2 : Disjoint AF5W Air5O := disjoint_left.mpr fun p h1 h2 => by
        have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
        exact (mem_filter.mp h1).2.1 ((mem_filter.mp h2).2.1 ▸ hir_U)
      have hinc : 16 = ∑ p ∈ A5, (p.1 ∩ Y5).card := by
        rw [← hsum_Y5_ac, sum_inter_incidence A5 Prod.fst Y5]
        refine sum_congr rfl fun y hy => ?_
        unfold ac ai; congr 1; ext p; simp only [A5, mem_filter]
        exact ⟨fun ⟨hpA, hyp⟩ => ⟨⟨hpA, ⟨y, mem_inter.mpr ⟨hyp, hy⟩⟩⟩, hyp⟩, fun ⟨⟨hpA, _⟩, hyp⟩ => ⟨hpA, hyp⟩⟩
      rw [hinc, hpart, sum_union hd1, sum_union hd2]
      have s1 : ∑ p ∈ A55, (p.1 ∩ Y5).card = 2 * A55.card := by
        calc ∑ p ∈ A55, (p.1 ∩ Y5).card = ∑ _p ∈ A55, 2 := sum_congr rfl fun p hp => by
              rw [inter_eq_left.mpr (mem_filter.mp hp).2, pair2 (hA.1 p (mem_filter.mp (mem_filter.mp hp).1).1).1]
          _ = 2 * A55.card := by simp [mul_comm]
      have s2 : ∑ p ∈ AF5W, (p.1 ∩ Y5).card = AF5W.card := by
        calc ∑ p ∈ AF5W, (p.1 ∩ Y5).card = ∑ _p ∈ AF5W, 1 := sum_congr rfl fun p hp => by
              obtain ⟨y, hy5, w, hw, hpeq⟩ := hAF5W_end p hp
              have hw5 : w ∉ Y5 := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (hY5_sub h))
              have : p.1 ∩ Y5 = {y} := by rw [hpeq]; ext u; simp [hy5, hw5]
              rw [this, card_singleton]
          _ = AF5W.card := by simp
      have s3 : ∑ p ∈ Air5O, (p.1 ∩ Y5).card = Air5O.card := by
        calc ∑ p ∈ Air5O, (p.1 ∩ Y5).card = ∑ _p ∈ Air5O, 1 := sum_congr rfl fun p hp => by
              obtain ⟨y, hy5, v, hv, hpeq⟩ := hAir5O_end p hp
              have hv5 : v ∉ Y5 := fun h => by
                rcases mem_union.mp hv with h1 | h2
                · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (mem_insert_of_mem (hY5_sub h))
                · exact (mem_sdiff.mp h2).2 h
              have : p.1 ∩ Y5 = {y} := by rw [hpeq]; ext u; simp [hy5, hv5]
              rw [this, card_singleton]
          _ = Air5O.card := by simp
      rw [s1, s2, s3]; omega
    -- Per-vertex counts pz5(v) and air5(v)
    let pz5 (v : V) : Nat := (AF5W.filter fun p => v ∈ p.1).card
    let air5 (v : V) : Nat := (Air5O.filter fun p => v ∈ p.1).card
    have hsum_pz5 : pz5 wr + pz5 wa + pz5 wb + pz5 (ws 3) + pz5 (ws 4) = AF5W.card := by
      have h1 : ∑ w ∈ W, pz5 w = AF5W.card := by
        rw [← sum_inter_incidence AF5W Prod.fst W]
        calc ∑ p ∈ AF5W, (p.1 ∩ W).card = ∑ _p ∈ AF5W, 1 := sum_congr rfl fun p hp => by
              obtain ⟨y, hy5, w, hw, hpeq⟩ := hAF5W_end p hp
              have hyW : y ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (hY5_sub hy5))
              have : p.1 ∩ W = {w} := by rw [hpeq]; ext u; simp [hyW, hw]
              rw [this, card_singleton]
          _ = AF5W.card := by simp
      have h2 := hsum_W pz5
      have h3 := hsum3 (fun j => pz5 (ws ⟨j.1, by omega⟩))
      change pz5 (ws 0) + pz5 (ws 1) + pz5 (ws 2) = pz5 wr + pz5 wa + pz5 wb at h3; omega
    have hsum_air5 : air5 z0 + air5 z1 + air5 wa + air5 wb + air5 (ws 3) + air5 (ws 4) = Air5O.card := by
      let S6 := (W \ {wr}) ∪ Yrest
      have h1 : ∑ v ∈ S6, air5 v = Air5O.card := by
        rw [← sum_inter_incidence Air5O Prod.fst S6]
        calc ∑ p ∈ Air5O, (p.1 ∩ S6).card = ∑ _p ∈ Air5O, 1 := sum_congr rfl fun p hp => by
              obtain ⟨y, hy5, v, hv, hpeq⟩ := hAir5O_end p hp
              have hyS : y ∉ S6 := fun h => by
                rcases mem_union.mp h with h1 | h2
                · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (mem_insert_of_mem (hY5_sub hy5))
                · exact (mem_sdiff.mp h2).2 hy5
              have : p.1 ∩ S6 = {v} := by rw [hpeq]; ext u; simp [hyS, show v ∈ S6 from hv]
              rw [this, card_singleton]
          _ = Air5O.card := by simp
      have hdisj : Disjoint (W \ {wr}) Yrest := disjoint_left.mpr fun v h1 h2 =>
        (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (mem_insert_of_mem (mem_sdiff.mp h2).1)
      rw [sum_union hdisj, hYr_eq, sum_pair hz01] at h1
      have hwrW : wr ∈ W := hws_W ⟨r.1, by omega⟩
      have hW_split : ∑ v ∈ W \ {wr}, air5 v + air5 wr = ∑ v ∈ W, air5 v := by
        rw [sdiff_singleton_eq_erase, sum_erase_add _ _ hwrW]
      have h2 := hsum_W air5
      have h3 := hsum3 (fun j => air5 (ws ⟨j.1, by omega⟩))
      change air5 (ws 0) + air5 (ws 1) + air5 (ws 2) = air5 wr + air5 wa + air5 wb at h3; omega
    -- For any w in W: pz5 w > 0 -> 5 <= rdeg M A w, and d_w + pz5 w + air5 w <= 4
    have hpz_rdeg (w : V) (hw : w ∈ W) (hp : 0 < pz5 w) : 5 ≤ rdeg M A w := by
      obtain ⟨p, hp'⟩ := card_pos.mp hp
      obtain ⟨hpF, hwp⟩ := mem_filter.mp hp'
      obtain ⟨y, hy5, w', _, hpeq⟩ := hAF5W_end p hpF
      have hwy : w ≠ y := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hY5_sub hy5))
      have hww' : w = w' := (show w = y ∨ w = w' by simpa [hpeq] using hwp).resolve_left hwy
      subst hww'
      have hpA := (mem_filter.mp (mem_filter.mp hpF).1).1
      have hpcol := (mem_filter.mp hpF).2.1
      have hp1 : (({y, w} : B), p.2) ∈ A := (Prod.ext hpeq rfl : p = ({y, w}, p.2)) ▸ hpA
      have h := (swap_rdeg_ge hA hmin (mem_nb.mp (hY5_sub hy5)) hp1 hpcol).2
      omega
    have hd_pz_air_le4 (w : V) (hw : w ∈ W) :
        (nb E w ∩ Y5).card + pz5 w + air5 w ≤ 4 := by
      let S_F := (AF5W.filter fun p => w ∈ p.1).biUnion fun p => p.1 ∩ Y5
      let S_ir := (Air5O.filter fun p => w ∈ p.1).biUnion fun p => p.1 ∩ Y5
      have hcard_F : S_F.card = pz5 w := by
        rw [card_biUnion]
        · calc ∑ p ∈ AF5W.filter (fun p => w ∈ p.1), (p.1 ∩ Y5).card
              = ∑ _p ∈ AF5W.filter (fun p => w ∈ p.1), 1 := sum_congr rfl fun p hp => by
                obtain ⟨y, hy5, w', hw', hpeq⟩ := hAF5W_end p (mem_filter.mp hp).1
                have hw5 : w' ∉ Y5 := fun h => (mem_sdiff.mp hw').2 (mem_insert_of_mem (hY5_sub h))
                have : p.1 ∩ Y5 = {y} := by rw [hpeq]; ext u; simp [hy5, hw5]
                rw [this, card_singleton]
            _ = pz5 w := by simp [pz5]
        · intro p hp q hq hne
          refine disjoint_left.mpr fun y h1 h2 => ?_
          have hyp := (mem_inter.mp h1).1; have hyq := (mem_inter.mp h2).1
          have hwp := (mem_filter.mp hp).2; have hwq := (mem_filter.mp hq).2
          have hyw : y ≠ w := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (hY5_sub (h ▸ (mem_inter.mp h1).2)))
          have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
          have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
          have heqp : p.1 = {y, w} := by
            obtain ⟨z, hzy, hz⟩ := ends (pair2 (hA.1 p hpA).1) hyp
            rw [hz] at hwp
            have : w = z := (show w = y ∨ w = z by simpa using hwp).resolve_left hyw.symm
            rw [hz, this]
          have heqq : q.1 = {y, w} := by
            obtain ⟨z, hzy, hz⟩ := ends (pair2 (hA.1 q hqA).1) hyq
            rw [hz] at hwq
            have : w = z := (show w = y ∨ w = z by simpa using hwq).resolve_left hyw.symm
            rw [hz, this]
          exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
      have hcard_ir : S_ir.card = air5 w := by
        rw [card_biUnion]
        · calc ∑ p ∈ Air5O.filter (fun p => w ∈ p.1), (p.1 ∩ Y5).card
              = ∑ _p ∈ Air5O.filter (fun p => w ∈ p.1), 1 := sum_congr rfl fun p hp => by
                obtain ⟨y, hy5, v, hv, hpeq⟩ := hAir5O_end p (mem_filter.mp hp).1
                have hv5 : v ∉ Y5 := fun h => by
                  rcases mem_union.mp hv with h1 | h2
                  · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (mem_insert_of_mem (hY5_sub h))
                  · exact (mem_sdiff.mp h2).2 h
                have : p.1 ∩ Y5 = {y} := by rw [hpeq]; ext u; simp [hy5, hv5]
                rw [this, card_singleton]
            _ = air5 w := by simp [air5]
        · intro p hp q hq hne
          have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
          have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
          have hdisj := (hA.2 p hpA q hqA hne).2 ((mem_filter.mp (mem_filter.mp hp).1).2.1.trans (mem_filter.mp (mem_filter.mp hq).1).2.1.symm)
          exact disjoint_left.mpr fun y h1 h2 => disjoint_left.mp hdisj (mem_inter.mp h1).1 (mem_inter.mp h2).1
      have hd1 : Disjoint (nb E w ∩ Y5) S_F := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2
        have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have hyw : y ≠ w := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (hY5_sub (h ▸ (mem_inter.mp h1).2)))
        have heq : p.1 = {w, y} := by
          obtain ⟨z, hzw, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2
          have hyz : y = z := (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hyw
          rw [hz, hyz]
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
      have hd2 : Disjoint (nb E w ∩ Y5) S_ir := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨p, hp, hy⟩ := mem_biUnion.mp h2
        have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have hyw : y ≠ w := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (hY5_sub (h ▸ (mem_inter.mp h1).2)))
        have heq : p.1 = {w, y} := by
          obtain ⟨z, hzw, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2
          have hyz : y = z := (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hyw
          rw [hz, hyz]
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨p, hpA, heq⟩)
      have hd3 : Disjoint S_F S_ir := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp h1
        obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h2
        have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        have hne : p ≠ q := fun h => by
          subst h
          have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
          exact (mem_filter.mp (mem_filter.mp hp).1).2.1 ((mem_filter.mp (mem_filter.mp hq).1).2.1 ▸ hir_U)
        have hyw : y ≠ w := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (hY5_sub (h ▸ (mem_inter.mp hyp).2)))
        have heqp : p.1 = {w, y} := by
          obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 p hpA).1) (mem_filter.mp hp).2
          have hyz : y = z := (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hyp).1).resolve_left hyw
          rw [hz, hyz]
        have heqq : q.1 = {w, y} := by
          obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) (mem_filter.mp hq).2
          have hyz : y = z := (show y = w ∨ y = z by simpa [hz] using (mem_inter.mp hyq).1).resolve_left hyw
          rw [hz, hyz]
        exact (hA.2 p hpA q hqA hne).1 (heqp.trans heqq.symm)
      have hsub : (nb E w ∩ Y5) ∪ (S_F ∪ S_ir) ⊆ Y5 :=
        union_subset inter_subset_right (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right))
      have hc' := card_le_card hsub
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd1, hd2⟩), card_union_of_disjoint hd3, hcard_F, hcard_ir, hY5_4] at hc'
      omega
    -- Per-vertex upgraded pd bounds!
    have hpd_z_air (z : V) (hz : z ∈ Yrest) : 1 + air5 z ≤ pd M z := by
      have hzY := (mem_sdiff.mp hz).1
      have hrz1 : 1 ≤ rdeg M A z :=
        (card_pos.mpr ⟨x, mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hzY)⟩).trans_le (nb_card hE2 z).le
      have ha : air5 z ≤ ac A z := card_le_card fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩
      have hsp := residual_split hA z; omega
    have hpd_wr_up : (nb E wr ∩ Y5).card + 1 + (if 0 < pz5 wr then 1 else 0) + pz5 wr ≤ pd M wr := by
      have hsp := residual_split hA wr
      have hdisj : Disjoint ({(({x, wr} : B), ir)} : Assign) (AF5W.filter fun p => wr ∈ p.1) := by
        simp only [disjoint_singleton_left, mem_filter]
        intro h
        have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
        exact (mem_filter.mp h.1).2.1 hir_U
      have hsub : insert (({x, wr} : B), ir) (AF5W.filter fun p => wr ∈ p.1) ⊆ ai A wr :=
        insert_subset (mem_filter.mpr ⟨hA_xw r, by simp⟩) fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩
      have ha : 1 + pz5 wr ≤ ac A wr := by
        have := card_le_card hsub; rw [card_insert_of_notMem (by simpa using hdisj)] at this
        change pz5 wr + 1 ≤ ac A wr at this; omega
      have hrw_ge : (nb E wr ∩ Y5).card ≤ rdeg M A wr := (card_le_card inter_subset_left).trans (nb_card hE2 wr).le
      split_ifs with hp
      · have hr5 := hpz_rdeg wr (hws_W ⟨r.1, by omega⟩) hp
        have hle4 : (nb E wr ∩ Y5).card ≤ Y5.card := hwr_a.2; omega
      · omega
    have hpd_w34_up (k : Fin 5) (hk : k = 3 ∨ k = 4) :
        (nb E (ws k) ∩ Y5).card + (if 0 < pz5 (ws k) then 1 else 0) + pz5 (ws k) + air5 (ws k) ≤ pd M (ws k) := by
      let w := ws k
      have hw : w ∈ W := hws_W k
      have hsp := residual_split hA w
      have hd_ac : Disjoint (AF5W.filter fun p => w ∈ p.1) (Air5O.filter fun p => w ∈ p.1) :=
        disjoint_left.mpr fun p h1 h2 => by
          have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
          exact (mem_filter.mp (mem_filter.mp h1).1).2.1 ((mem_filter.mp (mem_filter.mp h2).1).2.1 ▸ hir_U)
      have hsub : (AF5W.filter fun p => w ∈ p.1) ∪ (Air5O.filter fun p => w ∈ p.1) ⊆ ai A w :=
        union_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩)
                     (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩)
      have ha : pz5 w + air5 w ≤ ac A w := by
        have := card_le_card hsub; rw [card_union_of_disjoint hd_ac] at this; exact this
      have hrw_ge : (nb E w ∩ Y5).card ≤ rdeg M A w := (card_le_card inter_subset_left).trans (nb_card hE2 w).le
      have hle4 : (nb E w ∩ Y5).card ≤ 4 := hY5_4 ▸ card_le_card inter_subset_right
      change (nb E w ∩ Y5).card + (if 0 < pz5 w then 1 else 0) + pz5 w + air5 w ≤ pd M w
      split_ifs with hp
      · have hr5 := hpz_rdeg w hw hp; omega
      · omega
    have hpd_wab_up (j : Fin 3) (hjr : j ≠ r) :
        let w := ws ⟨j.1, by omega⟩
        2 * (nb E w ∩ Y5).card + 1 + (if 0 < pz5 w then 1 else 0) + pz5 w + air5 w ≤ pd M w := by
      intro w
      have hw : w ∈ W := hws_W ⟨j.1, by omega⟩
      have hnot : ¬ isRec j := hnot_other j hjr
      have hF0w : (univ : Finset I) \ used c A x ⊆ used c A w := fun f hf => by
        by_contra hfw; exact hnot ⟨f, (mem_sdiff.mp hf).2, hfw⟩
      have hsp := residual_split hA w; have huc := used_card hc hA w; have hdb := d_bound hM w; have hru := rdeg_add_used_le_ten hM hc hA w
      have hle4 := hd_pz_air_le4 w hw
      have hij_ir : is j ≠ ir := his_inj.ne hjr
      -- ac A w >= 1 + pz5 w + air5 w (since ({x, w}, is j) has color is j != ir and is j in U0)
      have ha_all : 1 + pz5 w + air5 w ≤ ac A w := by
        have hd1 : Disjoint (AF5W.filter fun p => w ∈ p.1) (Air5O.filter fun p => w ∈ p.1) :=
          disjoint_left.mpr fun p h1 h2 => by
            have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
            exact (mem_filter.mp (mem_filter.mp h1).1).2.1 ((mem_filter.mp (mem_filter.mp h2).1).2.1 ▸ hir_U)
        have hnot_in : (({x, w} : B), is j) ∉ (AF5W.filter fun p => w ∈ p.1) ∪ (Air5O.filter fun p => w ∈ p.1) := by
          intro h; rcases mem_union.mp h with h1 | h2
          · have : is j ∈ used c A x := by rw [husedx]; fin_cases j <;> simp
            exact (mem_filter.mp (mem_filter.mp h1).1).2.1 this
          · exact hij_ir (mem_filter.mp (mem_filter.mp h2).1).2.1
        have hsub : insert (({x, w} : B), is j) ((AF5W.filter fun p => w ∈ p.1) ∪ (Air5O.filter fun p => w ∈ p.1)) ⊆ ai A w :=
          insert_subset (mem_filter.mpr ⟨hA_xw j, by simp⟩) (union_subset
            (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩)
            (fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2⟩))
        have hc' := card_le_card hsub
        rw [card_insert_of_notMem hnot_in, card_union_of_disjoint hd1] at hc'
        change pz5 w + air5 w + 1 ≤ ac A w at hc'; omega
      have hair_le1 : air5 w ≤ 1 := by
        refine card_le_one.mpr fun p hp q hq => ?_
        by_contra hne
        have hpA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have hqA := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        have hdisj := (hA.2 p hpA q hqA hne).2 ((mem_filter.mp (mem_filter.mp hp).1).2.1.trans (mem_filter.mp (mem_filter.mp hq).1).2.1.symm)
        exact disjoint_left.mp hdisj (mem_filter.mp hp).2 (mem_filter.mp hq).2
      have hrw_ge : (nb E w ∩ Y5).card ≤ rdeg M A w := (card_le_card inter_subset_left).trans (nb_card hE2 w).le
      by_cases hd0 : (nb E w ∩ Y5).card = 0
      · rw [hd0]
        split_ifs with hp
        · have hr5 := hpz_rdeg w hw hp; omega
        · omega
      · -- d_w >= 1: |used(w)| >= 6, and if air5 w >= 1 then |used(w)| = 7!
        obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (nb E w ∩ Y5).card)
        have hy5 := (mem_inter.mp hy).2
        have hun := no_add hA hmin (mem_nb.mp (mem_inter.mp hy).1)
        have hyU := (hY5_exact y hy5).2.2.1
        have hU_sub : used c A x \ {ir} ⊆ used c A w := fun col hcol => by
          have hcU := (mem_sdiff.mp hcol).1
          have hcir : col ≠ ir := by simpa using (mem_sdiff.mp hcol).2
          have hny : col ∉ used c A y := by rw [hyU]; simp [hcir, hcU]
          exact (mem_union.mp (hun ▸ mem_univ col)).resolve_right hny
        have hu6 : 6 ≤ (used c A w).card := by
          have hdisj : Disjoint (used c A x \ {ir}) ((univ : Finset I) \ used c A x) :=
            disjoint_left.mpr fun col h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
          have hsub : (used c A x \ {ir}) ∪ ((univ : Finset I) \ used c A x) ⊆ used c A w := union_subset hU_sub hF0w
          have hc' := card_le_card hsub
          have hir_U : ir ∈ used c A x := by rw [husedx]; fin_cases r <;> simp [ir]
          rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (singleton_subset_iff.mpr hir_U), card_singleton, hux_card, hF0_card] at hc'
          omega
        split_ifs with hp
        · have hr5 := hpz_rdeg w hw hp; omega
        · by_cases hair0 : air5 w = 0
          · omega
          · obtain ⟨p, hp'⟩ := card_pos.mp (by omega : 0 < air5 w)
            have hir_w : ir ∈ used c A w :=
              mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1,
                (mem_filter.mp hp').2, (mem_filter.mp (mem_filter.mp hp').1).2.1⟩)
            have hu7 : (used c A w).card = 7 := by
              have hsub : univ ⊆ used c A w := fun col _ => by
                by_cases hU : col ∈ used c A x
                · by_cases hcir : col = ir; · exact hcir ▸ hir_w
                  · exact hU_sub (mem_sdiff.mpr ⟨hU, by simp [hcir]⟩)
                · exact hF0w (mem_sdiff.mpr ⟨mem_univ col, hU⟩)
              have hc' := card_le_card hsub
              have hle7 : (used c A w).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
              rw [card_univ, Fintype.card_fin] at hc'; omega
            omega
    have hz0u := hpd_z_air z0 hz0; have hz1u := hpd_z_air z1 hz1
    have hwau := hpd_wab_up ja hjar; have hwbu := hpd_wab_up jb hjbr
    have hw3u := hpd_w34_up 3 (Or.inl rfl); have hw4u := hpd_w34_up 4 (Or.inr rfl)
    -- At least one w in W has pz5 w > 0 since AF5W.card >= 1!
    have hAF5W_pos : 1 ≤ AF5W.card := by omega
    have hsum_ind : 1 ≤ (if 0 < pz5 wr then 1 else 0) + (if 0 < pz5 wa then 1 else 0) +
        (if 0 < pz5 wb then 1 else 0) + (if 0 < pz5 (ws 3) then 1 else 0) + (if 0 < pz5 (ws 4) then 1 else 0) :=
      h2h3_sum5_ind _ _ _ _ _ (by omega)
    have hpd_all : 9 + 36 + (pd M z0 + pd M z1) +
        (pd M wr + pd M wa + pd M wb + pd M (ws 3) + pd M (ws 4)) ≤ 72 := by
      have hYr_pd : ∑ z ∈ Yrest, pd M z = pd M z0 + pd M z1 := by rw [hYr_eq, sum_pair hz01]
      rw [hsum_pd_part, hsum_Y5_pd, hYr_pd, hW_pd'] at hpd72; exact hpd72
    have hdeg_all : 16 ≤ (nb E wr ∩ Y5).card + (nb E wa ∩ Y5).card + (nb E wb ∩ Y5).card +
        (nb E (ws 3) ∩ Y5).card + (nb E (ws 4) ∩ Y5).card := by
      have hYr_d : ∑ z ∈ Yrest, (nb E z ∩ Y5).card = 0 := by rw [hYr_eq, sum_pair hz01, hdz0, hdz1]
      rw [hY5_4, hYr_d, zero_add, hW_d'] at hdegY5; exact hdegY5
    exact h2h3_final
      (pd M wr) (pd M wa) (pd M wb) (pd M (ws 3)) (pd M (ws 4)) (pd M z0) (pd M z1)
      (nb E wr ∩ Y5).card (nb E wa ∩ Y5).card (nb E wb ∩ Y5).card (nb E (ws 3) ∩ Y5).card (nb E (ws 4) ∩ Y5).card
      (pz5 wr) (pz5 wa) (pz5 wb) (pz5 (ws 3)) (pz5 (ws 4))
      (air5 z0) (air5 z1) (air5 wa) (air5 wb) (air5 (ws 3)) (air5 (ws 4))
      _ _ _ _ _ A55.card AF5W.card Air5O.card
      hpd_all hdeg_all (hwr_a.2.trans hY5_4.le) (h3.1.trans hY5_4.le) (h4.1.trans hY5_4.le)
      hA55_le6 hsum_ac_split hsum_pz5 hsum_air5 hsum_ind hz0u hz1u hpd_wr_up hwau hwbu hw3u hw4u

end E19H4Absorb7Pd9H2_H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro L M hL hM _ _ c hc _ hpos hr6 A hA hmin x hrx hac htd hY5
  exact E19H4Absorb7Pd9H2_H3.a0_nY5_ge4 hL hM hc hpos hr6 hA hmin hrx hac htd hY5


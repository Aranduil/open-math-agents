import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! Split H2 (A0: rdeg=6, ac=3, td=0) into Y5.card = 0, 2 <= Y5.card <= 3, and 4 <= Y5.card,
    plus shared A0 structural lemmas (TxL = {x,w3,w4} in L \ M, canonicalization, Y5 properties). -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace E19H4Absorb7Pd9H2
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1
open scoped Classical

private def a0_AY (M : S) (c : Paint M 7) (A : Assign) (x : V) : Assign :=
  A.filter fun p => p.2 ∉ used c A x ∧ p.1 ⊆ nb (remaining M A) x

private def a0_Y5 (M : S) (c : Paint M 7) (A : Assign) (x : V) : B :=
  (nb (remaining M A) x).filter fun y => ∃ p ∈ a0_AY M c A x, y ∈ p.1

private def a0_b2n (b : Bool) : Nat := if b then 1 else 0
private def a0_bit (m k : Nat) : Bool := (m / (2 ^ k)) % 2 == 1
private def a0_mask5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  a0_b2n b0 + 2 * a0_b2n b1 + 4 * a0_b2n b2 + 8 * a0_b2n b3 + 16 * a0_b2n b4

private def a0_perm5 (g : Fin 12) (k : Fin 5) : Fin 5 :=
  match g.1, k.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 3 | 1, 4 => 4
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 4
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 3 | 3, 4 => 4
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 3 | 4, 4 => 4
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0 | 5, 3 => 3 | 5, 4 => 4
  | 6, 0 => 0 | 6, 1 => 1 | 6, 2 => 2 | 6, 3 => 4 | 6, 4 => 3
  | 7, 0 => 0 | 7, 1 => 2 | 7, 2 => 1 | 7, 3 => 4 | 7, 4 => 3
  | 8, 0 => 1 | 8, 1 => 0 | 8, 2 => 2 | 8, 3 => 4 | 8, 4 => 3
  | 9, 0 => 1 | 9, 1 => 2 | 9, 2 => 0 | 9, 3 => 4 | 9, 4 => 3
  | 10, 0 => 2 | 10, 1 => 0 | 10, 2 => 1 | 10, 3 => 4 | 10, 4 => 3
  | _, 0 => 2 | _, 1 => 1 | _, 2 => 0 | _, 3 => 4 | _, _ => 3

private def a0_applyPerm (g : Fin 12) (m : Nat) : Nat :=
  a0_mask5 (a0_bit m (a0_perm5 g 0).1) (a0_bit m (a0_perm5 g 1).1)
    (a0_bit m (a0_perm5 g 2).1) (a0_bit m (a0_perm5 g 3).1) (a0_bit m (a0_perm5 g 4).1)

private def a0_pick3 (m0 m1 m2 : Nat) (j : Nat) : Nat :=
  if j == 0 then m0 else if j == 1 then m1 else m2

private def a0_key (m0 m1 m2 : Nat) : Nat := m0 * 1024 + m1 * 32 + m2

private def a0_isCanon (m0 m1 m2 : Nat) : Bool :=
  (List.finRange 12).all fun g =>
    let n0 := a0_applyPerm g (a0_pick3 m0 m1 m2 (a0_perm5 g 0).1)
    let n1 := a0_applyPerm g (a0_pick3 m0 m1 m2 (a0_perm5 g 1).1)
    let n2 := a0_applyPerm g (a0_pick3 m0 m1 m2 (a0_perm5 g 2).1)
    a0_key m0 m1 m2 ≤ a0_key n0 n1 n2

lemma a0_perm5_group : ∀ g h : Fin 12, ∃ gh : Fin 12, ∀ k : Fin 5, a0_perm5 g (a0_perm5 h k) = a0_perm5 gh k := by
  decide

lemma a0_perm5_inj (g : Fin 12) : Function.Injective (a0_perm5 g) := by
  revert g; decide

lemma a0_perm5_lt3 (g : Fin 12) (j : Fin 3) : (a0_perm5 g ⟨j.1, by omega⟩).1 < 3 := by
  revert g j; decide

lemma a0_perm5_34 (g : Fin 12) :
    (a0_perm5 g 3 = 3 ∧ a0_perm5 g 4 = 4) ∨ (a0_perm5 g 3 = 4 ∧ a0_perm5 g 4 = 3) := by
  revert g; decide

lemma a0_bit_mask5 (b0 b1 b2 b3 b4 : Bool) :
    a0_mask5 b0 b1 b2 b3 b4 ≤ 31 ∧
    a0_bit (a0_mask5 b0 b1 b2 b3 b4) 0 = b0 ∧
    a0_bit (a0_mask5 b0 b1 b2 b3 b4) 1 = b1 ∧
    a0_bit (a0_mask5 b0 b1 b2 b3 b4) 2 = b2 ∧
    a0_bit (a0_mask5 b0 b1 b2 b3 b4) 3 = b3 ∧
    a0_bit (a0_mask5 b0 b1 b2 b3 b4) 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

lemma a0_bit_mask5_fin (b : Fin 5 → Bool) (k : Fin 5) :
    a0_bit (a0_mask5 (b 0) (b 1) (b 2) (b 3) (b 4)) k.1 = b k := by
  have h := a0_bit_mask5 (b 0) (b 1) (b 2) (b 3) (b 4)
  fin_cases k
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

lemma a0_txl {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0) :
    ∃ TxL ∈ large L, TxL ∉ M ∧ x ∈ TxL ∧ TxL.card = 3 ∧
      (∀ u ∈ TxL, u ≠ x → ({x, u} : B) ∉ Pairs M) ∧
      (Triples M).card ≤ 12 ∧
      (∑ v : V, pd M v) + 6 * (Triples M).card ≤ 120 := by
  have hspx := residual_split hA x
  have hpdx : pd M x = 9 := by omega
  have hsupp : (large L).biUnion id = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [QuadFrame.fullSupport hL, card_univ, Fintype.card_fin])
  have hxsupp : x ∈ (large L).biUnion id := hsupp ▸ mem_univ x
  obtain ⟨TxL, hTxL, hxTxL⟩ := mem_biUnion.mp hxsupp
  have hTxL_L : TxL ∈ L := (mem_filter.mp hTxL).1
  have hTxL_3 : 3 ≤ TxL.card := (mem_filter.mp hTxL).2
  have hTxL_4 : TxL.card ≤ 4 := QuadFrame.maxSize hL TxL hTxL_L
  have hvb := QuadCore.vertexBudget hM x
  rw [← pd_eq_pairDegree, hpdx] at hvb
  have hld_pos : 1 ≤ largeDegree L x :=
    card_pos.mpr ⟨TxL, mem_filter.mpr ⟨hTxL_L, hTxL_3, hxTxL⟩⟩
  have hqd0 : quadDegree L x = 0 := by omega
  have hTxL_card : TxL.card = 3 := by
    by_contra hne
    have h4 : TxL.card = 4 := by omega
    have : 1 ≤ quadDegree L x := card_pos.mpr ⟨TxL, mem_filter.mpr ⟨hTxL_L, h4, hxTxL⟩⟩
    omega
  have hTxL_notM : TxL ∉ M := by
    intro hmem
    have : 1 ≤ td M x := card_pos.mpr ⟨TxL, mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, hTxL_3⟩, hxTxL⟩⟩
    omega
  have hnoPair : ∀ u ∈ TxL, u ≠ x → ({x, u} : B) ∉ Pairs M := by
    intro u hu hux hpair
    have hpM : ({x, u} : B) ∈ M := (mem_filter.mp hpair).1
    have hpL : ({x, u} : B) ∈ L := QuadCore.subset hM hpM
    have hne : ({x, u} : B) ≠ TxL := fun h => hTxL_notM (h ▸ hpM)
    have hlin := QuadFrame.linear hL _ hpL TxL hTxL_L hne
    have hsub : ({x, u} : B) ⊆ ({x, u} : B) ∩ TxL := fun v hv =>
      mem_inter.mpr ⟨hv, by rcases (show v = x ∨ v = u by simpa using hv) with rfl | rfl; exact hxTxL; exact hu⟩
    have hc := (card_le_card hsub).trans hlin
    rw [card_pair hux.symm] at hc; omega
  have hsubT : Triples M ⊆ (large L).erase TxL := fun b hb => by
    obtain ⟨hbM, hb3⟩ := mem_filter.mp hb
    exact mem_erase.mpr ⟨fun h => hTxL_notM (h ▸ hbM), mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3⟩⟩
  have hT_lt : (Triples M).card + 1 ≤ (large L).card := by
    have hc := card_le_card hsubT
    rw [card_erase_of_mem hTxL] at hc
    have hpos : 1 ≤ (large L).card := card_pos.mpr ⟨TxL, hTxL⟩
    omega
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  have hbud : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert QuadFrame.budget hL
  have h132 := sum_pd_add_6m_6q_le_132 hL hM
  exact ⟨TxL, hTxL, hTxL_notM, hxTxL, hTxL_card, hnoPair, by omega, by omega⟩

lemma a0_d_bound_ex {L M : S} (hM : QuadCore L M) {TxL : B} (hTxL : TxL ∈ large L) (hTxL_notM : TxL ∉ M) (v : V) :
    pd M v + 2 * td M v + 2 * (if v ∈ TxL then 1 else 0) +
      ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card ≤ 11 := by
  have hvb := QuadCore.vertexBudget hM v
  rw [← pd_eq_pairDegree] at hvb
  have hqd : ((Triples M).filter fun T => T.card = 4 ∧ v ∈ T).card ≤ quadDegree L v := by
    refine card_le_card fun T hT => ?_
    obtain ⟨hTM, hT4, hvT⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp hTM).1, hT4, hvT⟩
  have hld : td M v + (if v ∈ TxL then 1 else 0) ≤ largeDegree L v := by
    split_ifs with hvTxL
    · have hsub : insert TxL ((Triples M).filter fun T => v ∈ T) ⊆ L.filter fun b => 3 ≤ b.card ∧ v ∈ b := by
        intro b hb
        rcases mem_insert.mp hb with rfl | hb'
        · exact mem_filter.mpr ⟨(mem_filter.mp hTxL).1, (mem_filter.mp hTxL).2, hvTxL⟩
        · obtain ⟨hTM, hv⟩ := mem_filter.mp hb'
          exact mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp hTM).1, (mem_filter.mp hTM).2, hv⟩
      have hnot : TxL ∉ (Triples M).filter fun T => v ∈ T := fun h => hTxL_notM (mem_filter.mp (mem_filter.mp h).1).1
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hc
      exact hc
    · rw [add_zero]; exact td_le_largeDegree hM v
  omega

lemma a0_swap_color_in_adj {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y w z : V} {f : I} (hrx : rdeg M A x = 6) (hrw : rdeg M A w = 5)
    (hxy : ({x, y} : B) ∈ remaining M A) (hp : (({y, w} : B), f) ∈ A)
    (hfx : f ∉ used c A x) (hwz : ({w, z} : B) ∈ remaining M A) (hzx : z ≠ x) :
    f ∈ used c A z := by
  let D := insert (({x, y} : B), f) (A.erase (({y, w} : B), f))
  obtain ⟨hD, hphi, _, _, _, hused_w, hrest, _⟩ := swap_tie_of_rdeg6_5 hA hrx hrw hxy hp hfx
  change Valid c D at hD
  change phi M D = phi M A at hphi
  change used c D w = (used c A w).erase f at hused_w
  change ∀ u, u ≠ x → u ≠ w → used c D u = used c A u at hrest
  have hfw : f ∉ used c D w := by rw [hused_w]; simp
  have hzw : z ≠ w := (mem_pair_ne (mem_sdiff.mp hwz).1).symm
  have hwzD : ({w, z} : B) ∈ remaining M D := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hwz).1, fun h => ?_⟩
    obtain ⟨q, hqD, hqeq⟩ := mem_image.mp h
    rcases mem_insert.mp hqD with rfl | hq'
    · have hxmem : x ∈ ({w, z} : B) := hqeq ▸ (by simp : x ∈ ({x, y} : B))
      have hxw : x ≠ w := fun h => hfx (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
      rcases (show x = w ∨ x = z by simpa using hxmem) with h1 | h1
      · exact hxw h1
      · exact hzx h1.symm
    · exact (mem_sdiff.mp hwz).2 (mem_image.mpr ⟨q, (mem_erase.mp hq').2, hqeq⟩)
  have hun := no_add hD (fun F hF => hphi.symm ▸ hmin F hF) hwzD
  have hfDz : f ∈ used c D z := (mem_union.mp (hun.symm ▸ mem_univ f)).resolve_left hfw
  rw [hrest z hzx hzw] at hfDz
  exact hfDz

lemma a0_recolor_mem {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x w y : V} {i f : I}
    (hp : (({x, w} : B), i) ∈ A) (hfx : f ∉ used c A x) (hfw : f ∉ used c A w)
    (hxy : ({x, y} : B) ∈ remaining M A) : i ∈ used c A y := by
  obtain ⟨hD, hrem, _, hphi, hix, hother⟩ := recolor_preserve_phi hA hp hfx hfw
  have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp hxy).1).symm
  have hyw : y ≠ w := by
    intro h; subst h
    exact (mem_sdiff.mp hxy).2 (mem_image.mpr ⟨_, hp, rfl⟩)
  have hxyD : ({x, y} : B) ∈ remaining M (insert (({x, w} : B), f) (A.erase (({x, w} : B), i))) := by
    rw [hrem]; exact hxy
  have hun := no_add hD (fun F hF => hphi.symm ▸ hmin F hF) hxyD
  have hiyD : i ∈ used c (insert (({x, w} : B), f) (A.erase (({x, w} : B), i))) y :=
    (mem_union.mp (hun ▸ mem_univ i)).resolve_left hix
  rw [hother y hyx hyw] at hiyD
  exact hiyD

lemma a0_y5_props {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0)
    {y : V} (hy : y ∈ a0_Y5 M c A x) :
    5 ≤ rdeg M A y ∧
    ((used c A y) ∩ (used c A x)).card ≤ 1 ∧
    2 ≤ ac A y ∧
    7 ≤ pd M y ∧
    9 ≤ rdeg M A y + (used c A y).card := by
  obtain ⟨hyY, p, hpAY, hyp⟩ := mem_filter.mp hy
  obtain ⟨hpA, hpcol, hpsub⟩ := mem_filter.mp hpAY
  obtain ⟨z, hzy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
  have hzY : z ∈ nb (remaining M A) x := hpsub (by simp [hpeq])
  have hp' : (({z, y} : B), p.2) ∈ A := by
    have : p = (({z, y} : B), p.2) := Prod.ext (hpeq.trans (Finset.pair_comm y z)) rfl
    exact this ▸ hpA
  have hry5 : 5 ≤ rdeg M A y := by
    have h := (swap_rdeg_ge hA hmin (mem_nb.mp hzY) hp' hpcol).2
    omega
  have hux : (used c A x).card = 3 := by rw [used_card hc hA x, htdx, hacx]
  have hfull : used c A x ∪ used c A y = univ := no_add hA hmin (mem_nb.mp hyY)
  have hru := rdeg_add_used_le_ten hM hc hA y
  have hcu := card_union_add_card_inter (used c A x) (used c A y)
  rw [hfull, card_univ, Fintype.card_fin, hux] at hcu
  have hinter : ((used c A y) ∩ (used c A x)).card ≤ 1 := by
    rw [inter_comm]; omega
  have hsp := residual_split hA y
  have huc := used_card hc hA y
  have hdb := d_bound hM y
  refine ⟨hry5, hinter, by omega, by omega, by omega⟩

lemma a0_y5_indep {L M : S} (hM : QuadCore L M) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0)
    {y1 y2 : V} (h1 : y1 ∈ a0_Y5 M c A x) (h2 : y2 ∈ a0_Y5 M c A x) :
    ({y1, y2} : B) ∉ remaining M A := by
  intro he
  have hp1 := a0_y5_props hM hc hA hmin hrx hacx htdx h1
  have hp2 := a0_y5_props hM hc hA hmin hrx hacx htdx h2
  have hun := no_add hA hmin he
  have hux : (used c A x).card = 3 := by rw [used_card hc hA x, htdx, hacx]
  have hsub : used c A x ⊆ (used c A y1 ∩ used c A x) ∪ (used c A y2 ∩ used c A x) := by
    intro col hcol
    rcases mem_union.mp (hun ▸ mem_univ col) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h, hcol⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h, hcol⟩)
  have hc' := (card_le_card hsub).trans (card_union_le _ _)
  omega

lemma a0_y5_ne_one {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    (a0_Y5 M c A x).card ≠ 1 := by
  intro h1
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hym : y ∈ a0_Y5 M c A x := hy ▸ mem_singleton_self y
  obtain ⟨_, p, hpAY, hyp⟩ := mem_filter.mp hym
  obtain ⟨hpA, _, hpsub⟩ := mem_filter.mp hpAY
  obtain ⟨z, hzy, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hyp
  have hzm : z ∈ a0_Y5 M c A x := mem_filter.mpr ⟨hpsub (by simp [hpeq]), p, hpAY, by simp [hpeq]⟩
  have hzeq : z = y := mem_singleton.mp (hy ▸ hzm)
  exact hzy hzeq

lemma a0_setup {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    {x : V} (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 0) :
    let Y := nb (remaining M A) x
    let W := (univ : B) \ insert x Y
    ∃ (ws : Fin 5 → V) (is : Fin 3 → I) (Bs : Fin 3 → ↑(Triples M)) (TxL : B),
      Function.Injective ws ∧
      Function.Injective is ∧
      (∀ k : Fin 5, ws k ∈ W) ∧
      W = {ws 0, ws 1, ws 2, ws 3, ws 4} ∧
      used c A x = {is 0, is 1, is 2} ∧
      TxL ∈ large L ∧ TxL ∉ M ∧ TxL = {x, ws 3, ws 4} ∧
      ({ws 3, ws 4} : B) ∉ Pairs M ∧
      (∀ j : Fin 3, (({x, ws ⟨j.1, by omega⟩} : B), is j) ∈ A) ∧
      (∀ j : Fin 3, c (Bs j) = is j) ∧
      (Triples M).card ≤ 12 ∧
      (∑ v : V, pd M v) + 6 * (Triples M).card ≤ 120 ∧
      a0_isCanon
        (a0_mask5 (decide (ws 0 ∈ (Bs 0).1)) (decide (ws 1 ∈ (Bs 0).1)) (decide (ws 2 ∈ (Bs 0).1)) (decide (ws 3 ∈ (Bs 0).1)) (decide (ws 4 ∈ (Bs 0).1)))
        (a0_mask5 (decide (ws 0 ∈ (Bs 1).1)) (decide (ws 1 ∈ (Bs 1).1)) (decide (ws 2 ∈ (Bs 1).1)) (decide (ws 3 ∈ (Bs 1).1)) (decide (ws 4 ∈ (Bs 1).1)))
        (a0_mask5 (decide (ws 0 ∈ (Bs 2).1)) (decide (ws 1 ∈ (Bs 2).1)) (decide (ws 2 ∈ (Bs 2).1)) (decide (ws 3 ∈ (Bs 2).1)) (decide (ws 4 ∈ (Bs 2).1))) = true := by
  intro Y W
  have hE2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hYcard : Y.card = 6 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hWcard : W.card = 5 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert x Y))
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem hxY, hYcard] at h1
    dsimp only [W]; omega
  obtain ⟨TxL, hTxL, hTxL_notM, hxTxL, hTxL_card, hnoPair, hT12, h120⟩ := a0_txl hL hM hA hrx hacx htdx
  -- Extract the 2 vertices u3, u4 in TxL.erase x
  have hT_er : (TxL.erase x).card = 2 := by rw [card_erase_of_mem hxTxL, hTxL_card]
  obtain ⟨u3, u4, hu34, hTer_eq⟩ := card_eq_two.mp hT_er
  have hu3TxL : u3 ∈ TxL := (mem_erase.mp (by rw [hTer_eq]; simp : u3 ∈ TxL.erase x)).2
  have hu4TxL : u4 ∈ TxL := (mem_erase.mp (by rw [hTer_eq]; simp : u4 ∈ TxL.erase x)).2
  have hu3x : u3 ≠ x := (mem_erase.mp (by rw [hTer_eq]; simp : u3 ∈ TxL.erase x)).1
  have hu4x : u4 ≠ x := (mem_erase.mp (by rw [hTer_eq]; simp : u4 ∈ TxL.erase x)).1
  have hTxL_eq : TxL = {x, u3, u4} := by
    rw [← insert_erase hxTxL, hTer_eq]
  have hu3W : u3 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ u3, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | hY
    · exact hu3x rfl
    · exact hnoPair u3 hu3TxL hu3x (mem_sdiff.mp (mem_nb.mp hY)).1
  have hu4W : u4 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_univ u4, fun h => ?_⟩
    rcases mem_insert.mp h with rfl | hY
    · exact hu4x rfl
    · exact hnoPair u4 hu4TxL hu4x (mem_sdiff.mp (mem_nb.mp hY)).1
  -- Extract the 3 entries in ai A x
  obtain ⟨p0, p1, p2, hp01, hp02, hp12, hai_eq⟩ := card_eq_three.mp hacx
  have hpmem (p : Entry) (hp : p ∈ ai A x) :
      ∃ u ∈ W, u ≠ u3 ∧ u ≠ u4 ∧ p.1 = {x, u} := by
    obtain ⟨hpA, hxp⟩ := mem_filter.mp hp
    obtain ⟨u, hux, hpeq⟩ := ends (pair2 (hA.1 p hpA).1) hxp
    have huP : ({x, u} : B) ∈ Pairs M := hpeq ▸ (hA.1 p hpA).1
    have hu3 : u ≠ u3 := fun h => hnoPair u3 hu3TxL hu3x (h ▸ huP)
    have hu4 : u ≠ u4 := fun h => hnoPair u4 hu4TxL hu4x (h ▸ huP)
    have huY : u ∉ Y := fun h => (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨p, hpA, hpeq⟩)
    exact ⟨u, mem_sdiff.mpr ⟨mem_univ u, by simp [hux, huY]⟩, hu3, hu4, hpeq⟩
  obtain ⟨u0, hu0W, hu03, hu04, hp0eq⟩ := hpmem p0 (by rw [hai_eq]; simp)
  obtain ⟨u1, hu1W, hu13, hu14, hp1eq⟩ := hpmem p1 (by rw [hai_eq]; simp)
  obtain ⟨u2, hu2W, hu23, hu24, hp2eq⟩ := hpmem p2 (by rw [hai_eq]; simp)
  have hp0A : p0 ∈ A := (mem_filter.mp (by rw [hai_eq]; simp : p0 ∈ ai A x)).1
  have hp1A : p1 ∈ A := (mem_filter.mp (by rw [hai_eq]; simp : p1 ∈ ai A x)).1
  have hp2A : p2 ∈ A := (mem_filter.mp (by rw [hai_eq]; simp : p2 ∈ ai A x)).1
  have hu01 : u0 ≠ u1 := fun h => (hA.2 p0 hp0A p1 hp1A hp01).1 (hp0eq.trans (by rw [h, hp1eq]))
  have hu02 : u0 ≠ u2 := fun h => (hA.2 p0 hp0A p2 hp2A hp02).1 (hp0eq.trans (by rw [h, hp2eq]))
  have hu12 : u1 ≠ u2 := fun h => (hA.2 p1 hp1A p2 hp2A hp12).1 (hp1eq.trans (by rw [h, hp2eq]))
  have hc01 : p0.2 ≠ p1.2 := fun h =>
    disjoint_left.mp ((hA.2 p0 hp0A p1 hp1A hp01).2 h) (show x ∈ p0.1 by simp [hp0eq]) (show x ∈ p1.1 by simp [hp1eq])
  have hc02 : p0.2 ≠ p2.2 := fun h =>
    disjoint_left.mp ((hA.2 p0 hp0A p2 hp2A hp02).2 h) (show x ∈ p0.1 by simp [hp0eq]) (show x ∈ p2.1 by simp [hp2eq])
  have hc12 : p1.2 ≠ p2.2 := fun h =>
    disjoint_left.mp ((hA.2 p1 hp1A p2 hp2A hp12).2 h) (show x ∈ p1.1 by simp [hp1eq]) (show x ∈ p2.1 by simp [hp2eq])
  let ws0 : Fin 5 → V := ![u0, u1, u2, u3, u4]
  let is0 : Fin 3 → I := ![p0.2, p1.2, p2.2]
  have hB_ex (j : Fin 3) : ∃ B : ↑(Triples M), c B = is0 j := by
    obtain ⟨B, hB⟩ := card_pos.mp (by have := hpos (is0 j); unfold csz at this; omega : 0 < (cblk c (is0 j)).card)
    exact ⟨B, (mem_filter.mp hB).2⟩
  choose Bs0 hBs0 using hB_ex
  have hws0_inj : Function.Injective ws0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [ws0] at hab ⊢
    all_goals first | rfl | exact absurd hab hu01 | exact absurd hab hu02 | exact absurd hab hu03 | exact absurd hab hu04 |
      exact absurd hab hu01.symm | exact absurd hab hu12 | exact absurd hab hu13 | exact absurd hab hu14 |
      exact absurd hab hu02.symm | exact absurd hab hu12.symm | exact absurd hab hu23 | exact absurd hab hu24 |
      exact absurd hab hu03.symm | exact absurd hab hu13.symm | exact absurd hab hu23.symm | exact absurd hab hu34 |
      exact absurd hab hu04.symm | exact absurd hab hu14.symm | exact absurd hab hu24.symm | exact absurd hab hu34.symm
  have his0_inj : Function.Injective is0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [is0] at hab ⊢
    all_goals first | rfl | exact absurd hab hc01 | exact absurd hab hc02 | exact absurd hab hc01.symm |
      exact absurd hab hc12 | exact absurd hab hc02.symm | exact absurd hab hc12.symm
  have hws0_W : ∀ k : Fin 5, ws0 k ∈ W := fun k => by
    fin_cases k <;> dsimp [ws0] <;> assumption
  have hW_eq0 : W = {ws0 0, ws0 1, ws0 2, ws0 3, ws0 4} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv; rcases (show v = u0 ∨ v = u1 ∨ v = u2 ∨ v = u3 ∨ v = u4 by simpa [ws0] using hv) with rfl | rfl | rfl | rfl | rfl <;> assumption
    · dsimp [ws0]
      rw [card_insert_of_notMem (by simp [hu01, hu02, hu03, hu04]),
          card_insert_of_notMem (by simp [hu12, hu13, hu14]),
          card_insert_of_notMem (by simp [hu23, hu24]),
          card_pair hu34, hWcard]
  have husedx0 : used c A x = {is0 0, is0 1, is0 2} := by
    have htc0 : tc c x = ∅ := by
      have : (tc c x).card = 0 := by
        rw [← ti_card (M := M)] at htdx; unfold tc
        exact Nat.le_zero.mp (card_image_le.trans (by omega))
      exact card_eq_zero.mp this
    ext col; simp only [used, htc0, empty_union, mem_pc, is0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mem_insert, mem_singleton]
    constructor
    · rintro ⟨q, hqA, hxq, rfl⟩
      have hq : q ∈ ai A x := mem_filter.mpr ⟨hqA, hxq⟩
      rw [hai_eq] at hq
      rcases (show q = p0 ∨ q = p1 ∨ q = p2 by simpa using hq) with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨p0, hp0A, by simp [hp0eq], rfl⟩
      · exact ⟨p1, hp1A, by simp [hp1eq], rfl⟩
      · exact ⟨p2, hp2A, by simp [hp2eq], rfl⟩
  have hA0 : ∀ j : Fin 3, (({x, ws0 ⟨j.1, by omega⟩} : B), is0 j) ∈ A := fun j => by
    fin_cases j
    · exact (Prod.ext hp0eq rfl : p0 = ({x, u0}, p0.2)) ▸ hp0A
    · exact (Prod.ext hp1eq rfl : p1 = ({x, u1}, p1.2)) ▸ hp1A
    · exact (Prod.ext hp2eq rfl : p2 = ({x, u2}, p2.2)) ▸ hp2A
  -- Canonicalize via Fin 12 group action minimizing a0_key
  let mOf (g : Fin 12) (j : Fin 3) : Nat :=
    a0_mask5
      (decide (ws0 (a0_perm5 g 0) ∈ (Bs0 ⟨(a0_perm5 g ⟨j.1, by omega⟩).1, a0_perm5_lt3 g j⟩).1))
      (decide (ws0 (a0_perm5 g 1) ∈ (Bs0 ⟨(a0_perm5 g ⟨j.1, by omega⟩).1, a0_perm5_lt3 g j⟩).1))
      (decide (ws0 (a0_perm5 g 2) ∈ (Bs0 ⟨(a0_perm5 g ⟨j.1, by omega⟩).1, a0_perm5_lt3 g j⟩).1))
      (decide (ws0 (a0_perm5 g 3) ∈ (Bs0 ⟨(a0_perm5 g ⟨j.1, by omega⟩).1, a0_perm5_lt3 g j⟩).1))
      (decide (ws0 (a0_perm5 g 4) ∈ (Bs0 ⟨(a0_perm5 g ⟨j.1, by omega⟩).1, a0_perm5_lt3 g j⟩).1))
  let keyOf (g : Fin 12) : Nat := a0_key (mOf g 0) (mOf g 1) (mOf g 2)
  obtain ⟨g0, _, hg0min⟩ := exists_min_image (univ : Finset (Fin 12)) keyOf ⟨0, mem_univ _⟩
  let ws : Fin 5 → V := fun k => ws0 (a0_perm5 g0 k)
  let is : Fin 3 → I := fun j => is0 ⟨(a0_perm5 g0 ⟨j.1, by omega⟩).1, a0_perm5_lt3 g0 j⟩
  let Bs : Fin 3 → ↑(Triples M) := fun j => Bs0 ⟨(a0_perm5 g0 ⟨j.1, by omega⟩).1, a0_perm5_lt3 g0 j⟩
  have hws_inj : Function.Injective ws := hws0_inj.comp (a0_perm5_inj g0)
  have his_inj : Function.Injective is := by
    intro a b hab
    have h1 := his0_inj hab
    have h2 : a0_perm5 g0 ⟨a.1, by omega⟩ = a0_perm5 g0 ⟨b.1, by omega⟩ := Fin.ext (Fin.mk.inj h1)
    have h3 := a0_perm5_inj g0 h2
    exact Fin.ext (Fin.mk.inj h3)
  have hW_eq : W = {ws 0, ws 1, ws 2, ws 3, ws 4} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl <;>
        exact hws0_W _
    · rw [card_insert_of_notMem (by simp [hws_inj.ne]),
          card_insert_of_notMem (by simp [hws_inj.ne]),
          card_insert_of_notMem (by simp [hws_inj.ne]),
          card_pair (hws_inj.ne (by decide)), hWcard]
  have husedx : used c A x = {is 0, is 1, is 2} := by
    rw [husedx0]
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro col hcol
      have hk (k : Fin 3) : is0 k ∈ ({is0 0, is0 1, is0 2} : Finset I) := by fin_cases k <;> simp
      rcases (show col = is 0 ∨ col = is 1 ∨ col = is 2 by simpa using hcol) with rfl | rfl | rfl
      · exact hk _
      · exact hk _
      · exact hk _
    · rw [card_insert_of_notMem (by simp [his0_inj.ne]), card_pair (his0_inj.ne (by decide)),
          card_insert_of_notMem (by simp [his_inj.ne]), card_pair (his_inj.ne (by decide))]
  have hTxL_ws : TxL = {x, ws 3, ws 4} := by
    rw [hTxL_eq]
    rcases a0_perm5_34 g0 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp [ws, h3, h4, ws0]
    · simp only [ws, h3, h4, ws0, Matrix.cons_val_three, Matrix.cons_val_four]
      ext v; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
        fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
  have hw34_notP : ({ws 3, ws 4} : B) ∉ Pairs M := by
    intro hp
    have hpM : ({ws 3, ws 4} : B) ∈ M := (mem_filter.mp hp).1
    have hpL : ({ws 3, ws 4} : B) ∈ L := QuadCore.subset hM hpM
    have hne : ({ws 3, ws 4} : B) ≠ TxL := fun h => hTxL_notM (h ▸ hpM)
    have hlin := QuadFrame.linear hL _ hpL TxL (mem_filter.mp hTxL).1 hne
    have hsub : ({ws 3, ws 4} : B) ⊆ ({ws 3, ws 4} : B) ∩ TxL := fun v hv =>
      mem_inter.mpr ⟨hv, by rw [hTxL_ws]; rcases (show v = ws 3 ∨ v = ws 4 by simpa using hv) with rfl | rfl <;> simp⟩
    have hc := (card_le_card hsub).trans hlin
    rw [card_pair (hws_inj.ne (by decide))] at hc; omega
  have hcanon : a0_isCanon (mOf g0 0) (mOf g0 1) (mOf g0 2) = true := by
    unfold a0_isCanon
    rw [List.all_eq_true]
    intro h _
    simp only [decide_eq_true_eq]
    obtain ⟨gh, hgh⟩ := a0_perm5_group g0 h
    have hle := hg0min gh (mem_univ gh)
    have hpick : ∀ j : Fin 3, a0_applyPerm h (a0_pick3 (mOf g0 0) (mOf g0 1) (mOf g0 2) (a0_perm5 h ⟨j.1, by omega⟩).1) = mOf gh j := by
      intro j
      have hlt := a0_perm5_lt3 h j
      have hpeq : a0_pick3 (mOf g0 0) (mOf g0 1) (mOf g0 2) (a0_perm5 h ⟨j.1, by omega⟩).1 =
          mOf g0 ⟨(a0_perm5 h ⟨j.1, by omega⟩).1, hlt⟩ := by
        unfold a0_pick3
        generalize hidx : (a0_perm5 h ⟨j.1, by omega⟩).1 = idx at hlt ⊢
        interval_cases idx <;> rfl
      rw [hpeq]
      unfold a0_applyPerm
      have hbit : ∀ k : Fin 5, a0_bit (mOf g0 ⟨(a0_perm5 h ⟨j.1, by omega⟩).1, hlt⟩) (a0_perm5 h k).1 =
          decide (ws0 (a0_perm5 gh k) ∈ (Bs0 ⟨(a0_perm5 gh ⟨j.1, by omega⟩).1, a0_perm5_lt3 gh j⟩).1) := by
        intro k
        dsimp only [mOf]
        rw [a0_bit_mask5_fin (fun t => decide (ws0 (a0_perm5 g0 t) ∈ (Bs0 ⟨(a0_perm5 g0 ⟨(a0_perm5 h ⟨j.1, by omega⟩).1, by omega⟩).1, a0_perm5_lt3 g0 ⟨(a0_perm5 h ⟨j.1, by omega⟩).1, hlt⟩⟩).1)) (a0_perm5 h k)]
        rw [hgh k]
        have hidxj : a0_perm5 g0 ⟨(a0_perm5 h ⟨j.1, by omega⟩).1, by omega⟩ = a0_perm5 gh ⟨j.1, by omega⟩ := hgh ⟨j.1, by omega⟩
        simp only [hidxj]
      rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4]
    have hp0 : a0_applyPerm h (a0_pick3 (mOf g0 0) (mOf g0 1) (mOf g0 2) (a0_perm5 h 0).1) = mOf gh 0 := hpick 0
    have hp1 : a0_applyPerm h (a0_pick3 (mOf g0 0) (mOf g0 1) (mOf g0 2) (a0_perm5 h 1).1) = mOf gh 1 := hpick 1
    have hp2 : a0_applyPerm h (a0_pick3 (mOf g0 0) (mOf g0 1) (mOf g0 2) (a0_perm5 h 2).1) = mOf gh 2 := hpick 2
    rw [hp0, hp1, hp2]
    exact hle
  exact ⟨ws, is, Bs, TxL, hws_inj, his_inj, fun k => hws0_W _, hW_eq, husedx, hTxL, hTxL_notM, hTxL_ws, hw34_notP,
    fun j => by
      have hlt := a0_perm5_lt3 g0 j
      simpa only [ws, is] using hA0 ⟨(a0_perm5 g0 ⟨j.1, by omega⟩).1, hlt⟩,
    fun j => hBs0 _, hT12, h120, hcanon⟩

end E19H4Absorb7Pd9H2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 0 →
      (E19H4Absorb7Pd9H2.a0_Y5 M c A x).card = 0 → False

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 0 →
      2 ≤ (E19H4Absorb7Pd9H2.a0_Y5 M c A x).card →
      (E19H4Absorb7Pd9H2.a0_Y5 M c A x).card ≤ 3 → False

def H3 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 0 →
      4 ≤ (E19H4Absorb7Pd9H2.a0_Y5 M c A x).card → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 L M hL hM h9 hno6 c hc hbal hpos hr6 A hA hmin x hrx hac htd
  have hne1 := E19H4Absorb7Pd9H2.a0_y5_ne_one hA x
  by_cases h0 : (E19H4Absorb7Pd9H2.a0_Y5 M c A x).card = 0
  · exact h1 L M hL hM h9 hno6 c hc hbal hpos hr6 A hA hmin x hrx hac htd h0
  · by_cases hle3 : (E19H4Absorb7Pd9H2.a0_Y5 M c A x).card ≤ 3
    · exact h2 L M hL hM h9 hno6 c hc hbal hpos hr6 A hA hmin x hrx hac htd (by omega) hle3
    · exact h3 L M hL hM h9 hno6 c hc hbal hpos hr6 A hA hmin x hrx hac htd (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
/-! Reduction P4.H3.R1.H3.R1.H1.R1.H4.R1: |S7| = 1 via u0-minimal A and split u0 in {0,1,2,3}. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Entry Assign Valid remaining
  rdeg phi used tc pc ac td pd ti balScore csz cblk
  nb mem_nb nb_card pair2 ends mem_pair_ne
  d_bound pd_le_nine residual_split used_card
  valid_sub valid_ins used_sub erase_free fresh_erase erase_card_inc insert_card_inc
  free_disj_of_rem swap_rdeg_ge swap_rdeg phi_swap_eq mem_tc mem_pc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private State Snd State.mk State.m State.maxRd State.minU0 State.rYes State.rNo State.uYes State.uNo State.uLo State.rdLo State.rdHi State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges or12 or6 set4 popc6 get12 get6 get4 setRdLo setRdHi
  Snd Snd.mk checkStream checkStream_sound
  Snd.setRdLo_sound Snd.setRdHi_sound Snd.orRYes_sound Snd.orRNo_sound
  Snd.orUYes_sound Snd.orUNo_sound Snd.orANo_sound Snd.orAForb_sound Snd.addAEdge_sound
  IsMatchIn IsMaxMatchIn extend_maximal_matching IsForestOn deg_in_eq_nb_inter
  forest_insert_deg_le1 absorb_one_block not_self_nb good_blocks_lower_bound
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open scoped BigOperators
open Finset

namespace E19K6H1_H4R1

open E19K6 E19K6H1

private def okFalse (_ : State) : Bool := false

private lemma hok_false {L M : S} {hL : QuadFrame L} {hM : QuadCore L M}
    {c : Paint M 6} {hc : Proper c} {maxRd minU0 m : Nat}
    (vmap : Fin 12 ≃ V) (cmap : Fin 6 ≃ I) (A : Assign) (s : State)
    (_ : Snd hL hM hc maxRd minU0 m vmap cmap A s) (h : okFalse s = true) : False :=
  Bool.noConfusion h

private def u0MinProp (M : S) (c : Paint M 6) (A : Assign) (x0 : V) : Prop :=
  ∀ D, Valid c D → phi M D ≤ phi M A →
    (univ.filter fun v : V => rdeg M D v = 7).card = 1 →
    ∀ z : V, rdeg M D z = 7 → (used c A x0).card ≤ (used c D z).card

private lemma rdeg_eq_7_used_le_3 {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x0 : V} (hr7 : rdeg M A x0 = 7) : (used c A x0).card ≤ 3 := by
  have h1 := residual_split hA x0
  have h2 := pd_le_nine hM x0
  have h3 := d_bound hM x0
  have h4 := used_card hc hA x0
  omega

private lemma hminU0_of_u0Min {M : S} {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hu0min : u0MinProp M c A x0)
    {y w : V} {col : I}
    (he : ({x0, y} : B) ∈ remaining M A) (hcol : col ∉ used c A x0)
    (hp : (({y, w} : B), col) ∈ A) :
    (used c A x0).card + 1 ≤ (used c A w).card := by
  have hxy : x0 ≠ y := mem_pair_ne (mem_sdiff.mp he).1
  have hyw : y ≠ w := mem_pair_ne (hA.1 _ hp).1
  have hrg := swap_rdeg_ge hA hmin he hp hcol
  have hxw : x0 ≠ w := hrg.1
  have hle7 : ∀ v, rdeg M A v ≤ 7 := hle7_all A hA (le_refl _)
  have hw_le6 : rdeg M A w ≤ 6 := by
    have hmem0 : x0 ∈ univ.filter (fun v : V => rdeg M A v = 7) := mem_filter.mpr ⟨mem_univ _, hrx0⟩
    by_contra! hgt
    have hw7 : rdeg M A w = 7 := by have := hle7 w; omega
    have hmemw : w ∈ univ.filter (fun v : V => rdeg M A v = 7) := mem_filter.mpr ⟨mem_univ _, hw7⟩
    have h2 : 2 ≤ (univ.filter fun v : V => rdeg M A v = 7).card :=
      (card_pair hxw).symm ▸ card_le_card (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact hmem0; exact hmemw)
    omega
  have hrw6 : rdeg M A w = 6 := by omega
  obtain ⟨hD, hDx0, hDw, hrest⟩ := swap_rdeg hA hxy hxw hyw hp hcol he
  let D := insert (({x0, y} : B), col) (A.erase (({y, w} : B), col))
  have hphi_eq : phi M D = phi M A := by
    have h1 := phi_swap_eq (M := M) (A := A) (D := D) hxw hrest
    change phi M D + rdeg M A x0 * rdeg M A x0 + rdeg M A w * rdeg M A w =
      phi M A + rdeg M D x0 * rdeg M D x0 + rdeg M D w * rdeg M D w at h1
    have hDx0' : rdeg M D x0 = 6 := by change rdeg M D x0 + 1 = rdeg M A x0 at hDx0; omega
    have hDw' : rdeg M D w = 7 := by change rdeg M D w = rdeg M A w + 1 at hDw; omega
    rw [hrx0, hrw6, hDx0', hDw'] at h1; omega
  have hS7D : univ.filter (fun v : V => rdeg M D v = 7) = {w} := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hv7
      by_cases hvw : v = w
      · exact hvw
      · by_cases hvx : v = x0
        · rw [hvx] at hv7; change rdeg M D x0 + 1 = rdeg M A x0 at hDx0; omega
        · have hvA : rdeg M A v = 7 := by rw [← hrest v hvx hvw]; exact hv7
          have hmem0 : x0 ∈ univ.filter (fun u : V => rdeg M A u = 7) := mem_filter.mpr ⟨mem_univ _, hrx0⟩
          have hmemv : v ∈ univ.filter (fun u : V => rdeg M A u = 7) := mem_filter.mpr ⟨mem_univ _, hvA⟩
          have h2 : 2 ≤ (univ.filter fun u : V => rdeg M A u = 7).card :=
            (card_pair (Ne.symm hvx)).symm ▸ card_le_card (fun z hz => by
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl; exact hmem0; exact hmemv)
          omega
    · intro hvw; rw [hvw]; change rdeg M D w = rdeg M A w + 1 at hDw; omega
  have hS7D_card : (univ.filter fun v : V => rdeg M D v = 7).card = 1 := by rw [hS7D, card_singleton]
  have hDw7 : rdeg M D w = 7 := by change rdeg M D w = rdeg M A w + 1 at hDw; omega
  have hule := hu0min D hD (le_of_eq hphi_eq) hS7D_card w hDw7
  have hnot_in : (({x0, y} : B), col) ∉ A.erase (({y, w} : B), col) := fun h =>
    (mem_sdiff.mp he).2 (mem_image.mpr ⟨_, erase_subset _ _ h, rfl⟩)
  have hacw : ac D w + 1 = ac A w := by
    have h1 := insert_card_inc hnot_in w
    have h2 := erase_card_inc hp w
    dsimp only at h1 h2
    have hwx : w ∉ ({x0, y} : B) := by simp [hxw.symm, hyw.symm]
    have hww : w ∈ ({y, w} : B) := by simp
    simp only [hwx, ↓reduceIte] at h1
    simp only [hww, ↓reduceIte] at h2
    change ac D w = ac (A.erase (({y, w} : B), col)) w + 0 at h1
    omega
  have huA := used_card hc hA w
  have huD := used_card hc hD w
  change (used c D w).card = td M w + ac D w at huD
  change ac D w + 1 = ac A w at hacw
  omega

private lemma swap_recolor_alt {M : S} {c : Paint M 6} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 w : V} {c0 : I} (hp : (({x0, w} : B), c0) ∈ A) :
    ((univ : Finset I) \ used c A x0 ⊆ used c A w) ∨
    (∀ y ∈ nb (remaining M A) x0, c0 ∈ used c A y) := by
  by_cases hsub : (univ : Finset I) \ used c A x0 ⊆ used c A w
  · exact Or.inl hsub
  · right
    rw [subset_iff] at hsub; push Not at hsub
    obtain ⟨c', hc'F, hc'w⟩ := hsub
    have hc'x0 : c' ∉ used c A x0 := (mem_sdiff.mp hc'F).2
    let p : Entry := ({x0, w}, c0)
    let q : Entry := ({x0, w}, c')
    let R := A.erase p
    let D := insert q R
    have hR : Valid c R := valid_sub hA (erase_subset _ _)
    have hD : Valid c D := valid_ins hR (hA.1 p hp).1 (fresh_erase hA hp) (by
      intro v hv h
      have hu := used_sub (erase_subset p A) v h
      rcases (show v = x0 ∨ v = w by simpa [p] using hv) with rfl | rfl
      · exact hc'x0 hu
      · exact hc'w hu)
    have hqR : q ∉ R := fun h => fresh_erase hA hp (mem_image.mpr ⟨q, h, rfl⟩)
    have hacD : ∀ v, ac D v = ac A v := fun v => by
      have h1 := insert_card_inc hqR v
      have h2 := erase_card_inc hp v
      dsimp only [D, R, p, q] at h1 h2 ⊢; omega
    have hrdegD : ∀ v, rdeg M D v = rdeg M A v := fun v => by
      have h1 := residual_split hD v; have h2 := residual_split hA v; have h3 := hacD v; omega
    have hphiD : phi M D = phi M A := sum_congr rfl fun v _ => by rw [hrdegD v]
    have hminD : ∀ D', Valid c D' → phi M D ≤ phi M D' := fun D' hD' => hphiD.symm ▸ hmin D' hD'
    have hrem_eq : remaining M D = remaining M A := by
      have himg : D.image Prod.fst = A.image Prod.fst := by
        ext e; simp only [mem_image, D, R, mem_insert, mem_erase]
        constructor
        · rintro ⟨r, rfl | ⟨_, hrA⟩, rfl⟩
          · exact ⟨p, hp, rfl⟩
          · exact ⟨r, hrA, rfl⟩
        · rintro ⟨r, hrA, rfl⟩
          by_cases hrp : r = p
          · subst hrp; exact ⟨q, Or.inl rfl, rfl⟩
          · exact ⟨r, Or.inr ⟨hrp, hrA⟩, rfl⟩
      simp only [remaining, himg]
    have hc0_ne_c' : c0 ≠ c' := fun h => hc'x0 (h ▸ mem_union_right _ (mem_pc.mpr ⟨p, hp, by simp [p], rfl⟩))
    have hc0_not_D_x0 : c0 ∉ used c D x0 := by
      intro h; rcases mem_union.mp h with ht | hpc
      · obtain ⟨T, hxT, hTc⟩ := mem_tc.mp ht
        exact disjoint_left.mp ((hA.1 p hp).2 T hTc) hxT (by simp [p])
      · obtain ⟨r, hrD, hxr, hrc⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hrD with rfl | hrR
        · exact hc0_ne_c' hrc.symm
        · exact erase_free hA hp (by simp [p]) (mem_union_right _ (mem_pc.mpr ⟨r, hrR, hxr, hrc⟩))
    intro y hy
    have heyD : ({x0, y} : B) ∈ remaining M D := hrem_eq.symm ▸ mem_nb.mp hy
    have hdisj := free_disj_of_rem hD hminD heyD
    have hc0_in_Dy : c0 ∈ used c D y := by
      by_contra hnot
      exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨mem_univ _, hc0_not_D_x0⟩) (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
    rcases mem_union.mp hc0_in_Dy with ht | hpc
    · exact mem_union_left _ ht
    · obtain ⟨r, hrD, hyr, hrc⟩ := mem_pc.mp hpc
      rcases mem_insert.mp hrD with rfl | hrR
      · exact (hc0_ne_c' hrc.symm).elim
      · exact mem_union_right _ (mem_pc.mpr ⟨r, (mem_erase.mp hrR).2, hyr, hrc⟩)

private lemma card_bad_blocks_nb_le_one {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (R_good : Finset ↑(Triples M)) {E : S} {w : V} (hrw : (nb E w).card = 6) :
    (R_good.filter fun T => 4 ≤ (T.1 ∩ nb E w).card).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hne
  have ha4 : 4 ≤ (a.1 ∩ nb E w).card := (mem_filter.mp ha).2
  have hb4 : 4 ≤ (b.1 ∩ nb E w).card := (mem_filter.mp hb).2
  have hun : ((a.1 ∩ nb E w) ∪ (b.1 ∩ nb E w)).card ≤ 6 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hrw)
  have hinter := card_union_add_card_inter (a.1 ∩ nb E w) (b.1 ∩ nb E w)
  have hsub : (a.1 ∩ nb E w) ∩ (b.1 ∩ nb E w) ⊆ a.1 ∩ b.1 :=
    fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩
  have hlin : (a.1 ∩ b.1).card ≤ 1 :=
    QuadFrame.linear hL a.1 (QuadCore.subset hM (mem_filter.mp a.2).1)
      b.1 (QuadCore.subset hM (mem_filter.mp b.2).1) (fun h => hne (Subtype.ext h))
  have hle := card_le_card hsub
  omega

private lemma card_bad_blocks_pair_le_one {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (R_good : Finset ↑(Triples M)) {u v : V} (huv : u ≠ v) :
    (R_good.filter fun T => u ∈ T.1 ∧ v ∈ T.1).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hne
  have hsub : ({u, v} : B) ⊆ a.1 ∩ b.1 := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1⟩
    · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
  have h2 : 2 ≤ (a.1 ∩ b.1).card := (card_pair huv).symm ▸ card_le_card hsub
  have hlin : (a.1 ∩ b.1).card ≤ 1 :=
    QuadFrame.linear hL a.1 (QuadCore.subset hM (mem_filter.mp a.2).1)
      b.1 (QuadCore.subset hM (mem_filter.mp b.2).1) (fun h => hne (Subtype.ext h))
  omega

private lemma good_blocks_ge {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hS6Y : ∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) :
    let F := (univ : Finset I) \ used c A x0
    let Y := nb (remaining M A) x0
    let W := (univ : B) \ insert x0 Y
    let S6W := W.filter fun w => 6 ≤ rdeg M A w
    let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
    F.card * 7 ≤ 4 * R_good.card + 5 * S6W.card := by
  intro F Y W S6W R_good
  have hlb := good_blocks_lower_bound hL hM hc hA hmin hrx0 hS6Y
  have hYc : Y.card = 7 := by
    change (nb (remaining M A) x0).card = 7
    rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) x0]; exact hrx0
  have hsum : ∑ w ∈ S6W, (2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card) ≤
      5 * S6W.card := by
    have hpt : ∀ w ∈ S6W, 2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card ≤ 5 := by
      intro w hw
      have hrw6 : 6 ≤ rdeg M A w := (mem_filter.mp hw).2
      have hres := residual_split hA w
      have hvb := QuadCore.vertexBudget hM w
      have hpd_eq : pd M w = pairDegree M w := by
        unfold pd PairDegree Pairs; congr 1; ext e; simp [and_assoc]
      have htd_le : td M w ≤ largeDegree L w := by
        unfold td PairDegree Triples; rw [filter_filter]
        exact card_le_card (filter_subset_filter _ (QuadCore.subset hM))
      have hq_le : (M.filter fun b => b.card = 4 ∧ w ∈ b).card ≤ quadDegree L w :=
        card_le_card (filter_subset_filter _ (QuadCore.subset hM))
      have htc_le : (F ∩ tc c w).card ≤ td M w := by
        have h1 : (F ∩ tc c w).card ≤ (tc c w).card := card_le_card inter_subset_right
        have h2 : (tc c w).card = td M w := by
          have hu := used_card hc hA w
          have hdisj : Disjoint (tc c w) (pc A w) := disjoint_left.mpr fun i hti hpi => by
            obtain ⟨b, hwb, rfl⟩ := mem_tc.mp hti
            obtain ⟨p, hpA, hwp, hpc⟩ := mem_pc.mp hpi
            exact disjoint_left.mp ((hA.1 _ hpA).2 b hpc.symm) hwb hwp
          have hcu := card_union_of_disjoint hdisj
          change (used c A w).card = (tc c w).card + (pc A w).card at hcu
          have hpc : (pc A w).card ≤ ac A w := card_image_le
          have htc_ge : (tc c w).card ≤ td M w := by
            refine (card_image_le).trans ?_
            change (ti (M := M) w).card ≤ td M w
            unfold ti td PairDegree
            exact (card_bij (s := (Triples M).attach.filter fun T => w ∈ T.1) (t := (Triples M).filter fun e => w ∈ e) (fun (T : ↑(Triples M)) _ => T.1)
              (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)).le
          omega
        omega
      have hpc_le : (F ∩ pc A w).card ≤ ac A w := (card_le_card inter_subset_right).trans card_image_le
      omega
    have hs := sum_le_sum hpt
    rw [sum_const, smul_eq_mul, mul_comm] at hs
    exact hs
  dsimp only at hlb
  change F.card * Y.card ≤ 4 * R_good.card + ∑ w ∈ S6W, (2 * (F ∩ tc c w).card + (M.filter fun b => b.card = 4 ∧ w ∈ b).card + (F ∩ pc A w).card) at hlb
  rw [hYc] at hlb
  omega

private lemma exists_vmap_1_7 {Y W : B} {x0 : V}
    (hxY : x0 ∉ Y) (hxW : x0 ∉ W) (hYW : Disjoint Y W)
    (hY7 : Y.card = 7) (hW4 : W.card = 4) :
    ∃ vmap : Fin 12 ≃ V, vmap 0 = x0 ∧
      (∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 7 → vmap i ∈ Y) ∧
      (∀ i : Fin 12, 8 ≤ i.val → vmap i ∈ W) := by
  have hYeq : Nonempty (Fin 7 ≃ {v : V // v ∈ Y}) :=
    ⟨Fintype.equivOfCardEq (by simp [hY7])⟩
  have hWeq : Nonempty (Fin 4 ≃ {v : V // v ∈ W}) :=
    ⟨Fintype.equivOfCardEq (by simp [hW4])⟩
  obtain ⟨eY⟩ := hYeq; obtain ⟨eW⟩ := hWeq
  let f : Fin 12 → V := fun i =>
    if h0 : i.val = 0 then x0
    else if h7 : i.val ≤ 7 then (eY ⟨i.val - 1, by omega⟩).val
    else (eW ⟨i.val - 8, by omega⟩).val
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha0 hb0 hb7 ha7 hb7' ha7' hb7''
    · exact Fin.ext (by omega)
    · exact (hxY (hab ▸ (eY ⟨b.val - 1, by omega⟩).2)).elim
    · exact (hxW (hab ▸ (eW ⟨b.val - 8, by omega⟩).2)).elim
    · exact (hxY (hab.symm ▸ (eY ⟨a.val - 1, by omega⟩).2)).elim
    · have h := congrArg Fin.val (eY.injective (Subtype.ext hab)); dsimp only at h; exact Fin.ext (by omega)
    · exact (disjoint_left.mp hYW (eY ⟨a.val - 1, by omega⟩).2 (hab ▸ (eW ⟨b.val - 8, by omega⟩).2)).elim
    · exact (hxW (hab.symm ▸ (eW ⟨a.val - 8, by omega⟩).2)).elim
    · exact (disjoint_left.mp hYW (eY ⟨b.val - 1, by omega⟩).2 (hab.symm ▸ (eW ⟨a.val - 8, by omega⟩).2)).elim
    · have h := congrArg Fin.val (eW.injective (Subtype.ext hab)); dsimp only at h; exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩), ?_, ?_, ?_⟩
  · simp [f]
  · intro i h1 h7; simp only [Equiv.ofBijective_apply, f, show i.val ≠ 0 by omega, h7, ↓reduceDIte]; exact (eY _).2
  · intro i h8; simp only [Equiv.ofBijective_apply, f, show i.val ≠ 0 by omega, show ¬ i.val ≤ 7 by omega, ↓reduceDIte]; exact (eW _).2

private lemma exists_cmap_split {U : Finset I} {u0 : Nat} (hU : U.card = u0) (hu0 : u0 ≤ 6) :
    ∃ cmap : Fin 6 ≃ I,
      (∀ j : Fin 6, j.val < 6 - u0 → cmap j ∉ U) ∧
      (∀ j : Fin 6, 6 - u0 ≤ j.val → cmap j ∈ U) := by
  let F := (univ : Finset I) \ U
  have hFc : F.card = 6 - u0 := by
    have := card_sdiff_add_card_eq_card (subset_univ U)
    simp only [card_univ, Fintype.card_fin] at this
    change F.card + U.card = 6 at this; omega
  have hFeq : Nonempty (Fin (6 - u0) ≃ {i : I // i ∈ F}) :=
    ⟨Fintype.equivOfCardEq (by simp [hFc])⟩
  have hUeq : Nonempty (Fin u0 ≃ {i : I // i ∈ U}) :=
    ⟨Fintype.equivOfCardEq (by simp [hU])⟩
  obtain ⟨eF⟩ := hFeq; obtain ⟨eU⟩ := hUeq
  let g : Fin 6 → I := fun j =>
    if hj : j.val < 6 - u0 then (eF ⟨j.val, hj⟩).val
    else (eU ⟨j.val - (6 - u0), by omega⟩).val
  have hginj : Function.Injective g := by
    intro a b hab; dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · have h := congrArg Fin.val (eF.injective (Subtype.ext hab)); exact Fin.ext h
    · exact ((mem_sdiff.mp (eF ⟨a.val, ha⟩).2).2 (hab ▸ (eU ⟨b.val - (6 - u0), by omega⟩).2)).elim
    · exact ((mem_sdiff.mp (eF ⟨b.val, hb⟩).2).2 (hab.symm ▸ (eU ⟨a.val - (6 - u0), by omega⟩).2)).elim
    · have h := congrArg Fin.val (eU.injective (Subtype.ext hab)); dsimp only at h; exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp⟩), ?_, ?_⟩
  · intro j hj; simp only [Equiv.ofBijective_apply, g, hj, ↓reduceDIte]
    exact (mem_sdiff.mp (eF ⟨j.val, hj⟩).2).2
  · intro j hj; simp only [Equiv.ofBijective_apply, g, show ¬ j.val < 6 - u0 by omega, ↓reduceDIte]
    exact (eU ⟨j.val - (6 - u0), by omega⟩).2

private def baseRYes : Nat :=
  or12 (or12 (or12 (or12 (or12 (or12 (or12 0 0 1) 0 2) 0 3) 0 4) 0 5) 0 6) 0 7

private def baseRNo : Nat :=
  let rNoDiag := (List.range 12).foldl (fun acc v => or12 acc v v) 0
  or12 (or12 (or12 (or12 rNoDiag 0 8) 0 9) 0 10) 0 11

private def baseRdLo : Nat := set4 0 0 7

private def baseRdHi : Nat :=
  let rdHiAll := (List.range 12).foldl (fun acc v => set4 acc v 6) 0
  set4 rdHiAll 0 7

private def mkBaseState (u0 : Nat) : State :=
  let freeCnt := 6 - u0
  let uNo0 := (1 <<< freeCnt) - 1
  let uYes0 := 0x3f - uNo0
  State.mk 1 7 (u0 + 1) baseRYes baseRNo (or6 0 0 uYes0) (or6 0 0 uNo0) 0 baseRdLo baseRdHi 0 0 0 0 0 0 []

private lemma baseRYes_iff (u v : Fin 12) :
    (get12 baseRYes u.val).testBit v.val = true →
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 7) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 7) := by
  revert u v; decide

private lemma baseRNo_iff (u v : Fin 12) :
    (get12 baseRNo u.val).testBit v.val = true →
    u = v ∨ (u.val = 0 ∧ 8 ≤ v.val) ∨ (v.val = 0 ∧ 8 ≤ u.val) := by
  revert u v; decide

private lemma baseRYes_sym (u v : Fin 12) :
    (get12 baseRYes u.val).testBit v.val = (get12 baseRYes v.val).testBit u.val := by
  revert u v; decide

private lemma baseRNo_sym (u v : Fin 12) :
    (get12 baseRNo u.val).testBit v.val = (get12 baseRNo v.val).testBit u.val := by
  revert u v; decide

private lemma baseRNo_diag (v : Fin 12) :
    (get12 baseRNo v.val).testBit v.val = true := by
  revert v; decide

private lemma baseUYes_iff (u0 : Fin 4) (v : Fin 12) (j : Fin 6) :
    (get6 (or6 0 0 (0x3f - ((1 <<< (6 - u0.val)) - 1))) v.val).testBit j.val = true →
    v.val = 0 ∧ 6 - u0.val ≤ j.val := by
  revert u0 v j; decide

private lemma baseUNo_iff (u0 : Fin 4) (v : Fin 12) (j : Fin 6) :
    (get6 (or6 0 0 ((1 <<< (6 - u0.val)) - 1)) v.val).testBit j.val = true →
    v.val = 0 ∧ j.val < 6 - u0.val := by
  revert u0 v j; decide

private lemma get4_zero (v : Fin 12) : get4 0 v.val = 0 := by revert v; decide
private lemma baseRdLo_zero : get4 baseRdLo 0 = 7 := by decide
private lemma baseRdLo_ne (v : Fin 12) (hv : v ≠ 0) : get4 baseRdLo v.val = 0 := by revert v hv; decide
private lemma baseRdHi_zero : get4 baseRdHi 0 = 7 := by decide
private lemma baseRdHi_ne (v : Fin 12) (hv : v ≠ 0) : get4 baseRdHi v.val = 6 := by revert v hv; decide
private lemma baseRdHi_le7 (v : Fin 12) : get4 baseRdHi v.val ≤ 7 := by revert v; decide
private lemma get6_zero_tb (v : Fin 12) (j : Fin 6) : (get6 0 v.val).testBit j.val = false := by revert v j; decide
private lemma get12_zero_tb (u v : Fin 12) : (get12 0 u.val).testBit v.val = false := by revert u v; decide
private lemma zero_tb (v : Fin 12) : (0 : Nat).testBit v.val = false := by revert v; decide
private lemma zero_acCnt_eq (v : Fin 12) : get4 0 v.val = popc6 (get6 0 v.val) := by revert v; decide

private lemma snd_mkBaseState {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hle7_all : ∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1)
    {x0 : V} (hrx0 : rdeg M A x0 = 7)
    (hu0min : u0MinProp M c A x0)
    {u0 : Nat} (hu0 : (used c A x0).card = u0) (hu0_le3 : u0 ≤ 3)
    {vmap : Fin 12 ≃ V} {cmap : Fin 6 ≃ I}
    (hv0 : vmap 0 = x0)
    (hvY : ∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 7 → vmap i ∈ nb (remaining M A) x0)
    (hvW : ∀ i : Fin 12, 8 ≤ i.val → vmap i ∉ nb (remaining M A) x0)
    (hcF : ∀ j : Fin 6, j.val < 6 - u0 → cmap j ∉ used c A x0)
    (hcU : ∀ j : Fin 6, 6 - u0 ≤ j.val → cmap j ∈ used c A x0) :
    Snd hL hM hc 7 (u0 + 1) 1 vmap cmap A (mkBaseState u0) := by
  have hle7 : ∀ v, rdeg M A v ≤ 7 := hle7_all A hA (le_refl _)
  have hv_le6 : ∀ i : Fin 12, i ≠ 0 → rdeg M A (vmap i) ≤ 6 := by
    intro i hi
    have hne : vmap i ≠ x0 := fun h => hi (vmap.injective (h.trans hv0.symm))
    have hmem0 : x0 ∈ univ.filter (fun v : V => rdeg M A v = 7) := mem_filter.mpr ⟨mem_univ _, hrx0⟩
    by_contra! hgt
    have hi7 : rdeg M A (vmap i) = 7 := by have := hle7 (vmap i); omega
    have hmemi : vmap i ∈ univ.filter (fun v : V => rdeg M A v = 7) := mem_filter.mpr ⟨mem_univ _, hi7⟩
    have h2 : 2 ≤ (univ.filter fun v : V => rdeg M A v = 7).card :=
      (card_pair hne).symm ▸ card_le_card (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact hmemi; exact hmem0)
    omega
  refine Snd.mk hA hmin hle7 (by omega)
    (fun y w col _ he hcol hp => by
      rw [hv0] at he hcol
      have h := hminU0_of_u0Min hc hA hmin hle7_all hS7eq1 hrx0 hu0min he hcol hp
      omega)
    rfl (le_refl 1) rfl rfl
    (fun u v h => by
      rcases baseRYes_iff u v h with ⟨hu, hv1, hv7⟩ | ⟨hv, hu1, hu7⟩
      · have hu0' : u = 0 := Fin.ext hu; rw [hu0', hv0]; exact mem_nb.mp (hvY v hv1 hv7)
      · have hv0' : v = 0 := Fin.ext hv; rw [hv0', hv0, Finset.pair_comm]; exact mem_nb.mp (hvY u hu1 hu7))
    (fun u v h => by
      rcases baseRNo_iff u v h with rfl | ⟨hu, hv8⟩ | ⟨hv, hu8⟩
      · exact fun hmem => mem_pair_ne (mem_sdiff.mp hmem).1 rfl
      · have hu0' : u = 0 := Fin.ext hu; rw [hu0', hv0]; exact fun hmem => hvW v hv8 (mem_nb.mpr hmem)
      · have hv0' : v = 0 := Fin.ext hv; rw [hv0', hv0, Finset.pair_comm]; exact fun hmem => hvW u hu8 (mem_nb.mpr hmem))
    baseRYes_sym baseRNo_sym baseRNo_diag
    (fun v j h => by
      have h' := baseUYes_iff ⟨u0, by omega⟩ v j h
      have hv0' : v = 0 := Fin.ext h'.1; rw [hv0', hv0]; exact hcU j h'.2)
    (fun v j h => by
      have h' := baseUNo_iff ⟨u0, by omega⟩ v j h
      have hv0' : v = 0 := Fin.ext h'.1; rw [hv0', hv0]; exact hcF j h'.2)
    (fun v => by change get4 0 v.val ≤ _; rw [get4_zero v]; exact Nat.zero_le _)
    (fun v => by
      by_cases hv : v = 0
      · subst hv; change get4 baseRdLo 0 ≤ _; rw [baseRdLo_zero, hv0, hrx0]
      · change get4 baseRdLo v.val ≤ _; rw [baseRdLo_ne v hv]; exact Nat.zero_le _)
    (fun v => by
      by_cases hv : v = 0
      · subst hv; change rdeg M A (vmap 0) ≤ get4 baseRdHi 0; rw [baseRdHi_zero, hv0, hrx0]
      · change rdeg M A (vmap v) ≤ get4 baseRdHi v.val; rw [baseRdHi_ne v hv]; exact hv_le6 v hv)
    baseRdHi_le7
    (fun v j h => Bool.noConfusion ((get6_zero_tb v j).symm.trans h))
    (fun v j h => Bool.noConfusion ((get6_zero_tb v j).symm.trans h))
    (fun v j h => Bool.noConfusion ((get6_zero_tb v j).symm.trans h))
    (fun u v h => Bool.noConfusion ((get12_zero_tb u v).symm.trans h))
    (fun u v h => Bool.noConfusion ((get12_zero_tb u v).symm.trans h))
    (fun u v => by change (get12 0 u.val).testBit v.val = (get12 0 v.val).testBit u.val; rw [get12_zero_tb u v, get12_zero_tb v u])
    (fun u v h => Bool.noConfusion ((get12_zero_tb u v).symm.trans h))
    (fun u v => by change (get12 0 u.val).testBit v.val = (get12 0 v.val).testBit u.val; rw [get12_zero_tb u v, get12_zero_tb v u])
    zero_acCnt_eq
    (fun v h => Bool.noConfusion ((zero_tb v).symm.trans h))
    (fun _ h => nomatch h)
    List.nodup_nil

-- Shared matching / degree / forest helpers for H4 absorption proofs
private lemma isMatchIn_empty (E : S) (R : B) : IsMatchIn E R ∅ :=
  ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

private lemma isMatchIn_insert_edge {E : S} {R : B} {M0 : S} {a b : V}
    (hM : IsMatchIn E R M0) (he : ({a, b} : B) ∈ E) (ha : a ∈ R) (hb : b ∈ R)
    (hdisj : ∀ f ∈ M0, a ∉ f ∧ b ∉ f) :
    IsMatchIn E R (insert ({a, b} : B) M0) := by
  have hd : ∀ f ∈ M0, Disjoint ({a, b} : B) f := fun f hf => disjoint_left.mpr fun z hz hzf => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hdisj f hf).1 hzf
    · exact (hdisj f hf).2 hzf
  refine ⟨insert_subset he hM.1, ?_, ?_⟩
  · intro e he'
    rcases mem_insert.mp he' with rfl | hM'
    · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · exact hM.2.1 e hM'
  · intro e he' f hf' hef
    rcases mem_insert.mp he' with rfl | heM <;> rcases mem_insert.mp hf' with rfl | hfM
    · exact (hef rfl).elim
    · exact hd f hfM
    · exact (hd e heM).symm
    · exact hM.2.2 e heM f hfM hef

private lemma pairDegree_sdiff_one {E F : S} {v : V} {e1 : B}
    (he1E : e1 ∈ E) (he1F : e1 ∈ F) (hv1 : v ∈ e1) :
    PairDegree (E \ F) v + 1 ≤ PairDegree E v := by
  have hsub : insert e1 ((E \ F).filter fun e => v ∈ e) ⊆ E.filter fun e => v ∈ e := fun e he => by
    rcases mem_insert.mp he with rfl | hrest
    · exact mem_filter.mpr ⟨he1E, hv1⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hrest).1).1, (mem_filter.mp hrest).2⟩
  have hnot : e1 ∉ (E \ F).filter fun e => v ∈ e := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 he1F
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hnot] at hle
  change PairDegree (E \ F) v + 1 ≤ PairDegree E v at hle; exact hle

private lemma pairDegree_sdiff_two {E F : S} {v : V} {e1 e2 : B}
    (he1E : e1 ∈ E) (he2E : e2 ∈ E) (he1F : e1 ∈ F) (he2F : e2 ∈ F)
    (hv1 : v ∈ e1) (hv2 : v ∈ e2) (hne : e1 ≠ e2) :
    PairDegree (E \ F) v + 2 ≤ PairDegree E v := by
  have hsub : ({e1, e2} : S) ∪ ((E \ F).filter fun e => v ∈ e) ⊆ E.filter fun e => v ∈ e := fun e he => by
    rcases mem_union.mp he with h12 | hrest
    · simp only [mem_insert, mem_singleton] at h12
      rcases h12 with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
    · obtain ⟨heEF, hve⟩ := mem_filter.mp hrest
      exact mem_filter.mpr ⟨(mem_sdiff.mp heEF).1, hve⟩
  have hdisj : Disjoint ({e1, e2} : S) ((E \ F).filter fun e => v ∈ e) := disjoint_left.mpr fun e h12 hrest => by
    have hnotF := (mem_sdiff.mp (mem_filter.mp hrest).1).2
    simp only [mem_insert, mem_singleton] at h12
    rcases h12 with rfl | rfl <;> exact hnotF (by assumption)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_pair hne] at hle
  change 2 + PairDegree (E \ F) v ≤ PairDegree E v at hle; omega

private lemma mem_biUnion_id {M0 : S} {v : V} : v ∈ M0.biUnion id ↔ ∃ e ∈ M0, v ∈ e := by
  simp [mem_biUnion]

private lemma block_no_pair_edge {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {A : Assign} {T : ↑(Triples M)} {a b : V} (ha : a ∈ T.1) (hb : b ∈ T.1) :
    ({a, b} : B) ∉ remaining M A := by
  intro hrem
  have hp := (mem_sdiff.mp hrem).1
  have hab : a ≠ b := mem_pair_ne hp
  have hne : ({a, b} : B) ≠ T.1 := fun h => by
    have h2 : ({a, b} : B).card = 2 := card_pair hab
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    rw [h] at h2; omega
  have hlin := QuadFrame.linear hL {a, b} (QuadCore.subset hM (mem_filter.mp hp).1)
    T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
  have hsub : ({a, b} : B) ⊆ ({a, b} : B) ∩ T.1 := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨by simp, ha⟩
    · exact mem_inter.mpr ⟨by simp, hb⟩
  have h2 : 2 ≤ (({a, b} : B) ∩ T.1).card := (card_pair hab).symm ▸ card_le_card hsub
  omega

private lemma block_no_assign_edge {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {T : ↑(Triples M)} {a b : V} (ha : a ∈ T.1) (hb : b ∈ T.1) :
    ({a, b} : B) ∉ A.image Prod.fst := by
  intro himg
  obtain ⟨p, hpA, hpeq⟩ := mem_image.mp himg
  have hp : ({a, b} : B) ∈ Pairs M := hpeq ▸ (hA.1 p hpA).1
  have hab : a ≠ b := mem_pair_ne hp
  have hne : ({a, b} : B) ≠ T.1 := fun h => by
    have h2 : ({a, b} : B).card = 2 := card_pair hab
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    rw [h] at h2; omega
  have hlin := QuadFrame.linear hL {a, b} (QuadCore.subset hM (mem_filter.mp hp).1)
    T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
  have hsub : ({a, b} : B) ⊆ ({a, b} : B) ∩ T.1 := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨by simp, ha⟩
    · exact mem_inter.mpr ⟨by simp, hb⟩
  have h2 : 2 ≤ (({a, b} : B) ∩ T.1).card := (card_pair hab).symm ▸ card_le_card hsub
  omega

private lemma forest_of_card_le_four_no_tri_no_c4 {E' : S}
    (h2 : ∀ e ∈ E', e.card = 2) {Z : B} (hZ4 : Z.card ≤ 4)
    (hnotri : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, a ≠ b → a ≠ c → b ≠ c →
      ({a, b} : B) ∈ E' → ({a, c} : B) ∈ E' → ({b, c} : B) ∈ E' → False)
    (hnoc4 : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ d ∈ Z,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b} : B) ∈ E' → ({b, c} : B) ∈ E' → ({c, d} : B) ∈ E' → ({d, a} : B) ∈ E' →
      ({a, c} : B) ∉ E' → ({b, d} : B) ∉ E' → False) :
    IsForestOn E' Z := by
  intro X hXZ hne
  by_contra! hall
  have hdeg2 : ∀ v ∈ X, 2 ≤ (nb E' v ∩ X).card := fun v hv => by
    have := hall v hv; rw [deg_in_eq_nb_inter h2 hv] at this; omega
  have hX4 : X.card ≤ 4 := (card_le_card hXZ).trans hZ4
  obtain ⟨v0, hv0⟩ := hne
  have hv0_not : v0 ∉ nb E' v0 ∩ X := fun h => by
    have he := mem_nb.mp (mem_inter.mp h).1; have := h2 _ he; simp at this
  have hX3 : 3 ≤ X.card := by
    have hsub : insert v0 (nb E' v0 ∩ X) ⊆ X := insert_subset hv0 inter_subset_right
    have hle := card_le_card hsub; rw [card_insert_of_notMem hv0_not] at hle
    have := hdeg2 v0 hv0; omega
  by_cases hXc3 : X.card = 3
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hXc3
    have hdeg_a := hdeg2 a (by simp)
    have hdeg_b := hdeg2 b (by simp)
    have ha_sub : nb E' a ∩ {a, b, c} ⊆ {b, c} := fun z hz => by
      have hzX := (mem_inter.mp hz).2
      have hza : z ≠ a := fun h => by subst h; have := h2 _ (mem_nb.mp (mem_inter.mp hz).1); simp at this
      simp only [mem_insert, mem_singleton] at hzX ⊢; tauto
    have ha_eq : nb E' a ∩ {a, b, c} = {b, c} := eq_of_subset_of_card_le ha_sub (by rw [card_pair hbc]; exact hdeg_a)
    have habE : ({a, b} : B) ∈ E' := mem_nb.mp (mem_inter.mp (ha_eq.symm ▸ (by simp : b ∈ ({b, c} : B)))).1
    have hacE : ({a, c} : B) ∈ E' := mem_nb.mp (mem_inter.mp (ha_eq.symm ▸ (by simp : c ∈ ({b, c} : B)))).1
    have hb_sub : nb E' b ∩ {a, b, c} ⊆ {a, c} := fun z hz => by
      have hzX := (mem_inter.mp hz).2
      have hzb : z ≠ b := fun h => by subst h; have := h2 _ (mem_nb.mp (mem_inter.mp hz).1); simp at this
      simp only [mem_insert, mem_singleton] at hzX ⊢; tauto
    have hb_eq : nb E' b ∩ {a, b, c} = {a, c} := eq_of_subset_of_card_le hb_sub (by rw [card_pair hac]; exact hdeg_b)
    have hbcE : ({b, c} : B) ∈ E' := mem_nb.mp (mem_inter.mp (hb_eq.symm ▸ (by simp : c ∈ ({a, c} : B)))).1
    exact hnotri a (hXZ (by simp)) b (hXZ (by simp)) c (hXZ (by simp)) hab hac hbc habE hacE hbcE
  · have hXc4 : X.card = 4 := by omega
    obtain ⟨v1, v2, hv12, hv1X, hv2X⟩ : ∃ v1 v2, v1 ≠ v2 ∧ v1 ∈ nb E' v0 ∩ X ∧ v2 ∈ nb E' v0 ∩ X := by
      have h2' := hdeg2 v0 hv0
      obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (nb E' v0 ∩ X).card)
      obtain ⟨v2, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hv1]; omega : 0 < ((nb E' v0 ∩ X).erase v1).card)
      exact ⟨v1, v2, (mem_erase.mp hv2).1.symm, hv1, (mem_erase.mp hv2).2⟩
    have hv01 : v0 ≠ v1 := fun h => by subst h; exact hv0_not hv1X
    have hv02 : v0 ≠ v2 := fun h => by subst h; exact hv0_not hv2X
    have h3sub : ({v0, v1, v2} : B) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact hv0; exact (mem_inter.mp hv1X).2; exact (mem_inter.mp hv2X).2
    have hdiff_pos : 0 < (X \ {v0, v1, v2}).card := by
      rw [card_sdiff_of_subset h3sub, hXc4]
      have hc3 : ({v0, v1, v2} : B).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv01, hv02]), card_pair hv12]
      omega
    obtain ⟨v3, hv3⟩ := card_pos.mp hdiff_pos
    have hv3X : v3 ∈ X := (mem_sdiff.mp hv3).1
    have hv3_not : v3 ∉ ({v0, v1, v2} : B) := (mem_sdiff.mp hv3).2
    have hv03 : v0 ≠ v3 := fun h => hv3_not (by simp [h])
    have hv13 : v1 ≠ v3 := fun h => hv3_not (by simp [h])
    have hv23 : v2 ≠ v3 := fun h => hv3_not (by simp [h])
    have hXeq : X = {v0, v1, v2, v3} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hv0
        · exact (mem_inter.mp hv1X).2
        · exact (mem_inter.mp hv2X).2
        · exact hv3X
      · rw [hXc4, card_insert_of_notMem (by simp [hv01, hv02, hv03]),
            card_insert_of_notMem (by simp [hv12, hv13]), card_pair hv23]
    have he01 : ({v0, v1} : B) ∈ E' := mem_nb.mp (mem_inter.mp hv1X).1
    have he02 : ({v0, v2} : B) ∈ E' := mem_nb.mp (mem_inter.mp hv2X).1
    have hv0Z := hXZ hv0; have hv1Z := hXZ (mem_inter.mp hv1X).2
    have hv2Z := hXZ (mem_inter.mp hv2X).2; have hv3Z := hXZ hv3X
    have hno12 : ({v1, v2} : B) ∉ E' := fun h => hnotri v0 hv0Z v1 hv1Z v2 hv2Z hv01 hv02 hv12 he01 he02 h
    have h13 : ({v1, v3} : B) ∈ E' := by
      have h1d := hdeg2 v1 (mem_inter.mp hv1X).2
      by_contra hno13
      have hsub : nb E' v1 ∩ X ⊆ {v0} := fun z hz => by
        have hzX : z ∈ ({v0, v1, v2, v3} : B) := hXeq ▸ (mem_inter.mp hz).2
        have hze := mem_nb.mp (mem_inter.mp hz).1
        simp only [mem_insert, mem_singleton] at hzX ⊢
        rcases hzX with rfl | rfl | rfl | rfl
        · rfl
        · have := h2 _ hze; simp at this
        · exact (hno12 hze).elim
        · exact (hno13 hze).elim
      have := (card_le_card hsub).trans (by simp : ({v0} : B).card ≤ 1); omega
    have h23 : ({v2, v3} : B) ∈ E' := by
      have h2d := hdeg2 v2 (mem_inter.mp hv2X).2
      by_contra hno23
      have hsub : nb E' v2 ∩ X ⊆ {v0} := fun z hz => by
        have hzX : z ∈ ({v0, v1, v2, v3} : B) := hXeq ▸ (mem_inter.mp hz).2
        have hze := mem_nb.mp (mem_inter.mp hz).1
        simp only [mem_insert, mem_singleton] at hzX ⊢
        rcases hzX with rfl | rfl | rfl | rfl
        · rfl
        · exact (hno12 (Finset.pair_comm v2 z ▸ hze)).elim
        · have := h2 _ hze; simp at this
        · exact (hno23 hze).elim
      have := (card_le_card hsub).trans (by simp : ({v0} : B).card ≤ 1); omega
    have hno03 : ({v0, v3} : B) ∉ E' := fun h => hnotri v0 hv0Z v1 hv1Z v3 hv3Z hv01 hv03 hv13 he01 h h13
    exact hnoc4 v0 hv0Z v1 hv1Z v3 hv3Z v2 hv2Z hv01 hv03 hv02 hv13 hv12 hv23.symm
      he01 h13 (Finset.pair_comm v2 v3 ▸ h23) (Finset.pair_comm v0 v2 ▸ he02) hno03 hno12

private lemma forest_of_subset {E' : S} {Z1 Z2 : B} (hsub : Z1 ⊆ Z2) (hF : IsForestOn E' Z2) :
    IsForestOn E' Z1 := fun X hX hne => hF X (hX.trans hsub) hne

private lemma forest_empty {E' : S} : IsForestOn E' ∅ :=
  fun _ hX hne => by obtain ⟨v, hv⟩ := hne; exact (notMem_empty v (hX hv)).elim

private lemma forest_of_card_le_two {E' : S} (h2 : ∀ e ∈ E', e.card = 2) {Z : B} (hZ : Z.card ≤ 2) :
    IsForestOn E' Z := by
  intro X hXZ hne
  obtain ⟨v, hvX⟩ := hne
  refine ⟨v, hvX, ?_⟩
  rw [deg_in_eq_nb_inter h2 hvX]
  have hsub : nb E' v ∩ X ⊆ X.erase v := fun u hu =>
    mem_erase.mpr ⟨fun h => by subst h; have := h2 _ (mem_nb.mp (mem_inter.mp hu).1); simp at this, (mem_inter.mp hu).2⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hvX] at hle
  have hXc : X.card ≤ 2 := (card_le_card hXZ).trans hZ
  omega

private lemma exists_u0_min_assign {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (hS7eq1 : (univ.filter fun v : V => rdeg M A v = 7).card = 1) :
    ∃ A' : Assign, Valid c A' ∧ (∀ D, Valid c D → phi M A' ≤ phi M D) ∧
      phi M A' = phi M A ∧
      (univ.filter fun v : V => rdeg M A' v = 7).card = 1 ∧
      ∃ x0 : V, rdeg M A' x0 = 7 ∧ u0MinProp M c A' x0 := by
  classical
  let Cand := ((Pairs M).product (univ : Finset I)).powerset.filter fun D =>
    Valid c D ∧ phi M D ≤ phi M A ∧ (univ.filter fun v : V => rdeg M D v = 7).card = 1
  have hAsub : A ⊆ (Pairs M).product (univ : Finset I) := fun p hp =>
    mem_product.mpr ⟨(hA.1 p hp).1, mem_univ _⟩
  have hAne : Cand.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hAsub, hA, le_refl _, hS7eq1⟩⟩
  let uScore (D : Assign) : Nat :=
    ∑ v ∈ univ.filter (fun v : V => rdeg M D v = 7), (used c D v).card
  obtain ⟨A', hA'C, hA'min⟩ := exists_min_image Cand uScore hAne
  obtain ⟨hA'v, hA'phi_le, hA'S7⟩ := (mem_filter.mp hA'C).2
  have hA'phi : phi M A' = phi M A := le_antisymm hA'phi_le (hmin A' hA'v)
  obtain ⟨x0, hx0⟩ := card_eq_one.mp hA'S7
  have hrx0 : rdeg M A' x0 = 7 := by
    have hmem : x0 ∈ univ.filter (fun v : V => rdeg M A' v = 7) := by rw [hx0]; exact mem_singleton_self x0
    exact (mem_filter.mp hmem).2
  refine ⟨A', hA'v, fun D hD => hA'phi.symm ▸ hmin D hD, hA'phi, hA'S7, x0, hrx0, ?_⟩
  intro D hDv hDphi hDS7 z hrz
  have hDsub : D ⊆ (Pairs M).product (univ : Finset I) := fun p hp =>
    mem_product.mpr ⟨(hDv.1 p hp).1, mem_univ _⟩
  have hDC : D ∈ Cand := mem_filter.mpr ⟨mem_powerset.mpr hDsub, hDv, hA'phi ▸ hDphi, hDS7⟩
  have hle := hA'min D hDC
  have hS7D_eq : univ.filter (fun v : V => rdeg M D v = 7) = {z} := by
    obtain ⟨w, hw⟩ := card_eq_one.mp hDS7
    have hzm : z ∈ ({w} : B) := hw ▸ mem_filter.mpr ⟨mem_univ _, hrz⟩
    rw [← mem_singleton.mp hzm] at hw; exact hw
  have hsA' : uScore A' = (used c A' x0).card := by simp [uScore, hx0]
  have hsD : uScore D = (used c D z).card := by simp [uScore, hS7D_eq]
  omega

end E19K6H1_H4R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open E19K6 E19K6H1 E19K6H1_H4R1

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
    (used c A x0).card = 0 → False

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
    (used c A x0).card = 1 → False

def H3 : Prop :=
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
    (used c A x0).card = 2 → False

def H4 : Prop :=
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
    (used c A x0).card = 3 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1
  obtain ⟨A', hA', hmin', hphi', hS7', x0, hrx0, hu0min⟩ := exists_u0_min_assign hA hmin hS7eq1
  have hle7' : ∀ D, Valid c D → phi M D ≤ phi M A' → ∀ v : V, rdeg M D v ≤ 7 :=
    fun D hD hle => hle7_all D hD (hphi' ▸ hle)
  have hu3 := rdeg_eq_7_used_le_3 hM hc hA' hrx0
  interval_cases hu : (used c A' x0).card
  · exact h1 L M hL hM htwo h7 c hc hbal A' hA' hmin' hle7' hS7' x0 hrx0 hu0min hu
  · exact h2 L M hL hM htwo h7 c hc hbal A' hA' hmin' hle7' hS7' x0 hrx0 hu0min hu
  · exact h3 L M hL hM htwo h7 c hc hbal A' hA' hmin' hle7' hS7' x0 hrx0 hu0min hu
  · exact h4 L M hL hM htwo h7 c hc hbal A' hA' hmin' hle7' hS7' x0 hrx0 hu0min hu

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

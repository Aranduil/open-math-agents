import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-! The color size two case has one more large block in the color of the
block through x. Its size and the number of assigned pairs of that color
determine the sum of the two vertex counts. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9


open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples csz cblk pd remaining nb used ac td rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3 SubA2Frame.Tx
  SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw34
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq
  SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  suba2_color_used_card suba2_sum_V_split suba2_sum_I_split uFOf suba2_used_x suba2_full_Y
  suba2_swap_add_r5 suba2_edge_cov suba2_f_pair_rdeg_ge5 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.nonemptyColors Circumstances.minimal
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge
  colorSize oneQuadThirteen finalSubcases
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

private abbrev w0 (D : Circumstances) := SubA2Frame.w0 (Circumstances.labels D)
private abbrev w1 (D : Circumstances) := SubA2Frame.w1 (Circumstances.labels D)
private abbrev w2 (D : Circumstances) := SubA2Frame.w2 (Circumstances.labels D)
private abbrev i0 (D : Circumstances) := SubA2Frame.i0 (Circumstances.labels D)
private abbrev i1 (D : Circumstances) := SubA2Frame.i1 (Circumstances.labels D)
private abbrev i2 (D : Circumstances) := SubA2Frame.i2 (Circumstances.labels D)
private abbrev i3 (D : Circumstances) := SubA2Frame.i3 (Circumstances.labels D)

private abbrev W (D : Circumstances) : B := {w0 D, w1 D, w2 D}
private abbrev Y (D : Circumstances) : B := nb (remaining (Circumstances.M D) (Circumstances.A D)) (Circumstances.x D)
private abbrev O (D : Circumstances) : Finset I := {i0 D, i1 D, i2 D}
private abbrev F (D : Circumstances) : Finset I := univ \ insert (i3 D) (O D)
private abbrev use0 (D : Circumstances) (v : V) : Prop :=
  i3 D ∈ used (Circumstances.c D) (Circumstances.A D) v

private def wCount (D : Circumstances) := ((W D).filter (use0 D)).card
private def yCount (D : Circumstances) := ((Y D).filter (use0 D)).card

private abbrev quadColors (D : Circumstances) :=
  ((Triples (Circumstances.M D)).attach.filter fun T => T.1.card = 4).image (Circumstances.c D)


private abbrev W34 (D : Circumstances) : B :=
  {SubA2Frame.w3 (Circumstances.labels D), SubA2Frame.w4 (Circumstances.labels D)}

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

private abbrev countsMatch (D : Circumstances) : Prop :=
  (wCount D = 1 ∧ yCount D = 2) ∨ (wCount D = 2 ∧ yCount D = 1)

private abbrev low (D : Circumstances) : Prop :=
  (∀ y ∈ Y D, rdeg (Circumstances.M D) (Circumstances.A D) y < 5) ∧
    (∀ w ∈ W D, ¬ (5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) w ∧
      2 ≤ ac (Circumstances.A D) w ∧
      ¬ (rdeg (Circumstances.M D) (Circumstances.A D) w = 6 ∧
        ac (Circumstances.A D) w = 4 ∧ td (Circumstances.M D) w = 0) ∧
      (rdeg (Circumstances.M D) (Circumstances.A D) w ≠ 5 ∨ use0 D w ∨
        6 ≤ 2 + wCount D + yCount D))) ∧
    (∀ w ∈ W34 D, ¬ (5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) w ∧
      1 ≤ ac (Circumstances.A D) w ∧
      1 ≤ uFOf (F D) (Circumstances.c D) (Circumstances.A D) w))

private abbrev paletteMatches (D : Circumstances) : Prop :=
    ((F D).filter fun i => csz (Circumstances.c D) i = 3).card = 2 ∧
    ((O D).filter fun i => csz (Circumstances.c D) i = 3).card = 0 ∧
    ((∃ i ∈ F D, i ∈ quadColors D) ∨
      (∃ i ∈ O D, i ∈ quadColors D ∧ csz (Circumstances.c D) i = 1))

private lemma c0Outside_le (D : Circumstances) (hw : wCount D + yCount D = 3) :
    ((univ : Finset V).filter fun v => v ≠ Circumstances.x D ∧ use0 D v).card ≤ 5 := by
  let weight := fun v : V => if v ≠ Circumstances.x D ∧ use0 D v then 1 else (0 : Nat)
  have sum_bound (U : Finset V) :
      ∑ v ∈ U, weight v ≤ (U.filter (use0 D)).card := by
    calc
      _ ≤ ∑ v ∈ U, (if use0 D v then 1 else 0 : Nat) := by
        apply sum_le_sum
        intro v _
        by_cases hv : use0 D v
        · by_cases hx : v ≠ Circumstances.x D <;> simp [weight, hv, hx]
        · simp [weight, hv]
      _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hW := sum_bound (W D)
  have hY := sum_bound (Y D)
  have h34 : ∑ v ∈ W34 D, weight v ≤ 2 := by
    have hsum := (sum_bound (W34 D)).trans (card_le_card (filter_subset _ _))
    have hc : (W34 D).card ≤ 2 := by
      rcases (card_pair_eq_one_or_two (a := SubA2Frame.w3 (Circumstances.labels D))
        (b := SubA2Frame.w4 (Circumstances.labels D))) with h | h <;>
        change (W34 D).card = _ at h <;> omega
    exact hsum.trans hc
  have hsum : ∑ v : V, weight v =
      weight (Circumstances.x D) + (∑ v ∈ W D, weight v) +
        (∑ v ∈ W34 D, weight v) + (∑ v ∈ Y D, weight v) :=
    suba2_sum_V_split (Circumstances.labels D) weight
  have hx : weight (Circumstances.x D) = 0 := by simp [weight]
  have heq : (∑ v : V, weight v) =
      ((univ : Finset V).filter fun v => v ≠ Circumstances.x D ∧ use0 D v).card := by
    unfold weight
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  change (∑ v ∈ W D, weight v) ≤ wCount D at hW
  change (∑ v ∈ Y D, weight v) ≤ yCount D at hY
  omega

private lemma noFPairY (D : Circumstances) (h : low D)
    (hwy : wCount D + yCount D = 3) {f : I} (hf : f ∈ F D)
    {y z : V} (hy : y ∈ Y D)
    (hp : (({y, z} : B), f) ∈ Circumstances.A D) : False := by
  let x := Circumstances.x D
  let M := Circumstances.M D
  let A := Circumstances.A D
  let c := Circumstances.c D
  have hA := Circumstances.valid D
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hfx : f ∉ used c A x := by
    rw [suba2_used_x (Circumstances.proper D) hA (Circumstances.assignedThree D)
      (Circumstances.oneLarge D) (Circumstances.labels D)]
    exact hf'
  have hzx : z ≠ x := by
    intro hz
    exact hfx (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [hz], rfl⟩))
  have hxy : ({x, y} : B) ∈ remaining M A := mem_nb.mp hy
  have hz5 := suba2_f_pair_rdeg_ge5 hA (Circumstances.minimal D) hzx.symm
    (Circumstances.residualSix D) hxy hp hfx
  have hY : ∀ v ∈ Y D, rdeg M A v < 5 := h.1
  have hzY : z ∉ Y D := fun hz => (Nat.not_lt_of_ge hz5) (hY z hz)
  have hzW : z ∈ W D ∪ W34 D := by
    have h' : z ∈ univ \ insert x (Y D) :=
      mem_sdiff.mpr ⟨mem_univ z, by simp [hzx, hzY]⟩
    rw [SubA2Frame.hWeq (Circumstances.labels D)] at h'
    simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at h' ⊢
    tauto
  have hzAssign : 1 ≤ ac A z := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp, by simp⟩⟩
  rcases mem_union.mp hzW with hzW | hz34
  · have hzX : ∃ p ∈ A, x ∈ p.1 ∧ z ∈ p.1 := by
      rcases (show z = w0 D ∨ z = w1 D ∨ z = w2 D by simpa only [W, mem_insert, mem_singleton] using hzW)
        with rfl | rfl | rfl
      · exact ⟨_, SubA2Frame.hp0 (Circumstances.labels D), by simp [x], by simp⟩
      · exact ⟨_, SubA2Frame.hp1 (Circumstances.labels D), by simp [x], by simp⟩
      · exact ⟨_, SubA2Frame.hp2 (Circumstances.labels D), by simp [x], by simp⟩
    obtain ⟨p, hpA, hxp, hzp⟩ := hzX
    have hxyNe := mem_pair_ne (mem_sdiff.mp hxy).1
    have hne : p ≠ (({y, z} : B), f) := fun he => by
      rw [he] at hxp
      simp [hxyNe, hzx.symm] at hxp
    have hz2 : 2 ≤ ac A z := by
      have hle := card_le_card (show {p, (({y, z} : B), f)} ⊆ A.filter (fun e => z ∈ e.1) from
        insert_subset (mem_filter.mpr ⟨hpA, hzp⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hp, by simp⟩)))
      rw [card_pair hne] at hle
      exact hle
    have hneCase : ¬ (rdeg M A z = 6 ∧ ac A z = 4 ∧ td M z = 0) := by
      rintro ⟨h6, h4, _⟩
      have hsplit := residual_split hA z
      have hb : pd M z ≤ 9 := pd_le_nine (Circumstances.core D) z
      change rdeg M A z + ac A z = pd M z at hsplit
      omega
    have hW : ∀ w ∈ W D, ¬ (5 ≤ rdeg M A w ∧ 2 ≤ ac A w ∧
        ¬ (rdeg M A w = 6 ∧ ac A w = 4 ∧ td M w = 0) ∧
        (rdeg M A w ≠ 5 ∨ use0 D w ∨ 6 ≤ 2 + wCount D + yCount D)) := h.2.1
    have hzEq : rdeg M A z = 5 := by
      by_contra hn
      exact hW z hzW ⟨hz5, hz2, hneCase, Or.inl hn⟩
    have hzNo : ¬ use0 D z := fun hz => hW z hzW ⟨hz5, hz2, hneCase, Or.inr (Or.inl hz)⟩
    have hyYes : use0 D y :=
      suba2_swap_add_r5 (Circumstances.proper D) hA (Circumstances.minimal D)
        (Circumstances.residualSix D) (Circumstances.assignedThree D)
        (Circumstances.oneLarge D) (Circumstances.labels D) hy hf' hzEq
        (by simpa only [Finset.pair_comm z y] using hp) hzNo
    let N := nb (remaining M A) z
    have hNy : y ∉ N := by
      intro h
      have hr : ({z, y} : B) ∈ remaining M A := mem_nb.mp h
      exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨_, hp, Finset.pair_comm _ _⟩)
    have hN : N.card = 5 := by
      have hn := nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) z
      change N.card = rdeg M A z at hn
      exact hn.trans hzEq
    have hsub : insert y N ⊆ (univ : Finset V).filter (fun v => v ≠ x ∧ use0 D v) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨mem_univ _, hxyNe.symm, hyYes⟩
      · have hr : ({z, v} : B) ∈ remaining M A := mem_nb.mp hv
        have hvx : v ≠ x := by
          intro he
          apply hzY
          apply mem_nb.mpr
          rw [he, Finset.pair_comm z x] at hr
          exact hr
        have hcol := (suba2_edge_cov hA (Circumstances.minimal D) hr (i3 D)).resolve_left hzNo
        exact mem_filter.mpr ⟨mem_univ _, hvx, hcol⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hNy, hN] at hc
    have hcap := c0Outside_le D hwy
    change ((univ : Finset V).filter (fun v => v ≠ x ∧ use0 D v)).card ≤ 5 at hcap
    omega
  · have hF : 1 ≤ uFOf (F D) c A z := card_pos.mpr
      ⟨f, mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩), hf⟩⟩
    have hw : ∀ w ∈ W34 D, ¬ (5 ≤ rdeg M A w ∧ 1 ≤ ac A w ∧
        1 ≤ uFOf (F D) c A w) := h.2.2
    exact hw z hz34 ⟨hz5, hzAssign, hF⟩

private lemma yLargeCover (D : Circumstances) (h : low D)
    (hwy : wCount D + yCount D = 3) {f : I} (hf : f ∈ F D)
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
    · exact (noFPairY D h hwy hf hy hp').elim
    · have hp'' : (({y, a} : B), f) ∈ Circumstances.A D := by
        rw [Finset.pair_comm y a]
        exact hp'
      exact (noFPairY D h hwy hf hy hp'').elim

private lemma freeColorLower (D : Circumstances) (h : low D) (hwy : wCount D + yCount D = 3) :
    ∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f := by
  intro f hf
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hsub : Y D ⊆ (cblk (Circumstances.c D) f).biUnion (fun T => T.1) := by
    intro y hy
    exact mem_biUnion.mpr (yLargeCover D h hwy hf hy)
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


private lemma not_two_free_classes (D : Circumstances) (hlow : low D)
    (hwy : wCount D + yCount D = 3) {f g : I} (hf : f ∈ F D) (hg : g ∈ F D)
    (hfg : f ≠ g) (hf2 : csz (Circumstances.c D) f = 2)
    (hg2 : csz (Circumstances.c D) g = 2) : False := by
  obtain ⟨P, Q, _, hPQ⟩ := card_eq_two.mp hf2
  have hsubY : Y D ⊆ P.1 ∪ Q.1 := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := yLargeCover D hlow hwy hf hy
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
    obtain ⟨T, hT, hyT⟩ := yLargeCover D hlow hwy hg hy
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

set_option maxHeartbeats 800000 in
private lemma palette_of_counts (D : Circumstances) (hc : colorSize D = 2)
    (hcounts : oneQuadThirteen D) (hmatch : countsMatch D) (hlow : low D) :
    paletteMatches D := by
  have hwy : wCount D + yCount D = 3 := by
    rcases hmatch with ⟨hw, hy⟩ | ⟨hw, hy⟩ <;> omega
  have hlo := freeColorLower D hlow hwy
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
    exact not_two_free_classes D hlow hwy hf hgfF hgf.symm hf2 (by omega)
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
  have ho1 (i) (hi : i ∈ O D) : csz (Circumstances.c D) i = 1 := by
    have hpos := Circumstances.nonemptyColors D i
    have hrs : 2 ≤ ∑ j ∈ (O D).erase i, csz (Circumstances.c D) j := by
      calc
        2 = ∑ _j ∈ (O D).erase i, 1 := by
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi, hO]
        _ ≤ _ := sum_le_sum fun j _ => Circumstances.nonemptyColors D j
    rw [← add_sum_erase _ _ hi] at hsp
    omega
  have hthree : ((F D).filter fun i => csz (Circumstances.c D) i = 3) = S := by
    ext g
    constructor
    · intro hg
      have hge := (mem_filter.mp hg).2
      exact mem_erase.mpr ⟨fun he => by rw [he, hf2] at hge; omega, (mem_filter.mp hg).1⟩
    · intro hg
      exact mem_filter.mpr ⟨(mem_erase.mp hg).2, hforce g hg⟩
  have hoNoThree : ((O D).filter fun i => csz (Circumstances.c D) i = 3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h1 := ho1 i (mem_filter.mp hi).1
    have h3 := (mem_filter.mp hi).2
    omega
  refine ⟨by rw [hthree]; exact hS, by rw [hoNoThree, card_empty], ?_⟩
  have hQcard : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = 1 := hcounts.1
  obtain ⟨p, hp⟩ := card_pos.mp (by rw [hQcard]; decide)
  let Q : ↑(Triples (Circumstances.M D)) := ⟨p, (mem_filter.mp hp).1⟩
  have hq : Q.1.card = 4 := (mem_filter.mp hp).2
  obtain ⟨b, hbT, hbc, hb3, hb4, hcover⟩ := coverageSize_of_two D hc
  have hbsize : b.1.card = 3 := by omega
  let T := SubA2Frame.Tx (Circumstances.labels D)
  have ht : Circumstances.c D T = i3 D := SubA2Frame.hTxc (Circumstances.labels D)
  have hT3 : T.1.card = 3 := by
    unfold T
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    have hx3 := (SubA2Frame.hw3x (Circumstances.labels D)).symm
    have hx4 := (SubA2Frame.hw4x (Circumstances.labels D)).symm
    simp [hx3, hx4, SubA2Frame.hw34 (Circumstances.labels D)]
  have hcf : ({T, b} : Finset ↑(Triples (Circumstances.M D))) = cblk (Circumstances.c D) (i3 D) := by
    apply eq_of_subset_of_card_le
    · intro U hU
      rcases mem_insert.mp hU with rfl | hU
      · exact mem_filter.mpr ⟨mem_attach _ _, ht⟩
      · rw [mem_singleton.mp hU]
        exact mem_filter.mpr ⟨mem_attach _ _, hbc⟩
    · rw [card_pair hbT.symm, ← csz]
      exact (show csz (Circumstances.c D) (i3 D) = 2 from hc).le
  have hcolor : Circumstances.c D Q ≠ i3 D := by
    intro h
    have hm : Q ∈ cblk (Circumstances.c D) (i3 D) := mem_filter.mpr ⟨mem_attach _ _, h⟩
    rw [← hcf, mem_insert, mem_singleton] at hm
    rcases hm with he | he
    · rw [he, hT3] at hq
      omega
    · rw [he, hbsize] at hq
      omega
  have hmem : Circumstances.c D Q ∈ quadColors D := mem_image.mpr
    ⟨Q, mem_filter.mpr ⟨mem_attach _ _, hq⟩, rfl⟩
  by_cases hOQ : Circumstances.c D Q ∈ O D
  · exact Or.inr ⟨_, hOQ, hmem, ho1 _ hOQ⟩
  · exact Or.inl ⟨_, mem_sdiff.mpr ⟨mem_univ _, by simp [hcolor, hOQ]⟩, hmem⟩

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D →
  coverageSize D → 4 ≤ wCount D + yCount D → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D →
  coverageSize D → wCount D + yCount D = 3 →
  ((wCount D = 0 ∧ yCount D = 3) ∨ (wCount D = 3 ∧ yCount D = 0)) → False

def H3 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D →
  coverageSize D → countsMatch D → ¬ low D → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 D hc hcounts hfail
  have hcoverage := coverageSize_of_two D hc
  have hge : 3 ≤ wCount D + yCount D := by
    obtain ⟨b, _, _, h3, _, he⟩ := hcoverage
    omega
  by_cases hlarge : 4 ≤ wCount D + yCount D
  · exact h1 D hc hcounts hcoverage hlarge
  have heq : wCount D + yCount D = 3 := by omega
  by_cases hmatch : countsMatch D
  · by_cases hlow : low D
    · exact hfail ⟨hmatch, hlow.1, hlow.2.1, hlow.2.2, palette_of_counts D hc hcounts hmatch hlow⟩
    · exact h3 D hc hcounts hcoverage hmatch hlow
  · apply h2 D hc hcounts hcoverage heq
    unfold countsMatch at hmatch
    omega

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

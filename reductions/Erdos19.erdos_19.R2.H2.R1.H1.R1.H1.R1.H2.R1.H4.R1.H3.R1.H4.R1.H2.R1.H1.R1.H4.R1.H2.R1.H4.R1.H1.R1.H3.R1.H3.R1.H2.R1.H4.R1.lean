import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-! Split the four cases by the two c0 counts and the color of the quad.
A pair avoiding x excludes two of the 78 degree-count choices in each case. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9

open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs csz cblk remaining nb used pd td ac rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq SubA2Frame.hx_not
  suba2_used_x suba2_full_W012 suba2_full_Y suba2_color_used_card suba2_color_cover_card
  suba2_pair_deg_ge_14 suba2_sum_V_split suba2_f_pair_rdeg_ge5 suba2_swap_add_r5
  suba2_edge_cov uFOf SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.minimal Circumstances.coverage
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge
  colorSize oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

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

private def innerPair (D : Circumstances) : Prop :=
  ∃ p ∈ Pairs (Circumstances.M D), Circumstances.x D ∉ p

private abbrev W34 (D : Circumstances) : B :=
  {SubA2Frame.w3 (Circumstances.labels D), SubA2Frame.w4 (Circumstances.labels D)}

private lemma wy_of_final (D : Circumstances) (h : finalSubcases D) :
    wCount D + yCount D = 3 := by
  have hs : (wCount D = 1 ∧ yCount D = 2) ∨ (wCount D = 2 ∧ yCount D = 1) := h.1
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma c0Outside_le (D : Circumstances) (h : finalSubcases D) :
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
  have hw := wy_of_final D h
  change (∑ v ∈ W D, weight v) ≤ wCount D at hW
  change (∑ v ∈ Y D, weight v) ≤ yCount D at hY
  omega

private lemma noFPairY (D : Circumstances) (h : finalSubcases D) {f : I} (hf : f ∈ F D)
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
  have hY : ∀ v ∈ Y D, rdeg M A v < 5 := h.2.1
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
        (rdeg M A w ≠ 5 ∨ use0 D w ∨ 6 ≤ 2 + wCount D + yCount D)) := h.2.2.1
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
    have hcap := c0Outside_le D h
    change ((univ : Finset V).filter (fun v => v ≠ x ∧ use0 D v)).card ≤ 5 at hcap
    omega
  · have hF : 1 ≤ uFOf (F D) c A z := card_pos.mpr
      ⟨f, mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩), hf⟩⟩
    have hw : ∀ w ∈ W34 D, ¬ (5 ≤ rdeg M A w ∧ 1 ≤ ac A w ∧
        1 ≤ uFOf (F D) c A w) := h.2.2.2.1
    exact hw z hz34 ⟨hz5, hzAssign, hF⟩

private lemma yLargeCover (D : Circumstances) (h : finalSubcases D) {f : I} (hf : f ∈ F D)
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
    · exact (noFPairY D h hf hy hp').elim
    · have hp'' : (({y, a} : B), f) ∈ Circumstances.A D := by
        rw [Finset.pair_comm y a]
        exact hp'
      exact (noFPairY D h hf hy hp'').elim

private lemma quadY_le_of_color (D : Circumstances) (h : finalSubcases D)
    (Q : ↑(Triples (Circumstances.M D))) {f : I} (hf : f ∈ F D)
    (hqf : Circumstances.c D Q ≠ f) : (Q.1 ∩ Y D).card ≤ csz (Circumstances.c D) f := by
  let U := Q.1 ∩ Y D
  let C := cblk (Circumstances.c D) f
  have cover (v : U) : ∃ T ∈ C, v.1 ∈ T.1 :=
    yLargeCover D h hf (mem_inter.mp v.2).2
  let a : U → C := fun v => ⟨Classical.choose (cover v), (Classical.choose_spec (cover v)).1⟩
  have hinc (v : U) : v.1 ∈ (a v).1.1 := (Classical.choose_spec (cover v)).2
  have ha : Function.Injective a := by
    intro u v huv
    have hT : (a u).1.1 ∈ Circumstances.M D := (mem_filter.mp (a u).1.2).1
    have hQ : Q.1 ∈ Circumstances.M D := (mem_filter.mp Q.2).1
    have hn : Q.1 ≠ (a u).1.1 := by
      intro he
      have heq : Q = (a u).1 := Subtype.ext he
      exact hqf (heq ▸ (mem_filter.mp (a u).2).2)
    have hle := QuadFrame.linear (Circumstances.frame D) Q.1
      (QuadCore.subset (Circumstances.core D) hQ) (a u).1.1
      (QuadCore.subset (Circumstances.core D) hT) hn
    have hu : u.1 ∈ Q.1 ∩ (a u).1.1 := mem_inter.mpr ⟨(mem_inter.mp u.2).1, hinc u⟩
    have hv : v.1 ∈ Q.1 ∩ (a u).1.1 := mem_inter.mpr ⟨(mem_inter.mp v.2).1, by
      rw [huv]; exact hinc v⟩
    exact Subtype.ext (card_le_one.mp hle _ hu _ hv)
  have hcard := Fintype.card_le_of_injective a ha
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

private def quadYBound (D : Circumstances) : Prop :=
  ∀ Q : ↑(Triples (Circumstances.M D)), Q.1.card = 4 →
    (Q.1 ∩ Y D).card ≤ 3 ∧
      ((Circumstances.c D Q ∉ F D ∨ csz (Circumstances.c D) (Circumstances.c D Q) ≠ 2) →
        (Q.1 ∩ Y D).card ≤ 2)

private lemma freeColorLower (D : Circumstances) (h : finalSubcases D) :
    ∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f := by
  intro f hf
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hsub : Y D ⊆ (cblk (Circumstances.c D) f).biUnion (fun T => T.1) := by
    intro y hy
    exact mem_biUnion.mpr (yLargeCover D h hf hy)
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

private lemma freeColorNotThree (D : Circumstances) (h : finalSubcases D) :
    ∃ f ∈ F D, csz (Circumstances.c D) f ≠ 3 := by
  have hcnt : ((F D).filter fun i => csz (Circumstances.c D) i = 3).card = 2 :=
    h.2.2.2.2.1
  have hF : (F D).card = 3 := by
    have h4 : (insert (i3 D) (O D)).card = 4 := by
      have h01 : i0 D ≠ i1 D := SubA2Frame.hi01 (Circumstances.labels D)
      have h02 : i0 D ≠ i2 D := SubA2Frame.hi02 (Circumstances.labels D)
      have h12 : i1 D ≠ i2 D := SubA2Frame.hi12 (Circumstances.labels D)
      have h30 : i3 D ≠ i0 D := (SubA2Frame.hi03 (Circumstances.labels D)).symm
      have h31 : i3 D ≠ i1 D := (SubA2Frame.hi13 (Circumstances.labels D)).symm
      have h32 : i3 D ≠ i2 D := (SubA2Frame.hi23 (Circumstances.labels D)).symm
      change ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4
      simp [h01, h02, h12, h30, h31, h32]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hex : ∃ f ∈ F D, csz (Circumstances.c D) f ≠ 3 := by
    by_contra hn
    push Not at hn
    have heq : ((F D).filter fun i => csz (Circumstances.c D) i = 3) = F D :=
      filter_eq_self.mpr hn
    rw [heq, hF] at hcnt
    omega
  exact hex

private lemma quadYBound_of_final (D : Circumstances) (h : finalSubcases D) :
    quadYBound D := by
  have hcnt : ((F D).filter fun i => csz (Circumstances.c D) i = 3).card = 2 :=
    h.2.2.2.2.1
  obtain ⟨f, hf, hf3⟩ := freeColorNotThree D h
  have hfLower := freeColorLower D h f hf
  have hmass := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) f
    (cblk (Circumstances.c D) f) (fun T hT => (mem_filter.mp hT).2) ∅ (by simp)
    ((univ : Finset V) \ {Circumstances.x D})
  have hfloor : 3 * csz (Circumstances.c D) f ≤
      ∑ T ∈ cblk (Circumstances.c D) f,
        (T.1 ∩ ((univ : Finset V) \ {Circumstances.x D})).card := by
    calc
      _ = ∑ _T ∈ cblk (Circumstances.c D) f, 3 := by simp [csz, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro T ht
        have hfx : f ≠ i3 D := fun hn => (mem_sdiff.mp hf).2 (by simp [hn])
        have hxs := SubA2Frame.hx_not (Circumstances.labels D) f hfx T ht
        have heq : T.1 ∩ ((univ : Finset V) \ {Circumstances.x D}) = T.1 := by
          ext v
          constructor
          · exact fun hv => (mem_inter.mp hv).1
          · intro hv
            exact mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, by
              intro hx
              exact hxs (mem_singleton.mp hx ▸ hv)⟩⟩
        rw [heq]
        exact (mem_filter.mp T.2).2
  simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hmass
  have hm := card_le_card (show
      ((cblk (Circumstances.c D) f).biUnion fun T =>
        T.1 ∩ ((univ : Finset V) \ {Circumstances.x D})) ⊆ univ \ {Circumstances.x D} from
      fun v hv => by
        obtain ⟨T, _, hv⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hv).2)
  have hcard : ((univ : Finset V) \ {Circumstances.x D}).card = 11 := by
    simp [sdiff_singleton_eq_erase]
  rw [hmass, hcard] at hm
  have hf2 : csz (Circumstances.c D) f = 2 := by omega
  intro Q _
  have h3 : ∃ i ∈ ((F D).filter fun i => csz (Circumstances.c D) i = 3),
      Circumstances.c D Q ≠ i := by
    by_contra hn
    push Not at hn
    have hsub : ((F D).filter fun i => csz (Circumstances.c D) i = 3) ⊆ {Circumstances.c D Q} :=
      fun i hi => mem_singleton.mpr (hn i hi).symm
    have hc := card_le_card hsub
    rw [hcnt, card_singleton] at hc
    omega
  obtain ⟨i, hi, hqi⟩ := h3
  have hle := quadY_le_of_color D h Q (mem_filter.mp hi).1 hqi
  rw [(mem_filter.mp hi).2] at hle
  refine ⟨hle, ?_⟩
  intro hq
  have hqf : Circumstances.c D Q ≠ f := fun he => by
    rw [he, hf2] at hq
    exact hq.elim (fun hn => hn hf) (fun hn => hn rfl)
  simpa only [hf2] using quadY_le_of_color D h Q hf hqf

private lemma innerPair_of_final (D : Circumstances) (hFinal : finalSubcases D) : innerPair D := by
  obtain ⟨f, hf, hsize⟩ := freeColorNotThree D hFinal
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  let U := W D ∪ Y D
  have hw : (W D).card = 3 := by
    simp [W, w0, w1, w2, SubA2Frame.hw01 (Circumstances.labels D),
      SubA2Frame.hw02 (Circumstances.labels D), SubA2Frame.hw12 (Circumstances.labels D)]
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hd : Disjoint (W D) (Y D) := by
    rw [disjoint_left]
    intro v hvw hvy
    have hmem : v ∈ univ \ insert (Circumstances.x D) (Y D) := by
      rw [SubA2Frame.hWeq (Circumstances.labels D)]
      simp only [W, w0, w1, w2, mem_insert, mem_singleton] at hvw ⊢
      tauto
    exact (mem_sdiff.mp hmem).2 (mem_insert_of_mem hvy)
  have hu : U.card = 9 := by rw [card_union_of_disjoint hd, hw, hy]
  have hall : ∀ v ∈ U, f ∈ used (Circumstances.c D) (Circumstances.A D) v := by
    intro v hv
    rcases mem_union.mp hv with hw | hy
    · exact suba2_full_W012 (Circumstances.proper D) (Circumstances.valid D)
        (Circumstances.minimal D) (Circumstances.coverage D) (Circumstances.residualSix D)
        (Circumstances.assignedThree D) (Circumstances.oneLarge D)
        (Circumstances.labels D) hw hf'
    · exact suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
        (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
        (Circumstances.labels D) hy hf'
  by_contra hnp
  have hfNo : ((Circumstances.A D).filter fun p => p.2 = f) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpa, hpf⟩ := mem_filter.mp hp
    have hx : Circumstances.x D ∈ p.1 := by
      by_contra h
      exact hnp ⟨p.1, ((Circumstances.valid D).1 _ hpa).1, h⟩
    have hUsed := suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)
    apply hf'
    rw [← hUsed]
    exact mem_union_right _ (mem_pc.mpr ⟨p, hpa, hx, hpf⟩)
  have hs := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f U
  rw [filter_eq_self.mpr hall, hu, hfNo, sum_empty, add_zero] at hs
  have hupper : ∑ T ∈ cblk (Circumstances.c D) f, (T.1 ∩ U).card ≤
      4 * csz (Circumstances.c D) f := by
    calc
      _ ≤ ∑ _T ∈ cblk (Circumstances.c D) f, 4 := by
        apply sum_le_sum
        intro T _
        exact (card_le_card inter_subset_left).trans
          (QuadFrame.maxSize (Circumstances.frame D) T.1
            (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1))
      _ = _ := by simp [csz, Nat.mul_comm]
  have hcf : csz (Circumstances.c D) f ≥ 4 := by omega
  have hmass : 3 * csz (Circumstances.c D) f ≤
      ∑ T ∈ cblk (Circumstances.c D) f, (T.1 \ {Circumstances.x D}).card := by
    have hxnot (T : ↑(Triples (Circumstances.M D))) (hT : T ∈ cblk (Circumstances.c D) f) :
        Circumstances.x D ∉ T.1 := by
      exact SubA2Frame.hx_not (Circumstances.labels D) f
        (fun h => hf' (by simp [h])) T hT
    calc
      _ = ∑ _T ∈ cblk (Circumstances.c D) f, 3 := by simp [csz, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro T hT
        simpa [sdiff_singleton_eq_erase, erase_eq_of_notMem (hxnot T hT)] using (mem_filter.mp T.2).2
  have hm := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) f
    (cblk (Circumstances.c D) f) (fun T hT => (mem_filter.mp hT).2) ∅ (by simp)
    ((univ : Finset V) \ {Circumstances.x D})
  simp only [biUnion_empty, union_empty, sum_empty, add_zero, ← inter_sdiff_assoc,
    inter_univ] at hm
  have h11 : ((univ : Finset V) \ {Circumstances.x D}).card = 11 := by
    simp [sdiff_singleton_eq_erase]
  have hle : (∑ T ∈ cblk (Circumstances.c D) f, (T.1 \ {Circumstances.x D}).card) ≤ 11 := by
    rw [← hm, ← h11]
    exact card_le_card (by
      intro v hv
      obtain ⟨T, _, hv⟩ := mem_biUnion.mp hv
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  omega

private abbrev deg (D : Circumstances) (v : V) : Nat :=
  pd (Circumstances.M D) v + td (Circumstances.M D) v

private abbrev vertices (D : Circumstances) : Finset V := univ.erase (Circumstances.x D)

private def n8 (D : Circumstances) : Nat := ((vertices D).filter fun v => 8 ≤ deg D v).card

private def n7 (D : Circumstances) : Nat := ((vertices D).filter fun v => deg D v = 7).card

private def shardBounds (D : Circumstances) : Prop :=
  n8 D + n7 D ≤ 11 ∧ (1 ≤ n8 D ∨ 2 ≤ n7 D)

private lemma shardBounds_of_innerPair (D : Circumstances) (h : innerPair D) :
    shardBounds D := by
  let A := (vertices D).filter fun v => 8 ≤ deg D v
  let B7 := (vertices D).filter fun v => deg D v = 7
  have hd : Disjoint A B7 := by
    rw [disjoint_left]
    intro v ha hb
    have h8 := (mem_filter.mp ha).2
    have h7 := (mem_filter.mp hb).2
    omega
  have hsub : A ∪ B7 ⊆ vertices D := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  have hverts : (vertices D).card = 11 := by simp [vertices]
  rw [hverts] at hc
  refine ⟨hc, ?_⟩
  by_cases hn : 1 ≤ n8 D
  · exact Or.inl hn
  right
  have hlow (v : V) (hv : v ≠ Circumstances.x D) : deg D v ≤ 7 := by
    by_contra hv7
    have hvA : v ∈ A := mem_filter.mpr ⟨mem_erase.mpr ⟨hv, mem_univ v⟩, by omega⟩
    have hpos : 1 ≤ n8 D := card_pos.mpr ⟨v, hvA⟩
    exact hn hpos
  obtain ⟨p, hp, hxp⟩ := h
  obtain ⟨u, v, huv, hp'⟩ := card_eq_two.mp (pair2 hp)
  subst p
  have hux : u ≠ Circumstances.x D := by
    intro hu
    exact hxp (by simp [hu])
  have hvx : v ≠ Circumstances.x D := by
    intro hv
    exact hxp (by simp [hv])
  have hsum : 14 ≤ deg D u + deg D v :=
    suba2_pair_deg_ge_14 (Circumstances.frame D) (Circumstances.core D) huv hp
  have hu7 : deg D u = 7 := by have := hlow v hvx; have := hlow u hux; omega
  have hv7 : deg D v = 7 := by have := hlow v hvx; omega
  have hup : u ∈ B7 := mem_filter.mpr ⟨mem_erase.mpr ⟨hux, mem_univ _⟩, hu7⟩
  have hvp : v ∈ B7 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvx, mem_univ _⟩, hv7⟩
  have hb := card_le_card (insert_subset hup (singleton_subset_iff.mpr hvp))
  rw [card_pair huv] at hb
  exact hb

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → finalSubcases D →
  shardBounds D → quadYBound D → (∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f) → wCount D = 1 → yCount D = 2 → (∃ i ∈ F D, i ∈ quadColors D) → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → finalSubcases D →
  shardBounds D → quadYBound D → (∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f) → wCount D = 2 → yCount D = 1 → (∃ i ∈ F D, i ∈ quadColors D) → False

def H3 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → finalSubcases D →
  shardBounds D → quadYBound D → (∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f) → wCount D = 1 → yCount D = 2 →
  (∃ i ∈ O D, i ∈ quadColors D ∧ csz (Circumstances.c D) i = 1) → False

def H4 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → finalSubcases D →
  shardBounds D → quadYBound D → (∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f) → wCount D = 2 → yCount D = 1 →
  (∃ i ∈ O D, i ∈ quadColors D ∧ csz (Circumstances.c D) i = 1) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 D hColor hCounts hFinal
  have hp := shardBounds_of_innerPair D (innerPair_of_final D hFinal)
  have hquadY := quadYBound_of_final D hFinal
  have hlow := freeColorLower D hFinal
  have hw : (wCount D = 1 ∧ yCount D = 2) ∨ (wCount D = 2 ∧ yCount D = 1) := hFinal.1
  have hq : (∃ i ∈ F D, i ∈ quadColors D) ∨
      (∃ i ∈ O D, i ∈ quadColors D ∧ csz (Circumstances.c D) i = 1) :=
    hFinal.2.2.2.2.2.2
  rcases hw with ⟨hw, hy⟩ | ⟨hw, hy⟩ <;> rcases hq with hq | hq
  · exact h1 D hColor hCounts hFinal hp hquadY hlow hw hy hq
  · exact h3 D hColor hCounts hFinal hp hquadY hlow hw hy hq
  · exact h2 D hColor hCounts hFinal hp hquadY hlow hw hy hq
  · exact h4 D hColor hCounts hFinal hp hquadY hlow hw hy hq

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

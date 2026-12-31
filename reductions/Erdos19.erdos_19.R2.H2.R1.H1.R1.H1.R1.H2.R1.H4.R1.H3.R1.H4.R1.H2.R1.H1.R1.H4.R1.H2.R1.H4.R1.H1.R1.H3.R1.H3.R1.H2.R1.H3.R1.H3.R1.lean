import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-! Locate the free-color assigned pair in the high C00 cases. -/


/- A thirteen-block core with one quad has at most two points of
pair degree nine. -/

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1
open scoped Classical
open private QuadFrame.linear QuadFrame.minSize QuadFrame.maxSize QuadCore.subset
  QuadCore.vertexBudget pairDegree largeDegree quadDegree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs PairDegree pd td nb used remaining ac rdeg
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private c2 lin_pack_within qdM suba2_sum_qdM dbl_count_mem uFOf uOOf uF_add_uO
  suba2_full_Y suba2_yy_f_pair_props SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03
  SubA2Frame.hi12 SubA2Frame.hi13 SubA2Frame.hi23
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.frame Circumstances.core
  Circumstances.c Circumstances.A Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.minimal Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

open private Y F O i0 i1 i2 i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace C00TwoHighVertices

private def squares (D : Circumstances) := (Triples (Circumstances.M D)).filter fun b => b.card = 4

private theorem triple_sum (D : Circumstances) (h : oneQuadThirteen D) (f : Nat → Nat) :
    (∑ b ∈ Triples (Circumstances.M D), f b.card) = 12 * f 3 + f 4 := by
  let R := Triples (Circumstances.M D)
  let Q := squares D
  have hQ : Q.card = 1 := h.1
  have hR : R.card = 13 := h.2
  have hQR : Q ⊆ R := filter_subset _ _
  have hn : (R \ Q).card = 12 := by rw [card_sdiff_of_subset hQR, hR, hQ]
  have h3 (b : B) (hb : b ∈ R \ Q) : b.card = 3 := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hb
    have hmin := (mem_filter.mp hm).2
    have hmax := QuadFrame.maxSize (Circumstances.frame D) b
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp hm).1)
    have hne : b.card ≠ 4 := fun he => hn (mem_filter.mpr ⟨hm, he⟩)
    omega
  have h4 (b : B) (hb : b ∈ Q) : f b.card = f 4 := congrArg f (mem_filter.mp hb).2
  rw [← sum_sdiff hQR, sum_congr rfl (fun b hb => congrArg f (h3 b hb)),
    sum_congr rfl h4, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hn, hQ, one_mul]

private theorem pair_limit (D : Circumstances) (h : oneQuadThirteen D) :
    (Pairs (Circumstances.M D)).card ≤ 24 := by
  let M := Circumstances.M D
  let P := Pairs M
  let R := Triples M
  have hM : M = P ∪ R := by
    ext b
    simp only [P, R, Pairs, Triples, mem_union, mem_filter]
    have hmin (hm : b ∈ M) := QuadFrame.minSize (Circumstances.frame D) b
      (QuadCore.subset (Circumstances.core D) hm)
    by_cases h2 : b.card = 2
    · simp [h2]
    · exact ⟨fun hm => Or.inr ⟨hm, by have := hmin hm; omega⟩, fun hm => (hm.resolve_left
        (fun h' => h2 h'.2)).1⟩
  have hd : Disjoint P R := disjoint_left.mpr fun b hb hr => by
    have h2 := (mem_filter.mp hb).2
    have h3 := (mem_filter.mp hr).2
    omega
  have hpack := lin_pack_within (Circumstances.frame D) (Circumstances.core D) (univ : Finset V)
  simp only [inter_univ, card_univ] at hpack
  change (∑ b ∈ M, c2 b.card) ≤ 66 at hpack
  have hp (b : B) (hb : b ∈ P) : c2 b.card = 1 := by rw [pair2 hb] <;> decide
  rw [hM, sum_union hd, sum_congr rfl hp, sum_const, smul_eq_mul, mul_one, triple_sum D h c2] at hpack
  change P.card + (12 * 3 + 6) ≤ 66 at hpack
  change P.card ≤ 24
  omega

set_option maxHeartbeats 1400000 in
private theorem pair_structure (D : Circumstances) (h : oneQuadThirteen D)
    (U : B) (hu : U.card = 3) (high : ∀ u ∈ U, pd (Circumstances.M D) u = 9) :
    (Pairs (Circumstances.M D)).card = 24 ∧
      ∀ e ∈ Pairs (Circumstances.M D), (e ∩ U).Nonempty := by
  let P := Pairs (Circumstances.M D)
  let T := P.filter fun e => (e ∩ U).Nonempty
  let S := P.filter fun e => e ⊆ U
  have hs : S.card ≤ 3 := by
    have hsub : S ⊆ U.powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨(mem_filter.mp he).2, pair2 (mem_filter.mp he).1⟩
    have hb := card_le_card hsub
    rw [card_powersetCard, hu] at hb
    exact hb
  have htotal := dbl_count_mem P U id
  change (∑ v ∈ U, pd (Circumstances.M D) v) = ∑ e ∈ P, (e ∩ U).card at htotal
  rw [sum_congr rfl high, sum_const, smul_eq_mul, hu] at htotal
  have hterm (b : B) (hb : b ∈ P) : (b ∩ U).card ≤
      (if (b ∩ U).Nonempty then 1 else 0) + (if b ⊆ U then 1 else 0) := by
    by_cases hin : b ⊆ U
    · have hI : b ∩ U = b := inter_eq_left.mpr hin
      have hpos : b.Nonempty := card_pos.mp (by rw [pair2 hb] <;> decide)
      simp [hin, hI, hpos, pair2 hb]
    · by_cases hpos : (b ∩ U).Nonempty
      · have hbnd := card_le_card (inter_subset_left : b ∩ U ⊆ b)
        rw [pair2 hb] at hbnd
        have hne : (b ∩ U).card ≠ 2 := fun he =>
          hin (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by rw [pair2 hb, he])))
        simp [hpos, hin]
        omega
      · rw [not_nonempty_iff_eq_empty.mp hpos]
        simp [hin]
  have hbT : (∑ e ∈ P, if (e ∩ U).Nonempty then 1 else 0) = T.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hbS : (∑ e ∈ P, if e ⊆ U then 1 else 0) = S.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hle := sum_le_sum hterm
  rw [sum_add_distrib, hbT, hbS, ← htotal] at hle
  change 27 ≤ T.card + S.card at hle
  have hP : P.card ≤ 24 := pair_limit D h
  have h24T : 24 ≤ T.card := by
    have hb := hle.trans (Nat.add_le_add_left hs T.card)
    omega
  have hTP : T ⊆ P := filter_subset _ _
  have hleP : 24 ≤ P.card := h24T.trans (card_le_card hTP)
  have heq : T = P := eq_of_subset_of_card_le hTP (hP.trans h24T)
  refine ⟨Nat.le_antisymm hP hleP, ?_⟩
  intro e he
  change e ∈ P at he
  exact (mem_filter.mp (show e ∈ T from heq.symm ▸ he)).2

private theorem point_bound (D : Circumstances) (v : V) :
    pd (Circumstances.M D) v + 2 * td (Circumstances.M D) v + qdM (Circumstances.M D) v ≤ 11 := by
  let M := Circumstances.M D
  let L := Circumstances.L D
  have ht : td M v ≤ largeDegree L v := by
    apply card_le_card
    intro b hb
    obtain ⟨hm, hv⟩ := mem_filter.mp hb
    obtain ⟨hb, h3⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨QuadCore.subset (Circumstances.core D) hb, h3, hv⟩
  have hq : qdM M v ≤ quadDegree L v := by
    simp only [qdM, Triples, filter_filter]
    apply card_le_card
    intro b hb
    obtain ⟨hbM, _, h4, hv⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨(QuadCore.subset (Circumstances.core D)) hbM, h4, hv⟩
  have hv := QuadCore.vertexBudget (Circumstances.core D) v
  change pairDegree M v + 2 * largeDegree L v + quadDegree L v ≤ 11 at hv
  have he : pd M v = pairDegree M v := by simp only [pd, PairDegree, Pairs, filter_filter]
  change pd M v + 2 * td M v + qdM M v ≤ 11
  omega

private theorem point_tight (D : Circumstances) (h : oneQuadThirteen D)
    (h24 : (Pairs (Circumstances.M D)).card = 24) (v : V) :
    pd (Circumstances.M D) v + 2 * td (Circumstances.M D) v + qdM (Circumstances.M D) v = 11 := by
  let M := Circumstances.M D
  let weight := fun u : V => pd M u + 2 * td M u + qdM M u
  have hp := dbl_count_mem (Pairs M) (univ : Finset V) id
  change (∑ u : V, pd M u) = ∑ b ∈ Pairs M, (b ∩ univ).card at hp
  simp only [inter_univ] at hp
  rw [sum_congr rfl (fun e he => pair2 he), sum_const, smul_eq_mul, h24] at hp
  have ht := dbl_count_mem (Triples M) (univ : Finset V) id
  change (∑ u : V, td M u) = ∑ b ∈ Triples M, (b ∩ univ).card at ht
  simp only [inter_univ] at ht
  have hSum : (∑ b ∈ Triples M, b.card) = 12 * 3 + 4 := by
    simpa [M] using triple_sum D h id
  rw [hSum] at ht
  have hq := suba2_sum_qdM (Circumstances.frame D) (Circumstances.core D)
  rw [h.1] at hq
  have hq' : (∑ u : V, qdM M u) = 4 := by simpa [M] using hq
  have hsum : ∑ u : V, weight u = 132 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hp, ht, hq']
    decide
  by_contra hn
  have hlt : (∑ u : V, weight u) < ∑ _u : V, 11 := by
    apply sum_lt_sum (fun u _ => point_bound D u)
    have hlt : weight v < 11 := lt_of_le_of_ne (point_bound D v) hn
    exact ⟨v, mem_univ _, hlt⟩
  rw [hsum, sum_const, smul_eq_mul, card_univ, show Fintype.card V = 12 by decide] at hlt
  omega

private theorem one_triple (D : Circumstances) (h : oneQuadThirteen D)
    (h24 : (Pairs (Circumstances.M D)).card = 24) {u : V}
    (hu : pd (Circumstances.M D) u = 9) :
    td (Circumstances.M D) u = 1 ∧ qdM (Circumstances.M D) u = 0 := by
  have hq : qdM (Circumstances.M D) u ≤ 1 := by
    calc
      _ ≤ (squares D).card := card_le_card (fun b hb =>
        mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩)
      _ = 1 := h.1
  have hV := point_tight D h h24 u
  omega

set_option maxHeartbeats 1600000 in
theorem impossible (D : Circumstances) (h : oneQuadThirteen D)
    (U : B) (hU : U.card = 3) (high : ∀ u ∈ U, pd (Circumstances.M D) u = 9) : False := by
  let M := Circumstances.M D
  let P := Pairs M
  let R := Triples M
  obtain ⟨h24, hAll⟩ := pair_structure D h U hU high
  obtain ⟨Q, hQ⟩ := card_eq_one.mp (show (squares D).card = 1 from h.1)
  have hQm : Q ∈ squares D := by rw [hQ]; simp
  have hQT : Q ∈ R := (mem_filter.mp hQm).1
  have hQ4 : Q.card = 4 := (mem_filter.mp hQm).2
  have hquad (v : V) (hv : v ∈ Q) : qdM M v = 1 := by
    have he : (R.filter fun b => b.card = 4 ∧ v ∈ b) = (squares D).filter (v ∈ ·) := by
      ext b
      simp [R, squares, M, and_assoc]
    change (R.filter fun b => b.card = 4 ∧ v ∈ b).card = 1
    have hF : ({Q} : Finset B).filter (v ∈ ·) = {Q} := filter_eq_self.mpr fun b hb =>
      (mem_singleton.mp hb).symm ▸ hv
    rw [he,hQ,hF,card_singleton]
  have hnoQ (u : V) (hu : u ∈ U) : u ∉ Q := by
    intro hm
    have hnone := (one_triple D h h24 (high u hu)).2
    rw [hquad u hm] at hnone
    omega
  have H (u : V) (hu : u ∈ U) : ∃ b ∈ R, u ∈ b ∧ ∀ v ∉ b, ({u, v} : B) ∈ P := by
    have ht := (one_triple D h h24 (high u hu)).1
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (R.filter (u ∈ ·)).card by change 0 < td (Circumstances.M D) u; rw [ht]; decide)
    obtain ⟨hbR, hub⟩ := mem_filter.mp hb
    have hb3 : b.card = 3 := by
      have hmin := (mem_filter.mp hbR).2
      have hmax := QuadFrame.maxSize (Circumstances.frame D) b
        (QuadCore.subset (Circumstances.core D) (mem_filter.mp hbR).1)
      have hne : b.card ≠ 4 := by
        intro h4
        have hm : b ∈ squares D := mem_filter.mpr ⟨hbR, h4⟩
        rw [hQ,mem_singleton] at hm
        exact hnoQ u hu (hm ▸ hub)
      omega
    have hdis : Disjoint b (nb P u) := by
      apply disjoint_left.mpr
      intro v hv hm
      have he := mem_nb.mp hm
      exact E19H4Absorb7Pd9.lin_disj_pair_triple (Circumstances.frame D) (Circumstances.core D)
        (T := ⟨b, hbR⟩) (mem_pair_ne he) hub hv he
    have hn : (nb P u).card = 9 := (nb_card (fun e he => pair2 he) u).trans (high u hu)
    have huAll : b ∪ nb P u = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_union_of_disjoint hdis, hb3, hn, card_univ]
      decide)
    refine ⟨b, hbR, hub, fun v hv => mem_nb.mp ?_⟩
    exact (mem_union.mp (huAll.symm ▸ mem_univ v)).resolve_left hv
  have meet_high (v : ↥Q) : ∃ u ∈ U, ∃ b ∈ R, u ∈ b ∧ v.val ∈ b := by
    by_contra hn
    have hva : v.val ∉ U := fun hvu => hnoQ v.val hvu v.2
    have sub1 : U ⊆ nb P v.val := by
      intro u hu
      obtain ⟨b, hb, hbu, hpair⟩ := H u hu
      have hnot : v.val ∉ b := fun hv => hn ⟨u, hu, b, hb, hbu, hv⟩
      apply mem_nb.mpr
      rw [Finset.pair_comm]
      exact hpair v.val hnot
    have sub2 : nb P v.val ⊆ U := by
      intro u hu
      obtain ⟨w, hw⟩ := hAll _ (mem_nb.mp hu)
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      rcases mem_insert.mp hw1 with he | he
      · exact (hva (he ▸ hw2)).elim
      · exact (mem_singleton.mp he) ▸ hw2
    have hvpd : pd M v.val = 3 := by
      have hh := nb_card (E := P) (fun e he => pair2 he) v.val
      rw [Subset.antisymm sub2 sub1, hU] at hh
      exact hh.symm
    have hh := point_tight D h h24 v.val
    change pd M v.val + 2 * td M v.val + qdM M v.val = 11 at hh
    rw [hvpd, hquad _ v.2] at hh
    omega
  choose u hu b hb bound using meet_high
  let target (v : ↥Q) : ↥U := ⟨u v, hu v⟩
  have hinj : Function.Injective target := by
    intro v w he
    have hUeq : u v = u w := congrArg Subtype.val he
    have h1 := (one_triple D h h24 (high (u v) (hu v))).1
    have h2 : b v = b w := card_le_one.mp h1.le _ (mem_filter.mpr ⟨hb v, (bound v).1⟩) _
      (mem_filter.mpr ⟨hb w, hUeq.symm ▸ (bound w).1⟩)
    have hne : b v ≠ Q := fun he => hnoQ (u v) (hu v) (he ▸ (bound v).1)
    have hlin := QuadFrame.linear (Circumstances.frame D) (b v)
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp (hb v)).1) Q
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp hQT).1) hne
    exact Subtype.ext (card_le_one.mp hlin _ (mem_inter.mpr ⟨(bound v).2, v.2⟩) _
      (mem_inter.mpr ⟨h2.symm ▸ (bound w).2, w.2⟩))
  have hbad := Fintype.card_le_of_injective target hinj
  rw [Fintype.card_coe, Fintype.card_coe, hQ4, hU] at hbad
  omega

set_option maxHeartbeats 1500000 in
theorem no_yy_free (D : Circumstances) (h : oneQuadThirteen D) {f : I} (hf : f ∈ F D)
    {y z : V} (hy : y ∈ Y D) (hz : z ∈ Y D)
    (hp : (({y, z} : B), f) ∈ Circumstances.A D) : False := by
  let x := Circumstances.x D
  let L := Circumstances.labels D
  let M := Circumstances.M D
  let c := Circumstances.c D
  let A := Circumstances.A D
  let G := (univ : Finset I) \ {i0 D, i1 D, i2 D, i3 D}
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hyz : y ≠ z := mem_pair_ne ((Circumstances.valid D).1 _ hp).1
  obtain ⟨ry, rz, uy, uz, ty, tz, _, _⟩ := suba2_yy_f_pair_props (Circumstances.frame D)
    (Circumstances.core D) (Circumstances.proper D) (Circumstances.valid D) (Circumstances.minimal D)
    (Circumstances.residualSix D) (Circumstances.assignedThree D) (Circumstances.oneLarge D) L hy hz hyz hf' hp
  have hG : G.card = 3 := by
    have h01 : i0 D ≠ i1 D := SubA2Frame.hi01 L
    have h02 : i0 D ≠ i2 D := SubA2Frame.hi02 L
    have h03 : i0 D ≠ i3 D := SubA2Frame.hi03 L
    have h12 : i1 D ≠ i2 D := SubA2Frame.hi12 L
    have h13 : i1 D ≠ i3 D := SubA2Frame.hi13 L
    have h23 : i2 D ≠ i3 D := SubA2Frame.hi23 L
    have h4 : ({i0 D, i1 D, i2 D, i3 D} : Finset I).card = 4 := by
      simp [h01, h02, h03, h12, h13, h23]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hf3 (v : V) (hv : v ∈ Y D) : uFOf G c A v = 3 := by
    have hsub : G ⊆ used c A v := fun j hj =>
      suba2_full_Y (Circumstances.proper D) (Circumstances.valid D) (Circumstances.minimal D)
        (Circumstances.assignedThree D) (Circumstances.oneLarge D) L hv (mem_sdiff.mp hj).2
    unfold uFOf
    rw [inter_eq_right.mpr hsub, hG]
  have hp9 (v : V) (hv : v ∈ Y D) (hr : rdeg M A v = 5) (ho : uOOf G c A v = 2)
      (ht : 1 ≤ td M v) : pd M v = 9 := by
    have hsum := uF_add_uO (Circumstances.valid D) (Circumstances.proper D) G v
    change uFOf G c A v + uOOf G c A v = ac A v + td M v at hsum
    rw [hf3 v hv, ho] at hsum
    change rdeg M A v = 5 at hr
    change 1 ≤ td M v at ht
    have hd := point_bound D v
    have hs := residual_split (Circumstances.valid D) v
    change rdeg M A v + ac A v = pd M v at hs
    change pd M v + 2 * td M v + qdM M v ≤ 11 at hd
    omega
  have hx9 : pd M x = 9 := by
    have h6 : rdeg M A x = 6 := Circumstances.residualSix D
    have ha : ac A x = 3 := Circumstances.assignedThree D
    have hs := residual_split (Circumstances.valid D) x
    change rdeg M A x + ac A x = pd M x at hs
    omega
  have hxy : x ≠ y := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1
  have hxz : x ≠ z := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hz)).1
  apply impossible D h {x, y, z} (by simp [hxy, hxz, hyz])
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hx9
  · exact hp9 _ hy ry uy ty
  · exact hp9 _ hz rz uz tz

end C00TwoHighVertices

section
open Finset E19H4Absorb7Pd9
open scoped Classical
open private V B I used from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.A Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.proper Circumstances.valid Circumstances.assignedThree Circumstances.oneLarge colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.hWeq suba2_used_x from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private coverageSize wCount yCount countsMatch low F O Y W W34 w0 w1 w2 i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  countsMatch D → ¬ low D →
  (∀ f ∈ F D, ∀ y ∈ Y D, ∀ z : V, (({y, z} : B), f) ∈ Circumstances.A D → False) → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  countsMatch D → ¬ low D →
  (∃ f ∈ F D, ∃ y ∈ Y D, ∃ z ∈ W D, (({y, z} : B), f) ∈ Circumstances.A D) → False

def H3 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  countsMatch D → ¬ low D →
  (∃ f ∈ F D, ∃ y ∈ Y D, ∃ z ∈ W34 D, (({y, z} : B), f) ∈ Circumstances.A D) → False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 D hc hn hcoverage hm hhigh
  by_cases hHas : ∃ f ∈ F D, ∃ y ∈ Y D, ∃ z : V, (({y, z} : B), f) ∈ Circumstances.A D
  · obtain ⟨f, hf, y, hy, z, hp⟩ := hHas
    have hzy : z ∉ Y D := fun hz => C00TwoHighVertices.no_yy_free D hn hf hy hz hp
    have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
      simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
      tauto
    have hfx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
      rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
        (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
      exact hf'
    have hzx : z ≠ Circumstances.x D := fun he => hfx (mem_union_right _
      (mem_pc.mpr ⟨_, hp, by simp [he], rfl⟩))
    have hz : z ∈ univ \ insert (Circumstances.x D) (Y D) :=
      mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hzy]⟩
    rw [SubA2Frame.hWeq (Circumstances.labels D)] at hz
    have hW : z ∈ W D ∪ W34 D := by
      simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at hz ⊢
      tauto
    rcases mem_union.mp hW with hW | hW
    · exact h2 D hc hn hcoverage hm hhigh ⟨f, hf, y, hy, z, hW, hp⟩
    · exact h3 D hc hn hcoverage hm hhigh ⟨f, hf, y, hy, z, hW, hp⟩
  · exact h1 D hc hn hcoverage hm hhigh (fun f hf y hy z hp => hHas ⟨f, hf, y, hy, z, hp⟩)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
end

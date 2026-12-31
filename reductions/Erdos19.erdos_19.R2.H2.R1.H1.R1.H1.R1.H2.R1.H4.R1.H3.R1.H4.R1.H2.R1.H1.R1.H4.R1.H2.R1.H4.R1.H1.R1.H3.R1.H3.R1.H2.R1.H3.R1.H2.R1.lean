import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-! Low residual covers at the two extreme C00 vertex counts. -/

section
/- Large-block shapes of the three free color classes in C00 H4. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9

open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Triples Pairs csz cblk remaining nb used pd td ac rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq SubA2Frame.hx_not
  suba2_used_x suba2_full_W012 suba2_full_Y suba2_color_used_card suba2_color_cover_card
  suba2_pair_deg_ge_14 suba2_sum_V_split suba2_sum_I_split suba2_f_pair_rdeg_ge5 suba2_swap_add_r5
  suba2_edge_cov uFOf SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.minimal Circumstances.coverage
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge Circumstances.nonemptyColors
  colorSize oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

open private F O Y W W34 w0 w1 w2 wCount yCount use0 i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace C00NormalizeGeometry

private lemma proper_disjoint (D : Circumstances) {i : I}
    {P Q : ↑(Triples (Circumstances.M D))}
    (hp : P ∈ cblk (Circumstances.c D) i) (hq : Q ∈ cblk (Circumstances.c D) i)
    (hne : P ≠ Q) : Disjoint P.1 Q.1 := by
  rw [disjoint_iff_inter_eq_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact Circumstances.proper D P Q hne h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private lemma classUpper (D : Circumstances) {f : I} (hf : f ≠ i3 D) :
    csz (Circumstances.c D) f ≤ 3 := by
  let C := cblk (Circumstances.c D) f
  let U := (univ : Finset V).erase (Circumstances.x D)
  have hU : U.card = 11 := by simp [U]
  have hb := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) f C
    (fun T ht => (mem_filter.mp ht).2) ∅ (by simp) U
  simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hb
  have hle : (C.biUnion fun T => T.1 ∩ U).card ≤ 11 := by
    rw [← hU]
    apply card_le_card
    intro v hv
    obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hv).2
  rw [hb] at hle
  have hsum : 3 * csz (Circumstances.c D) f ≤ ∑ T ∈ C, (T.1 ∩ U).card := by
    calc
      _ = ∑ _T ∈ C, 3 := by simp [C, csz, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro T ht
        have hx := SubA2Frame.hx_not (Circumstances.labels D) f hf T ht
        have hsub : T.1 ⊆ U := fun v hv => mem_erase.mpr ⟨fun he => hx (he ▸ hv), mem_univ _⟩
        rw [inter_eq_left.mpr hsub]
        exact (mem_filter.mp T.2).2
  omega

private theorem cycle_values :
    ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      b = 1 + a ∧ c = 2 + a := by
  decide +kernel

/- Two distinct matchings between the three-element halves differ by one
of the two three-cycles. -/
private theorem derangedThree :
    ∀ e : Fin 3 ≃ Fin 3, (∀ i, e i ≠ i) →
      ∃ k : Fin 3, k ≠ 0 ∧ ∀ i, e i = i + k := by
  intro e hn
  have h := cycle_values (e 0) (e 1) (e 2) (hn 0) (hn 1) (hn 2)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (e.injective h))
  refine ⟨e 0, hn 0, ?_⟩
  intro i
  fin_cases i
  · exact (zero_add (e 0)).symm
  · exact h.1
  · exact h.2

private noncomputable def halfMap {M : S} (C : Finset ↑(Triples M)) (Z : B)
    (h : ∀ T ∈ C, (T.1 ∩ Z).card = 1) (T : C) : Z :=
  let v := Classical.choose (card_pos.mp (by rw [h T.1 T.2]; decide))
  ⟨v, (mem_inter.mp (Classical.choose_spec (card_pos.mp (by rw [h T.1 T.2]; decide)))).2⟩

private lemma halfMap_mem {M : S} (C : Finset ↑(Triples M)) (Z : B)
    (h : ∀ T ∈ C, (T.1 ∩ Z).card = 1) (T : C) : (halfMap C Z h T).1 ∈ T.1.1 :=
  (mem_inter.mp (Classical.choose_spec (card_pos.mp (by rw [h T.1 T.2]; decide)))).1

private lemma halfMap_injective (D : Circumstances) (g : I) (Z : B)
    (h : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ Z).card = 1) :
    Function.Injective (halfMap (cblk (Circumstances.c D) g) Z h) := by
  intro T U he
  by_contra hne
  have hne' : T.1 ≠ U.1 := fun eq => hne (Subtype.ext eq)
  have hd := proper_disjoint D T.2 U.2 hne'
  have hT := halfMap_mem _ _ h T
  have hU := halfMap_mem _ _ h U
  rw [he] at hT
  exact disjoint_left.mp hd hT hU

private noncomputable def halfEquiv (D : Circumstances) (g : I) (Z : B)
    (h : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ Z).card = 1)
    (hcard : csz (Circumstances.c D) g = Z.card) :
    ↥(cblk (Circumstances.c D) g) ≃ ↥Z := by
  have hF : Fintype.card ↥(cblk (Circumstances.c D) g) = Fintype.card ↥Z := by
    simpa only [Fintype.card_coe, csz] using hcard
  have hinj := halfMap_injective D g Z h
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hF⟩)

private def pairsInColor (D : Circumstances) (f : I) :=
  (Circumstances.A D).filter fun p => p.2 = f

private def quadsInColor (D : Circumstances) (f : I) :=
  (cblk (Circumstances.c D) f).filter fun T => T.1.card = 4

private theorem freeColorUsage (D : Circumstances) {f : I} (hf : f ∈ F D) :
    3 * csz (Circumstances.c D) f + (quadsInColor D f).card +
      2 * (pairsInColor D f).card ≤ 11 := by
  let C := cblk (Circumstances.c D) f
  let P := pairsInColor D f
  let q := quadsInColor D f
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    exact hf'
  have hc := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f
    (univ : Finset V)
  simp only [inter_univ] at hc
  change ((univ : Finset V).filter fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v).card =
    (∑ T ∈ C, T.1.card) + ∑ p ∈ P, p.1.card at hc
  have hsub : ((univ : Finset V).filter fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v) ⊆
      univ.erase (Circumstances.x D) := by
    intro v hv
    exact mem_erase.mpr ⟨fun he => hx (he ▸ (mem_filter.mp hv).2), mem_univ _⟩
  have hcard : ((univ : Finset V).erase (Circumstances.x D)).card = 11 := by simp
  have hle := card_le_card hsub
  rw [hcard, hc] at hle
  have hT (T : ↑(Triples (Circumstances.M D))) :
      T.1.card = 3 + (if T.1.card = 4 then 1 else 0) := by
    have h3 := (mem_filter.mp T.2).2
    have h4 := QuadFrame.maxSize (Circumstances.frame D) T.1
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
    by_cases he : T.1.card = 4
    · simp [he]
    · simp [he]; omega
  have hmass : (∑ T ∈ C, T.1.card) = 3 * C.card + q.card := by
    rw [sum_congr rfl (fun T _ => hT T), sum_add_distrib]
    rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [Nat.mul_comm C.card 3]
    rfl
  have hpair : (∑ p ∈ P, p.1.card) = 2 * P.card := by
    calc
      _ = ∑ _p ∈ P, 2 := sum_congr rfl fun p hp =>
        pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hmass, hpair] at hle
  exact hle


private noncomputable def matching (D : Circumstances) (g : I) (L R : B)
    (hL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hcL : csz (Circumstances.c D) g = L.card)
    (hcR : csz (Circumstances.c D) g = R.card) : ↥L ≃ ↥R :=
  (halfEquiv D g L hL hcL).symm.trans (halfEquiv D g R hR hcR)

private lemma matching_points (D : Circumstances) (g : I) (L R : B)
    (hL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hcL : csz (Circumstances.c D) g = L.card)
    (hcR : csz (Circumstances.c D) g = R.card) (y : L) :
    ∃ T ∈ cblk (Circumstances.c D) g,
      y.1 ∈ T.1 ∧ (matching D g L R hL hR hcL hcR y).1 ∈ T.1 := by
  let e := halfEquiv D g L hL hcL
  let T := e.symm y
  refine ⟨T.1, T.2, ?_, ?_⟩
  · have hh := halfMap_mem _ _ hL T
    change (e T).1 ∈ T.1.1 at hh
    rw [show e T = y from e.apply_symm_apply y] at hh
    exact hh
  · exact halfMap_mem _ _ hR T

private lemma matching_distinct (D : Circumstances) {g h : I} (hgh : g ≠ h) (L R : B)
    (hdisj : Disjoint L R)
    (gL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (gR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hL : ∀ T ∈ cblk (Circumstances.c D) h, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) h, (T.1 ∩ R).card = 1)
    (gcl : csz (Circumstances.c D) g = L.card) (gcr : csz (Circumstances.c D) g = R.card)
    (hcl : csz (Circumstances.c D) h = L.card) (hcr : csz (Circumstances.c D) h = R.card)
    (y : L) :
    matching D g L R gL gR gcl gcr y ≠ matching D h L R hL hR hcl hcr y := by
  intro he
  obtain ⟨T, hT, hyT, hzT⟩ := matching_points D g L R gL gR gcl gcr y
  obtain ⟨U, hU, hyU, hzU⟩ := matching_points D h L R hL hR hcl hcr y
  let z := matching D g L R gL gR gcl gcr y
  have hne : y.1 ≠ z.1 := fun heq => disjoint_left.mp hdisj y.2 (heq.symm ▸ z.2)
  have hTU : T.1 ≠ U.1 := by
    intro heq
    have heq' : T = U := Subtype.ext heq
    exact hgh ((mem_filter.mp hT).2.symm.trans (heq' ▸ (mem_filter.mp hU).2))
  have hL' (T : ↑(Triples (Circumstances.M D))) :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
  have hcard := QuadFrame.linear (Circumstances.frame D) _ (hL' T) _ (hL' U) hTU
  have hy : y.1 ∈ T.1 ∩ U.1 := mem_inter.mpr ⟨hyT, hyU⟩
  have hzU' : z.1 ∈ U.1 := by
    change (matching D g L R gL gR gcl gcr y).1 ∈ U.1
    rw [he]
    exact hzU
  have hz : z.1 ∈ T.1 ∩ U.1 := mem_inter.mpr ⟨hzT, hzU'⟩
  exact hne (card_le_one.mp hcard _ hy _ hz)


private lemma relative_three_cycle {L R : Type} (a b : L ≃ R)
    (hne : ∀ y : L, a y ≠ b y) (label : Fin 3 ≃ L) :
    ∃ k : Fin 3, k ≠ 0 ∧ ∀ i : Fin 3, b (label i) = a (label (i + k)) := by
  let right := label.trans a
  let e := (label.trans b).trans right.symm
  have he (i : Fin 3) : e i ≠ i := by
    intro he
    have h := congrArg right he
    change right (right.symm (b (label i))) = a (label i) at h
    rw [right.apply_symm_apply] at h
    exact hne (label i) h.symm
  obtain ⟨k, hk, hcycle⟩ := derangedThree e he
  refine ⟨k, hk, ?_⟩
  intro i
  have hi := congrArg right (hcycle i)
  change right (right.symm (b (label i))) = a (label (i + k)) at hi
  simpa only [right.apply_symm_apply] using hi


private theorem freeClassFull (D : Circumstances) {f : I} (hf : f ∈ F D) :
    W D ∪ Y D ⊆ (univ : Finset V).filter (fun v =>
      f ∈ used (Circumstances.c D) (Circumstances.A D) v) := by
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  intro v hv
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hv with hw | hy
  · exact suba2_full_W012 (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.minimal D) (Circumstances.coverage D) (Circumstances.residualSix D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D)
      (Circumstances.labels D) hw hf'
  · exact suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
      (Circumstances.labels D) hy hf'

private theorem freeColorFootprint (D : Circumstances) {f : I} (hf : f ∈ F D) :
    let uses := fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v
    6 + ((W D).filter uses).card + ((W34 D).filter uses).card =
      3 * csz (Circumstances.c D) f + (quadsInColor D f).card +
        2 * (pairsInColor D f).card := by
  let uses := fun v => f ∈ used (Circumstances.c D) (Circumstances.A D) v
  let score := fun v => if uses v then (1 : Nat) else 0
  have hcard (U : B) : ∑ v ∈ U, score v = (U.filter uses).card := by
    unfold score
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hxNo : ¬ uses (Circumstances.x D) := by
    change f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D)
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hx : score (Circumstances.x D) = 0 := by simp [score, hxNo]
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hyUse :  ∀ y ∈ Y D, uses y := fun y hy => (mem_filter.mp
    (freeClassFull D hf (mem_union_right _ hy))).2
  have hyscore : ∑ v ∈ Y D, score v = 6 := by
    rw [hcard, filter_eq_self.mpr hyUse, hy]
  have hs : ∑ v : V, score v = score (Circumstances.x D) +
      (∑ v ∈ W D, score v) + (∑ v ∈ W34 D, score v) + ∑ v ∈ Y D, score v :=
    suba2_sum_V_split (Circumstances.labels D) score
  rw [hcard univ, hcard (W D), hcard (W34 D), hx, hyscore, zero_add] at hs
  have hcount := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D)
    f (univ : Finset V)
  simp only [inter_univ] at hcount
  change ((univ : Finset V).filter uses).card =
    (∑ T ∈ cblk (Circumstances.c D) f, T.1.card) + ∑ p ∈ pairsInColor D f, p.1.card at hcount
  have hT (T : ↑(Triples (Circumstances.M D))) :
      T.1.card = 3 + (if T.1.card = 4 then 1 else 0) := by
    have h3 := (mem_filter.mp T.2).2
    have h4 := QuadFrame.maxSize (Circumstances.frame D) T.1
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
    by_cases he : T.1.card = 4
    · simp [he]
    · simp [he]; omega
  have hsum : (∑ T ∈ cblk (Circumstances.c D) f, T.1.card) =
      3 * csz (Circumstances.c D) f + (quadsInColor D f).card := by
    rw [sum_congr rfl (fun T _ => hT T), sum_add_distrib]
    rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    unfold csz quadsInColor
    rw [Nat.mul_comm _ 3]
  have hp : (∑ p ∈ pairsInColor D f, p.1.card) = 2 * (pairsInColor D f).card := by
    calc
      _ = ∑ _p ∈ pairsInColor D f, 2 := sum_congr rfl fun p hp =>
        pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hsum, hp] at hcount
  change 6 + ((W D).filter uses).card + ((W34 D).filter uses).card = _
  rw [← hcount, hs]
  ac_rfl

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


private theorem oneW_of_free_triple (D : Circumstances) {f : I} (hf : f ∈ F D)
    (L R : B) (hYR : Y D = L ∪ R) (hdisjoint : Disjoint L R)
    {T : ↑(Triples (Circumstances.M D))} (ht : T ∈ cblk (Circumstances.c D) f)
    (hc : T.1.card = 3) (hL : (T.1 ∩ L).card = 1) (hR : (T.1 ∩ R).card = 1) :
    ∃ a ∈ L, ∃ b ∈ R, ∃ w ∈ W D ∪ W34 D, T.1 = {w, a, b} := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hL
  obtain ⟨b, hb⟩ := card_eq_one.mp hR
  have hma : a ∈ T.1 ∩ L := by rw [ha]; simp
  have hmb : b ∈ T.1 ∩ R := by rw [hb]; simp
  have hab : a ≠ b := fun he => disjoint_left.mp hdisjoint
    (mem_inter.mp hma).2 (he.symm ▸ (mem_inter.mp hmb).2)
  have hp : ({a,b} : B) ⊆ T.1 := insert_subset (mem_inter.mp hma).1
    (singleton_subset_iff.mpr (mem_inter.mp hmb).1)
  have hd : (T.1 \ {a,b}).card = 1 := by
    rw [card_sdiff_of_subset hp, hc, card_pair hab]
  obtain ⟨w, hw⟩ := card_eq_one.mp hd
  have hwm : w ∈ T.1 \ {a,b} := by rw [hw]; simp
  have hwT := (mem_sdiff.mp hwm).1
  have hwab := (mem_sdiff.mp hwm).2
  have hTw : T.1 = {w,a,b} := by
    ext v
    constructor
    · intro hv
      by_cases hvab : v ∈ ({a,b} : B)
      · exact mem_insert_of_mem hvab
      · have hh : v ∈ T.1 \ ({a,b} : B) := mem_sdiff.mpr ⟨hv, hvab⟩
        rw [hw, mem_singleton] at hh
        exact mem_insert.mpr (Or.inl hh)
    · intro hv
      exact (mem_insert.mp hv).elim (fun he => he.symm ▸ hwT) (fun h => hp h)
  have hwY : w ∉ Y D := by
    intro hwY
    rw [hYR, mem_union] at hwY
    rcases hwY with hwL | hwR
    · have hm : w ∈ T.1 ∩ L := mem_inter.mpr ⟨hwT, hwL⟩
      rw [ha, mem_singleton] at hm
      exact hwab (mem_insert.mpr (Or.inl hm))
    · have hm : w ∈ T.1 ∩ R := mem_inter.mpr ⟨hwT, hwR⟩
      rw [hb, mem_singleton] at hm
      exact hwab (mem_insert.mpr (Or.inr (mem_singleton.mpr hm)))
  have hfx : f ≠ i3 D := fun he => (mem_sdiff.mp hf).2 (by simp [he])
  have hwx : w ≠ Circumstances.x D := fun he =>
    SubA2Frame.hx_not (Circumstances.labels D) f hfx T ht (he ▸ hwT)
  have hW : w ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) :=
    mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
  rw [SubA2Frame.hWeq (Circumstances.labels D)] at hW
  simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at hW ⊢
  exact ⟨a, (mem_inter.mp hma).2, b, (mem_inter.mp hmb).2, w, by tauto, hTw⟩

private theorem threeClassWithPair (D : Circumstances) {f : I} (hf : f ∈ F D)
    (hc : csz (Circumstances.c D) f = 3) {p : B × I}
    (hp : p ∈ pairsInColor D f) :
    pairsInColor D f = {p} ∧ (quadsInColor D f).card = 0 ∧
      ∀ v : V, v ≠ Circumstances.x D → v ∉ p.1 →
        ∃ T ∈ cblk (Circumstances.c D) f, v ∈ T.1 := by
  have hmass := freeColorUsage D hf
  rw [hc] at hmass
  have hpos := card_pos.mpr ⟨p, hp⟩
  have hP : pairsInColor D f = {p} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    rw [card_singleton]
    omega
  have hq : (quadsInColor D f).card = 0 := by omega
  refine ⟨hP, hq, ?_⟩
  let U := (univ : Finset V).filter fun v =>
    f ∈ used (Circumstances.c D) (Circumstances.A D) v
  have hx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hsub : U ⊆ univ.erase (Circumstances.x D) := by
    intro v hv
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro he
    exact hx (he ▸ (mem_filter.mp hv).2)
  have hsum := suba2_color_used_card (Circumstances.proper D) (Circumstances.valid D) f
    (univ : Finset V)
  simp only [inter_univ] at hsum
  change U.card = (∑ T ∈ cblk (Circumstances.c D) f, T.1.card) +
      ∑ e ∈ pairsInColor D f, e.1.card at hsum
  rw [hP, sum_singleton, pair2 ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1] at hsum
  have hlarge : 9 ≤ ∑ T ∈ cblk (Circumstances.c D) f, T.1.card := by
    calc
      9 = ∑ _T ∈ cblk (Circumstances.c D) f, 3 := by
        rw [sum_const, smul_eq_mul, show (cblk (Circumstances.c D) f).card = 3 from hc]
      _ ≤ _ := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hsize : (univ.erase (Circumstances.x D) : Finset V).card = 11 := by simp
  have hU : U = univ.erase (Circumstances.x D) :=
    eq_of_subset_of_card_le hsub (by omega)
  intro v hvx hnv
  have hv : v ∈ U := hU.symm ▸ mem_erase.mpr ⟨hvx, mem_univ v⟩
  rcases mem_union.mp (mem_filter.mp hv).2 with ht | hpair
  · obtain ⟨T, hvT, hTc⟩ := mem_tc.mp ht
    exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hvT⟩
  · obtain ⟨e, he, hve, hef⟩ := mem_pc.mp hpair
    have hm : e ∈ pairsInColor D f := mem_filter.mpr ⟨he, hef⟩
    rw [hP, mem_singleton] at hm
    exact (hnv (hm ▸ hve)).elim


private theorem otherBlock_is_triple (D : Circumstances) (hcounts : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    {T : ↑(Triples (Circumstances.M D))} (hne : T ≠ Q) :
    T.1.card = 3 := by
  have h3 := (mem_filter.mp T.2).2
  have h4 := QuadFrame.maxSize (Circumstances.frame D) T.1
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
  have hQmem : Q.1 ∈ (Triples (Circumstances.M D)).filter (fun s => s.card = 4) :=
    mem_filter.mpr ⟨Q.2, hq⟩
  have hcount : ((Triples (Circumstances.M D)).filter (fun s => s.card = 4)).card = 1 :=
    hcounts.1
  by_contra hne3
  have hTmem : T.1 ∈ (Triples (Circumstances.M D)).filter (fun s => s.card = 4) :=
    mem_filter.mpr ⟨T.2, by omega⟩
  have hle := card_le_card (insert_subset hTmem (singleton_subset_iff.mpr hQmem))
  rw [card_pair (fun he => hne (Subtype.ext he)), hcount] at hle
  omega

private lemma ordinary_block_avoids_pair (D : Circumstances)
    {o : I} {w : V} (hp : (({Circumstances.x D, w} : B), o) ∈ Circumstances.A D)
    {T : ↑(Triples (Circumstances.M D))} (hTc : Circumstances.c D T = o) :
    Circumstances.x D ∉ T.1 ∧ w ∉ T.1 := by
  have hd := (Circumstances.valid D).1 _ hp |>.2 T hTc
  exact ⟨fun hx => disjoint_left.mp hd hx (by simp),
    fun hw => disjoint_left.mp hd hw (by simp)⟩

private lemma distinguished_avoids_W_and_Y (D : Circumstances) :
    Disjoint (SubA2Frame.Tx (Circumstances.labels D)).1 (W D ∪ Y D) := by
  let L := Circumstances.labels D
  have hlo : ({w0 D, w1 D, w2 D, SubA2Frame.w3 L, SubA2Frame.w4 L} : B) =
      univ \ insert (Circumstances.x D) (Y D) := (SubA2Frame.hWeq L).symm
  have hY (v : V) (hv : v ∈ Y D) : v ≠ Circumstances.x D := by
    intro he
    have hx : Circumstances.x D ∈ Y D := he ▸ hv
    exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hYw (v : V) (hv : v ∈ Y D) :
      v ≠ SubA2Frame.w3 L ∧ v ≠ SubA2Frame.w4 L := by
    constructor
    · intro he
      have hw : SubA2Frame.w3 L ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) := by
        rw [← hlo]
        simp
      exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (he ▸ hv))
    · intro he
      have hw : SubA2Frame.w4 L ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) := by
        rw [← hlo]
        simp
      exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (he ▸ hv))
  apply disjoint_left.mpr
  intro v hv hv'
  rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hv
  rcases mem_union.mp hv' with hw | hy
  · have h0 := SubA2Frame.hw0x L
    have h1 := SubA2Frame.hw1x L
    have h2 := SubA2Frame.hw2x L
    have h03 := SubA2Frame.hw03 L
    have h04 := SubA2Frame.hw04 L
    have h13 := SubA2Frame.hw13 L
    have h14 := SubA2Frame.hw14 L
    have h23 := SubA2Frame.hw23 L
    have h24 := SubA2Frame.hw24 L
    simp only [W, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hv.elim h0 (fun h => h.elim h03 h04)
    · exact hv.elim h1 (fun h => h.elim h13 h14)
    · exact hv.elim h2 (fun h => h.elim h23 h24)
  · exact hv.elim (hY v hy) (fun h => h.elim (hYw v hy).1 (hYw v hy).2)

private lemma Wset_eq (D : Circumstances) :
    W D ∪ W34 D = (univ : B) \ insert (Circumstances.x D) (Y D) := by
  rw [SubA2Frame.hWeq (Circumstances.labels D)]
  ext v
  simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton]
  tauto

private lemma Wset_card (D : Circumstances) : (W D ∪ W34 D).card = 5 := by
  have hX : (insert (Circumstances.x D) (Y D)).card = 7 := by
    have hnot : Circumstances.x D ∉ Y D := fun hx =>
      mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
    have hY : (Y D).card = 6 :=
      (nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
        (Circumstances.residualSix D)
    rw [card_insert_of_notMem hnot, hY]
  rw [Wset_eq D, card_sdiff_of_subset (subset_univ _), hX]
  rfl

/- Each of the three triples has one point outside Y. If the color has an
assigned pair, these three points are the complement of that pair in W. -/
private def ordinaryW (D : Circumstances) : Fin 3 → V :=
  ![w0 D, w1 D, w2 D]

private def ordinaryColor (D : Circumstances) : Fin 3 → I :=
  ![i0 D, i1 D, i2 D]

private def outerW (D : Circumstances) : Fin 2 → V :=
  ![SubA2Frame.w3 (Circumstances.labels D), SubA2Frame.w4 (Circumstances.labels D)]

private theorem chosen_ordinary_pair (D : Circumstances) (i : Fin 3) :
    (({Circumstances.x D, ordinaryW D i} : B), ordinaryColor D i) ∈ Circumstances.A D := by
  fin_cases i
  · exact SubA2Frame.hp0 (Circumstances.labels D)
  · exact SubA2Frame.hp1 (Circumstances.labels D)
  · exact SubA2Frame.hp2 (Circumstances.labels D)

private theorem ordinaryW_mem (D : Circumstances) (i : Fin 3) : ordinaryW D i ∈ W D := by
  fin_cases i <;> simp [ordinaryW, W]

private theorem outerW_mem (D : Circumstances) (i : Fin 2) : outerW D i ∈ W34 D := by
  fin_cases i <;> simp [outerW, W34]

private theorem ordinaryColor_mem (D : Circumstances) (i : Fin 3) :
    ordinaryColor D i ∈ O D := by
  fin_cases i <;> simp [ordinaryColor, O]

private def WbyGroup (D : Circumstances) : Fin 3 ⊕ Fin 2 → V :=
  Sum.elim (ordinaryW D) (outerW D)

set_option maxHeartbeats 800000 in
private theorem WbyGroup_injective (D : Circumstances) : Function.Injective (WbyGroup D) := by
  let L := Circumstances.labels D
  have h01 := SubA2Frame.hw01 L
  have h02 := SubA2Frame.hw02 L
  have h03 := SubA2Frame.hw03 L
  have h04 := SubA2Frame.hw04 L
  have h12 := SubA2Frame.hw12 L
  have h13 := SubA2Frame.hw13 L
  have h14 := SubA2Frame.hw14 L
  have h23 := SubA2Frame.hw23 L
  have h24 := SubA2Frame.hw24 L
  have h34 := SubA2Frame.hw34 L
  rintro (a | a) (b | b) h <;> fin_cases a <;> fin_cases b <;>
    simp [WbyGroup, ordinaryW, outerW, w0, w1, w2, L, h01, h02, h03, h04, h12, h13, h14,
      h23, h24, h34, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm,
      h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at h ⊢

/- Numbering the quad's ordinary point by zero also permutes the
corresponding ordinary pair colors. The two outer labels stay fixed. -/
private def rootedW (D : Circumstances) (root : Fin 3) : Fin 5 ↪ V :=
  ((finSumFinEquiv (m := 3) (n := 2)).symm.trans
    (Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _))).toEmbedding.trans
      ⟨WbyGroup D, WbyGroup_injective D⟩

private theorem rootedW_mem (D : Circumstances) (root : Fin 3) (j : Fin 5) :
    rootedW D root j ∈ W D ∪ W34 D := by
  let e := ((finSumFinEquiv (m := 3) (n := 2)).symm.trans
    (Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _)))
  change WbyGroup D (e j) ∈ W D ∪ W34 D
  cases e j with
  | inl i => exact mem_union_left _ (ordinaryW_mem D i)
  | inr i => exact mem_union_right _ (outerW_mem D i)



end C00NormalizeGeometry
end


section
/- Order the two free classes by their common first half of Y.
Their second-half indices then differ by a nonzero shift. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NormalizeGeometry (halfEquiv halfMap_mem matching matching_distinct relative_three_cycle)

namespace C00W012Matching

private structure IndexedMatchings (D : Circumstances) (g j : I) (L R : B) where
  left : Fin 3 ≃ ↥L
  right : Fin 3 ≃ ↥R
  first : Fin 3 ≃ ↥(cblk (Circumstances.c D) g)
  second : Fin 3 ≃ ↥(cblk (Circumstances.c D) j)
  shift : Fin 3
  shift_ne : shift ≠ 0
  first_left : ∀ i, (left i).1 ∈ (first i).1.1
  first_right : ∀ i, (right i).1 ∈ (first i).1.1
  second_left : ∀ i, (left i).1 ∈ (second i).1.1
  second_right : ∀ i, (right (i + shift)).1 ∈ (second i).1.1

theorem indexed_matchings (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (L R : B) (hLR : Disjoint L R)
    (gL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (gR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (jL : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ L).card = 1)
    (jR : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ R).card = 1)
    (hgl : csz (Circumstances.c D) g = L.card) (hgr : csz (Circumstances.c D) g = R.card)
    (hjl : csz (Circumstances.c D) j = L.card) (hjr : csz (Circumstances.c D) j = R.card)
    (first : Fin 3 ≃ ↥(cblk (Circumstances.c D) g)) :
    ∃ M : IndexedMatchings D g j L R, M.first = first := by
  let eGL := halfEquiv D g L gL hgl
  let eGR := halfEquiv D g R gR hgr
  let eJL := halfEquiv D j L jL hjl
  let eJR := halfEquiv D j R jR hjr
  let eL := first.trans eGL
  let eR := first.trans eGR
  let second := eL.trans eJL.symm
  have hdiff := matching_distinct D hgj L R hLR gL gR jL jR hgl hgr hjl hjr
  obtain ⟨shift, hshift, hcycle⟩ := relative_three_cycle
    (matching D g L R gL gR hgl hgr) (matching D j L R jL jR hjl hjr) hdiff eL
  refine ⟨⟨eL, eR, first, second, shift, hshift, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun i => halfMap_mem _ _ gL (first i)
  · exact fun i => halfMap_mem _ _ gR (first i)
  · intro i
    have h := halfMap_mem _ _ jL (second i)
    change (eJL (eJL.symm (eL i))).1 ∈ (second i).1.1 at h
    rwa [eJL.apply_symm_apply] at h
  · intro i
    have he : eJR (second i) = eR (i + shift) := by
      have hi := hcycle i
      change eJR (second i) = eGR (eGL.symm (eGL (first (i + shift)))) at hi
      rwa [eGL.symm_apply_apply] at hi
    have h := halfMap_mem _ _ jR (second i)
    change (eJR (second i)).1 ∈ (second i).1.1 at h
    rwa [he] at h

end C00W012Matching
end


section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00NormalizedCertificate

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

private abbrev Raw := List (List Nat) × List (List Nat)

private def W : List Nat := List.range 5
private def W012 : List Nat := List.range 3

private def W34 : List Nat := [3, 4]
private def positivePartners : List Nat := [1, 2, 3, 4]
private def shifts : List Nat := [1, 2]

private def allPairs (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.filterMap fun b => if a < b then some [a, b] else none

private def triplesFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.filterMap fun c =>
    if a < b && b < c then some [a, b, c] else none

private def quadsFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => (triplesFrom xs).filterMap fun bs =>
    if a < bs.head! then some (a :: bs) else none

private def triples : List Block := [
  ⟨7, 0x4006⟩,
  ⟨11, 0x800a⟩,
  ⟨19, 0x10012⟩,
  ⟨35, 0x20022⟩,
  ⟨67, 0x40042⟩,
  ⟨131, 0x80082⟩,
  ⟨259, 0x100102⟩,
  ⟨515, 0x200202⟩,
  ⟨1027, 0x400402⟩,
  ⟨13, 0x800000c⟩,
  ⟨21, 0x10000014⟩,
  ⟨37, 0x20000024⟩,
  ⟨69, 0x40000044⟩,
  ⟨133, 0x80000084⟩,
  ⟨261, 0x100000104⟩,
  ⟨517, 0x200000204⟩,
  ⟨1029, 0x400000404⟩,
  ⟨25, 0x10000000018⟩,
  ⟨41, 0x20000000028⟩,
  ⟨73, 0x40000000048⟩,
  ⟨137, 0x80000000088⟩,
  ⟨265, 0x100000000108⟩,
  ⟨521, 0x200000000208⟩,
  ⟨1033, 0x400000000408⟩,
  ⟨49, 0x20000000000030⟩,
  ⟨81, 0x40000000000050⟩,
  ⟨145, 0x80000000000090⟩,
  ⟨273, 0x100000000000110⟩,
  ⟨529, 0x200000000000210⟩,
  ⟨1041, 0x400000000000410⟩,
  ⟨97, 0x40000000000000060⟩,
  ⟨161, 0x800000000000000a0⟩,
  ⟨289, 0x100000000000000120⟩,
  ⟨545, 0x200000000000000220⟩,
  ⟨1057, 0x400000000000000420⟩,
  ⟨193, 0x800000000000000000c0⟩,
  ⟨321, 0x100000000000000000140⟩,
  ⟨577, 0x200000000000000000240⟩,
  ⟨1089, 0x400000000000000000440⟩,
  ⟨385, 0x100000000000000000000180⟩,
  ⟨641, 0x200000000000000000000280⟩,
  ⟨1153, 0x400000000000000000000480⟩,
  ⟨769, 0x200000000000000000000000300⟩,
  ⟨1281, 0x400000000000000000000000500⟩,
  ⟨1537, 0x400000000000000000000000000600⟩,
  ⟨14, 0x800c000⟩,
  ⟨22, 0x10014000⟩,
  ⟨38, 0x20024000⟩,
  ⟨70, 0x40044000⟩,
  ⟨134, 0x80084000⟩,
  ⟨262, 0x100104000⟩,
  ⟨518, 0x200204000⟩,
  ⟨1030, 0x400404000⟩,
  ⟨26, 0x10000018000⟩,
  ⟨42, 0x20000028000⟩,
  ⟨74, 0x40000048000⟩,
  ⟨138, 0x80000088000⟩,
  ⟨266, 0x100000108000⟩,
  ⟨522, 0x200000208000⟩,
  ⟨1034, 0x400000408000⟩,
  ⟨50, 0x20000000030000⟩,
  ⟨82, 0x40000000050000⟩,
  ⟨146, 0x80000000090000⟩,
  ⟨274, 0x100000000110000⟩,
  ⟨530, 0x200000000210000⟩,
  ⟨1042, 0x400000000410000⟩,
  ⟨98, 0x40000000000060000⟩,
  ⟨162, 0x800000000000a0000⟩,
  ⟨290, 0x100000000000120000⟩,
  ⟨546, 0x200000000000220000⟩,
  ⟨1058, 0x400000000000420000⟩,
  ⟨194, 0x800000000000000c0000⟩,
  ⟨322, 0x100000000000000140000⟩,
  ⟨578, 0x200000000000000240000⟩,
  ⟨1090, 0x400000000000000440000⟩,
  ⟨386, 0x100000000000000000180000⟩,
  ⟨642, 0x200000000000000000280000⟩,
  ⟨1154, 0x400000000000000000480000⟩,
  ⟨770, 0x200000000000000000000300000⟩,
  ⟨1282, 0x400000000000000000000500000⟩,
  ⟨1538, 0x400000000000000000000000600000⟩,
  ⟨28, 0x10018000000⟩,
  ⟨44, 0x20028000000⟩,
  ⟨76, 0x40048000000⟩,
  ⟨140, 0x80088000000⟩,
  ⟨268, 0x100108000000⟩,
  ⟨524, 0x200208000000⟩,
  ⟨1036, 0x400408000000⟩,
  ⟨52, 0x20000030000000⟩,
  ⟨84, 0x40000050000000⟩,
  ⟨148, 0x80000090000000⟩,
  ⟨276, 0x100000110000000⟩,
  ⟨532, 0x200000210000000⟩,
  ⟨1044, 0x400000410000000⟩,
  ⟨100, 0x40000000060000000⟩,
  ⟨164, 0x800000000a0000000⟩,
  ⟨292, 0x100000000120000000⟩,
  ⟨548, 0x200000000220000000⟩,
  ⟨1060, 0x400000000420000000⟩,
  ⟨196, 0x800000000000c0000000⟩,
  ⟨324, 0x100000000000140000000⟩,
  ⟨580, 0x200000000000240000000⟩,
  ⟨1092, 0x400000000000440000000⟩,
  ⟨388, 0x100000000000000180000000⟩,
  ⟨644, 0x200000000000000280000000⟩,
  ⟨1156, 0x400000000000000480000000⟩,
  ⟨772, 0x200000000000000000300000000⟩,
  ⟨1284, 0x400000000000000000500000000⟩,
  ⟨1540, 0x400000000000000000000600000000⟩,
  ⟨56, 0x20030000000000⟩,
  ⟨88, 0x40050000000000⟩,
  ⟨152, 0x80090000000000⟩,
  ⟨280, 0x100110000000000⟩,
  ⟨536, 0x200210000000000⟩,
  ⟨1048, 0x400410000000000⟩,
  ⟨104, 0x40000060000000000⟩,
  ⟨168, 0x800000a0000000000⟩,
  ⟨296, 0x100000120000000000⟩,
  ⟨552, 0x200000220000000000⟩,
  ⟨1064, 0x400000420000000000⟩,
  ⟨200, 0x800000000c0000000000⟩,
  ⟨328, 0x100000000140000000000⟩,
  ⟨584, 0x200000000240000000000⟩,
  ⟨1096, 0x400000000440000000000⟩,
  ⟨392, 0x100000000000180000000000⟩,
  ⟨648, 0x200000000000280000000000⟩,
  ⟨1160, 0x400000000000480000000000⟩,
  ⟨776, 0x200000000000000300000000000⟩,
  ⟨1288, 0x400000000000000500000000000⟩,
  ⟨1544, 0x400000000000000000600000000000⟩,
  ⟨112, 0x40060000000000000⟩,
  ⟨176, 0x800a0000000000000⟩,
  ⟨304, 0x100120000000000000⟩,
  ⟨560, 0x200220000000000000⟩,
  ⟨1072, 0x400420000000000000⟩,
  ⟨208, 0x800000c0000000000000⟩,
  ⟨336, 0x100000140000000000000⟩,
  ⟨592, 0x200000240000000000000⟩,
  ⟨1104, 0x400000440000000000000⟩,
  ⟨400, 0x100000000180000000000000⟩,
  ⟨656, 0x200000000280000000000000⟩,
  ⟨1168, 0x400000000480000000000000⟩,
  ⟨784, 0x200000000000300000000000000⟩,
  ⟨1296, 0x400000000000500000000000000⟩,
  ⟨1552, 0x400000000000000600000000000000⟩,
  ⟨224, 0x800c0000000000000000⟩,
  ⟨352, 0x100140000000000000000⟩,
  ⟨608, 0x200240000000000000000⟩,
  ⟨1120, 0x400440000000000000000⟩,
  ⟨416, 0x100000180000000000000000⟩,
  ⟨672, 0x200000280000000000000000⟩,
  ⟨1184, 0x400000480000000000000000⟩,
  ⟨800, 0x200000000300000000000000000⟩,
  ⟨1312, 0x400000000500000000000000000⟩,
  ⟨1568, 0x400000000000600000000000000000⟩,
  ⟨448, 0x100180000000000000000000⟩,
  ⟨704, 0x200280000000000000000000⟩,
  ⟨1216, 0x400480000000000000000000⟩,
  ⟨832, 0x200000300000000000000000000⟩,
  ⟨1344, 0x400000500000000000000000000⟩,
  ⟨1600, 0x400000000600000000000000000000⟩,
  ⟨896, 0x200300000000000000000000000⟩,
  ⟨1408, 0x400500000000000000000000000⟩,
  ⟨1664, 0x400000600000000000000000000000⟩,
  ⟨1792, 0x400600000000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem triples_eq : triples = (triplesFrom (List.range 11)).map block := by
  decide +kernel
private def quads : List Block := [
  ⟨15, 0x800c00e⟩,
  ⟨23, 0x10014016⟩,
  ⟨39, 0x20024026⟩,
  ⟨71, 0x40044046⟩,
  ⟨135, 0x80084086⟩,
  ⟨263, 0x100104106⟩,
  ⟨519, 0x200204206⟩,
  ⟨1031, 0x400404406⟩,
  ⟨27, 0x1000001801a⟩,
  ⟨43, 0x2000002802a⟩,
  ⟨75, 0x4000004804a⟩,
  ⟨139, 0x8000008808a⟩,
  ⟨267, 0x10000010810a⟩,
  ⟨523, 0x20000020820a⟩,
  ⟨1035, 0x40000040840a⟩,
  ⟨51, 0x20000000030032⟩,
  ⟨83, 0x40000000050052⟩,
  ⟨147, 0x80000000090092⟩,
  ⟨275, 0x100000000110112⟩,
  ⟨531, 0x200000000210212⟩,
  ⟨1043, 0x400000000410412⟩,
  ⟨99, 0x40000000000060062⟩,
  ⟨163, 0x800000000000a00a2⟩,
  ⟨291, 0x100000000000120122⟩,
  ⟨547, 0x200000000000220222⟩,
  ⟨1059, 0x400000000000420422⟩,
  ⟨195, 0x800000000000000c00c2⟩,
  ⟨323, 0x100000000000000140142⟩,
  ⟨579, 0x200000000000000240242⟩,
  ⟨1091, 0x400000000000000440442⟩,
  ⟨387, 0x100000000000000000180182⟩,
  ⟨643, 0x200000000000000000280282⟩,
  ⟨1155, 0x400000000000000000480482⟩,
  ⟨771, 0x200000000000000000000300302⟩,
  ⟨1283, 0x400000000000000000000500502⟩,
  ⟨1539, 0x400000000000000000000000600602⟩,
  ⟨29, 0x1001800001c⟩,
  ⟨45, 0x2002800002c⟩,
  ⟨77, 0x4004800004c⟩,
  ⟨141, 0x8008800008c⟩,
  ⟨269, 0x10010800010c⟩,
  ⟨525, 0x20020800020c⟩,
  ⟨1037, 0x40040800040c⟩,
  ⟨53, 0x20000030000034⟩,
  ⟨85, 0x40000050000054⟩,
  ⟨149, 0x80000090000094⟩,
  ⟨277, 0x100000110000114⟩,
  ⟨533, 0x200000210000214⟩,
  ⟨1045, 0x400000410000414⟩,
  ⟨101, 0x40000000060000064⟩,
  ⟨165, 0x800000000a00000a4⟩,
  ⟨293, 0x100000000120000124⟩,
  ⟨549, 0x200000000220000224⟩,
  ⟨1061, 0x400000000420000424⟩,
  ⟨197, 0x800000000000c00000c4⟩,
  ⟨325, 0x100000000000140000144⟩,
  ⟨581, 0x200000000000240000244⟩,
  ⟨1093, 0x400000000000440000444⟩,
  ⟨389, 0x100000000000000180000184⟩,
  ⟨645, 0x200000000000000280000284⟩,
  ⟨1157, 0x400000000000000480000484⟩,
  ⟨773, 0x200000000000000000300000304⟩,
  ⟨1285, 0x400000000000000000500000504⟩,
  ⟨1541, 0x400000000000000000000600000604⟩,
  ⟨57, 0x20030000000038⟩,
  ⟨89, 0x40050000000058⟩,
  ⟨153, 0x80090000000098⟩,
  ⟨281, 0x100110000000118⟩,
  ⟨537, 0x200210000000218⟩,
  ⟨1049, 0x400410000000418⟩,
  ⟨105, 0x40000060000000068⟩,
  ⟨169, 0x800000a00000000a8⟩,
  ⟨297, 0x100000120000000128⟩,
  ⟨553, 0x200000220000000228⟩,
  ⟨1065, 0x400000420000000428⟩,
  ⟨201, 0x800000000c00000000c8⟩,
  ⟨329, 0x100000000140000000148⟩,
  ⟨585, 0x200000000240000000248⟩,
  ⟨1097, 0x400000000440000000448⟩,
  ⟨393, 0x100000000000180000000188⟩,
  ⟨649, 0x200000000000280000000288⟩,
  ⟨1161, 0x400000000000480000000488⟩,
  ⟨777, 0x200000000000000300000000308⟩,
  ⟨1289, 0x400000000000000500000000508⟩,
  ⟨1545, 0x400000000000000000600000000608⟩,
  ⟨113, 0x40060000000000070⟩,
  ⟨177, 0x800a00000000000b0⟩,
  ⟨305, 0x100120000000000130⟩,
  ⟨561, 0x200220000000000230⟩,
  ⟨1073, 0x400420000000000430⟩,
  ⟨209, 0x800000c00000000000d0⟩,
  ⟨337, 0x100000140000000000150⟩,
  ⟨593, 0x200000240000000000250⟩,
  ⟨1105, 0x400000440000000000450⟩,
  ⟨401, 0x100000000180000000000190⟩,
  ⟨657, 0x200000000280000000000290⟩,
  ⟨1169, 0x400000000480000000000490⟩,
  ⟨785, 0x200000000000300000000000310⟩,
  ⟨1297, 0x400000000000500000000000510⟩,
  ⟨1553, 0x400000000000000600000000000610⟩,
  ⟨225, 0x800c00000000000000e0⟩,
  ⟨353, 0x100140000000000000160⟩,
  ⟨609, 0x200240000000000000260⟩,
  ⟨1121, 0x400440000000000000460⟩,
  ⟨417, 0x1000001800000000000001a0⟩,
  ⟨673, 0x2000002800000000000002a0⟩,
  ⟨1185, 0x4000004800000000000004a0⟩,
  ⟨801, 0x200000000300000000000000320⟩,
  ⟨1313, 0x400000000500000000000000520⟩,
  ⟨1569, 0x400000000000600000000000000620⟩,
  ⟨449, 0x1001800000000000000001c0⟩,
  ⟨705, 0x2002800000000000000002c0⟩,
  ⟨1217, 0x4004800000000000000004c0⟩,
  ⟨833, 0x200000300000000000000000340⟩,
  ⟨1345, 0x400000500000000000000000540⟩,
  ⟨1601, 0x400000000600000000000000000640⟩,
  ⟨897, 0x200300000000000000000000380⟩,
  ⟨1409, 0x400500000000000000000000580⟩,
  ⟨1665, 0x400000600000000000000000000680⟩,
  ⟨1793, 0x400600000000000000000000000700⟩,
  ⟨30, 0x1001801c000⟩,
  ⟨46, 0x2002802c000⟩,
  ⟨78, 0x4004804c000⟩,
  ⟨142, 0x8008808c000⟩,
  ⟨270, 0x10010810c000⟩,
  ⟨526, 0x20020820c000⟩,
  ⟨1038, 0x40040840c000⟩,
  ⟨54, 0x20000030034000⟩,
  ⟨86, 0x40000050054000⟩,
  ⟨150, 0x80000090094000⟩,
  ⟨278, 0x100000110114000⟩,
  ⟨534, 0x200000210214000⟩,
  ⟨1046, 0x400000410414000⟩,
  ⟨102, 0x40000000060064000⟩,
  ⟨166, 0x800000000a00a4000⟩,
  ⟨294, 0x100000000120124000⟩,
  ⟨550, 0x200000000220224000⟩,
  ⟨1062, 0x400000000420424000⟩,
  ⟨198, 0x800000000000c00c4000⟩,
  ⟨326, 0x100000000000140144000⟩,
  ⟨582, 0x200000000000240244000⟩,
  ⟨1094, 0x400000000000440444000⟩,
  ⟨390, 0x100000000000000180184000⟩,
  ⟨646, 0x200000000000000280284000⟩,
  ⟨1158, 0x400000000000000480484000⟩,
  ⟨774, 0x200000000000000000300304000⟩,
  ⟨1286, 0x400000000000000000500504000⟩,
  ⟨1542, 0x400000000000000000000600604000⟩,
  ⟨58, 0x20030000038000⟩,
  ⟨90, 0x40050000058000⟩,
  ⟨154, 0x80090000098000⟩,
  ⟨282, 0x100110000118000⟩,
  ⟨538, 0x200210000218000⟩,
  ⟨1050, 0x400410000418000⟩,
  ⟨106, 0x40000060000068000⟩,
  ⟨170, 0x800000a00000a8000⟩,
  ⟨298, 0x100000120000128000⟩,
  ⟨554, 0x200000220000228000⟩,
  ⟨1066, 0x400000420000428000⟩,
  ⟨202, 0x800000000c00000c8000⟩,
  ⟨330, 0x100000000140000148000⟩,
  ⟨586, 0x200000000240000248000⟩,
  ⟨1098, 0x400000000440000448000⟩,
  ⟨394, 0x100000000000180000188000⟩,
  ⟨650, 0x200000000000280000288000⟩,
  ⟨1162, 0x400000000000480000488000⟩,
  ⟨778, 0x200000000000000300000308000⟩,
  ⟨1290, 0x400000000000000500000508000⟩,
  ⟨1546, 0x400000000000000000600000608000⟩,
  ⟨114, 0x40060000000070000⟩,
  ⟨178, 0x800a00000000b0000⟩,
  ⟨306, 0x100120000000130000⟩,
  ⟨562, 0x200220000000230000⟩,
  ⟨1074, 0x400420000000430000⟩,
  ⟨210, 0x800000c00000000d0000⟩,
  ⟨338, 0x100000140000000150000⟩,
  ⟨594, 0x200000240000000250000⟩,
  ⟨1106, 0x400000440000000450000⟩,
  ⟨402, 0x100000000180000000190000⟩,
  ⟨658, 0x200000000280000000290000⟩,
  ⟨1170, 0x400000000480000000490000⟩,
  ⟨786, 0x200000000000300000000310000⟩,
  ⟨1298, 0x400000000000500000000510000⟩,
  ⟨1554, 0x400000000000000600000000610000⟩,
  ⟨226, 0x800c00000000000e0000⟩,
  ⟨354, 0x100140000000000160000⟩,
  ⟨610, 0x200240000000000260000⟩,
  ⟨1122, 0x400440000000000460000⟩,
  ⟨418, 0x1000001800000000001a0000⟩,
  ⟨674, 0x2000002800000000002a0000⟩,
  ⟨1186, 0x4000004800000000004a0000⟩,
  ⟨802, 0x200000000300000000000320000⟩,
  ⟨1314, 0x400000000500000000000520000⟩,
  ⟨1570, 0x400000000000600000000000620000⟩,
  ⟨450, 0x1001800000000000001c0000⟩,
  ⟨706, 0x2002800000000000002c0000⟩,
  ⟨1218, 0x4004800000000000004c0000⟩,
  ⟨834, 0x200000300000000000000340000⟩,
  ⟨1346, 0x400000500000000000000540000⟩,
  ⟨1602, 0x400000000600000000000000640000⟩,
  ⟨898, 0x200300000000000000000380000⟩,
  ⟨1410, 0x400500000000000000000580000⟩,
  ⟨1666, 0x400000600000000000000000680000⟩,
  ⟨1794, 0x400600000000000000000000700000⟩,
  ⟨60, 0x20030038000000⟩,
  ⟨92, 0x40050058000000⟩,
  ⟨156, 0x80090098000000⟩,
  ⟨284, 0x100110118000000⟩,
  ⟨540, 0x200210218000000⟩,
  ⟨1052, 0x400410418000000⟩,
  ⟨108, 0x40000060068000000⟩,
  ⟨172, 0x800000a00a8000000⟩,
  ⟨300, 0x100000120128000000⟩,
  ⟨556, 0x200000220228000000⟩,
  ⟨1068, 0x400000420428000000⟩,
  ⟨204, 0x800000000c00c8000000⟩,
  ⟨332, 0x100000000140148000000⟩,
  ⟨588, 0x200000000240248000000⟩,
  ⟨1100, 0x400000000440448000000⟩,
  ⟨396, 0x100000000000180188000000⟩,
  ⟨652, 0x200000000000280288000000⟩,
  ⟨1164, 0x400000000000480488000000⟩,
  ⟨780, 0x200000000000000300308000000⟩,
  ⟨1292, 0x400000000000000500508000000⟩,
  ⟨1548, 0x400000000000000000600608000000⟩,
  ⟨116, 0x40060000070000000⟩,
  ⟨180, 0x800a00000b0000000⟩,
  ⟨308, 0x100120000130000000⟩,
  ⟨564, 0x200220000230000000⟩,
  ⟨1076, 0x400420000430000000⟩,
  ⟨212, 0x800000c00000d0000000⟩,
  ⟨340, 0x100000140000150000000⟩,
  ⟨596, 0x200000240000250000000⟩,
  ⟨1108, 0x400000440000450000000⟩,
  ⟨404, 0x100000000180000190000000⟩,
  ⟨660, 0x200000000280000290000000⟩,
  ⟨1172, 0x400000000480000490000000⟩,
  ⟨788, 0x200000000000300000310000000⟩,
  ⟨1300, 0x400000000000500000510000000⟩,
  ⟨1556, 0x400000000000000600000610000000⟩,
  ⟨228, 0x800c00000000e0000000⟩,
  ⟨356, 0x100140000000160000000⟩,
  ⟨612, 0x200240000000260000000⟩,
  ⟨1124, 0x400440000000460000000⟩,
  ⟨420, 0x1000001800000001a0000000⟩,
  ⟨676, 0x2000002800000002a0000000⟩,
  ⟨1188, 0x4000004800000004a0000000⟩,
  ⟨804, 0x200000000300000000320000000⟩,
  ⟨1316, 0x400000000500000000520000000⟩,
  ⟨1572, 0x400000000000600000000620000000⟩,
  ⟨452, 0x1001800000000001c0000000⟩,
  ⟨708, 0x2002800000000002c0000000⟩,
  ⟨1220, 0x4004800000000004c0000000⟩,
  ⟨836, 0x200000300000000000340000000⟩,
  ⟨1348, 0x400000500000000000540000000⟩,
  ⟨1604, 0x400000000600000000000640000000⟩,
  ⟨900, 0x200300000000000000380000000⟩,
  ⟨1412, 0x400500000000000000580000000⟩,
  ⟨1668, 0x400000600000000000000680000000⟩,
  ⟨1796, 0x400600000000000000000700000000⟩,
  ⟨120, 0x40060070000000000⟩,
  ⟨184, 0x800a00b0000000000⟩,
  ⟨312, 0x100120130000000000⟩,
  ⟨568, 0x200220230000000000⟩,
  ⟨1080, 0x400420430000000000⟩,
  ⟨216, 0x800000c00d0000000000⟩,
  ⟨344, 0x100000140150000000000⟩,
  ⟨600, 0x200000240250000000000⟩,
  ⟨1112, 0x400000440450000000000⟩,
  ⟨408, 0x100000000180190000000000⟩,
  ⟨664, 0x200000000280290000000000⟩,
  ⟨1176, 0x400000000480490000000000⟩,
  ⟨792, 0x200000000000300310000000000⟩,
  ⟨1304, 0x400000000000500510000000000⟩,
  ⟨1560, 0x400000000000000600610000000000⟩,
  ⟨232, 0x800c00000e0000000000⟩,
  ⟨360, 0x100140000160000000000⟩,
  ⟨616, 0x200240000260000000000⟩,
  ⟨1128, 0x400440000460000000000⟩,
  ⟨424, 0x1000001800001a0000000000⟩,
  ⟨680, 0x2000002800002a0000000000⟩,
  ⟨1192, 0x4000004800004a0000000000⟩,
  ⟨808, 0x200000000300000320000000000⟩,
  ⟨1320, 0x400000000500000520000000000⟩,
  ⟨1576, 0x400000000000600000620000000000⟩,
  ⟨456, 0x1001800000001c0000000000⟩,
  ⟨712, 0x2002800000002c0000000000⟩,
  ⟨1224, 0x4004800000004c0000000000⟩,
  ⟨840, 0x200000300000000340000000000⟩,
  ⟨1352, 0x400000500000000540000000000⟩,
  ⟨1608, 0x400000000600000000640000000000⟩,
  ⟨904, 0x200300000000000380000000000⟩,
  ⟨1416, 0x400500000000000580000000000⟩,
  ⟨1672, 0x400000600000000000680000000000⟩,
  ⟨1800, 0x400600000000000000700000000000⟩,
  ⟨240, 0x800c00e0000000000000⟩,
  ⟨368, 0x100140160000000000000⟩,
  ⟨624, 0x200240260000000000000⟩,
  ⟨1136, 0x400440460000000000000⟩,
  ⟨432, 0x1000001801a0000000000000⟩,
  ⟨688, 0x2000002802a0000000000000⟩,
  ⟨1200, 0x4000004804a0000000000000⟩,
  ⟨816, 0x200000000300320000000000000⟩,
  ⟨1328, 0x400000000500520000000000000⟩,
  ⟨1584, 0x400000000000600620000000000000⟩,
  ⟨464, 0x1001800001c0000000000000⟩,
  ⟨720, 0x2002800002c0000000000000⟩,
  ⟨1232, 0x4004800004c0000000000000⟩,
  ⟨848, 0x200000300000340000000000000⟩,
  ⟨1360, 0x400000500000540000000000000⟩,
  ⟨1616, 0x400000000600000640000000000000⟩,
  ⟨912, 0x200300000000380000000000000⟩,
  ⟨1424, 0x400500000000580000000000000⟩,
  ⟨1680, 0x400000600000000680000000000000⟩,
  ⟨1808, 0x400600000000000700000000000000⟩,
  ⟨480, 0x1001801c0000000000000000⟩,
  ⟨736, 0x2002802c0000000000000000⟩,
  ⟨1248, 0x4004804c0000000000000000⟩,
  ⟨864, 0x200000300340000000000000000⟩,
  ⟨1376, 0x400000500540000000000000000⟩,
  ⟨1632, 0x400000000600640000000000000000⟩,
  ⟨928, 0x200300000380000000000000000⟩,
  ⟨1440, 0x400500000580000000000000000⟩,
  ⟨1696, 0x400000600000680000000000000000⟩,
  ⟨1824, 0x400600000000700000000000000000⟩,
  ⟨960, 0x200300380000000000000000000⟩,
  ⟨1472, 0x400500580000000000000000000⟩,
  ⟨1728, 0x400000600680000000000000000000⟩,
  ⟨1856, 0x400600000700000000000000000000⟩,
  ⟨1920, 0x400600700000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem quads_eq : quads = (quadsFrom (List.range 11)).map block := by
  decide +kernel

private def permutations3 {α : Type} : List α → List (List α)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => []

private def associate (slots : List (List Nat)) (shift : Nat) : List (List Nat) :=
  slots.zipIdx.map fun (ws, j) => ws ++ [5 + j, 8 + (j + shift) % 3]

private def Tx : List Nat := [3, 4, 11]
private def xEdges : List (List Nat) := (List.range 3 ++ List.range' 5 6).map fun v => [v, 11]

private def rawW012 : List Raw :=
  positivePartners.flatMap fun u =>
    (positivePartners.erase u).flatMap fun v =>
      shifts.flatMap fun shift =>
        (permutations3 ((positivePartners.erase v).map List.singleton)).map fun vs =>
          (associate ((positivePartners.erase u).map List.singleton) 0 ++
            associate vs shift ++ [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u], [0, v]])

private def rootPairs (u : Option Nat) : List (List Nat) :=
  match u with
  | none => []
  | some u => [[u, 3]]

private def slotsAt34 (u : Option Nat) : List (List Nat) :=
  (match u with
   | none => W012
   | some u => (W012.erase u) ++ [4]).map List.singleton

private def W34Partners : List (Option Nat) := none :: W012.map some

private def rawW34 : List Raw :=
  W34Partners.flatMap fun u =>
    W34Partners.flatMap fun v =>
      if u.isSome && u == v then []
      else shifts.flatMap fun shift =>
        (permutations3 (slotsAt34 v)).flatMap fun vs =>
          W012.map fun j =>
            (associate (slotsAt34 u) 0 ++ associate vs shift ++
              [[3, 5, 6, 7], [8, 9, 10], Tx],
             rootPairs u ++ rootPairs v ++ [[j, 4], W012.erase j])

private abbrev SlotChoice := List (List Nat) × List (List Nat)

private def ordinarySlots : List SlotChoice :=
  ((W012.map List.singleton), []) ::
    ((allPairs W).filter (· != W34)).map fun p =>
      ((W.filter (· ∉ p)).map List.singleton, [p])

private def quadSlots : List SlotChoice :=
  W34.flatMap fun r =>
    let points := W012 ++ [r]
    (allPairs points).map fun pair =>
      let groups := pair :: (points.filter (· ∉ pair)).map List.singleton
      (groups.mergeSort (fun a b => a.head! ≤ b.head!), [])

private def rawOutside (quadInO : Bool) : List Raw :=
  (if quadInO then ordinarySlots else quadSlots).flatMap fun (a, ea) =>
    ordinarySlots.flatMap fun (b, eb) =>
      shifts.flatMap fun shift =>
        (permutations3 b).flatMap fun vs =>
          W34.flatMap fun r =>
            W012.map fun u =>
              (associate a 0 ++ associate vs shift ++ [[5, 6, 7], [8, 9, 10], Tx],
                ea ++ eb ++ [[u, r], W012.erase u])

private def unionEdges (bs : List Block) : Option Nat :=
  bs.foldlM (fun acc b => if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) 0

private structure State where
  fixed : Array Nat
  forbidden : Nat
  quadInO : Bool
  deriving DecidableEq

private def mkState (quadInO : Bool) (r : Raw) : Option State :=
  let blocks := r.1.map block
  (unionEdges (blocks ++ (r.2 ++ xEdges).map block)).map fun pairs =>
    ⟨(blocks.map (·.vertices)).toArray, pairs, quadInO⟩

private def states : List State :=
  rawW012.filterMap (mkState false) ++ rawW34.filterMap (mkState false) ++
    (rawOutside false).filterMap (mkState false) ++ (rawOutside true).filterMap (mkState true)

private def disjoint (a b : Nat) : Bool := a &&& b == 0


private inductive Mode where
  | quadW012
  | quadW34
  | quadF3
  | quadO

private def Mode.raw : Mode → List Raw
  | .quadW012 => rawW012
  | .quadW34 => rawW34
  | .quadF3 => rawOutside false
  | .quadO => rawOutside true

private def Mode.quadInO : Mode → Bool
  | .quadO => true
  | _ => false

private theorem generated_state {mode : Mode} {raw : Raw} {state : State}
    (hr : raw ∈ mode.raw) (hstate : mkState mode.quadInO raw = some state) :
    state ∈ states := by
  have h := List.mem_filterMap.mpr ⟨raw, hr, hstate⟩
  cases mode <;> simp [states, Mode.raw, Mode.quadInO] at h ⊢ <;> grind

private theorem mergeEdgeMasks_exists (bs : List Block) (acc : Nat)
    (hdisj : bs.Pairwise fun a b => a.edges &&& b.edges = 0)
    (ha : ∀ b ∈ bs, acc &&& b.edges = 0) :
    ∃ k, bs.foldlM (m := Option) (fun acc b =>
      if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc = some k := by
  induction bs generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a tail ih =>
    have hta := (List.pairwise_cons.mp hdisj).1
    have htail := (List.pairwise_cons.mp hdisj).2
    have hacc : ∀ b ∈ tail, (acc ||| a.edges) &&& b.edges = 0 := by
      intro b hb
      rw [Nat.and_or_distrib_right, ha b (by simp [hb]), hta b hb]
      rfl
    obtain ⟨k, hk⟩ := ih (acc ||| a.edges) htail hacc
    refine ⟨k, ?_⟩
    simpa [List.foldlM_cons, ha a (by simp)] using hk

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

private theorem linear_masks {a b : List Nat}
    (ha : ∀ v ∈ a, v < 12) (hb : ∀ v ∈ b, v < 12)
    (hlinear : ∀ u ∈ a, ∀ v ∈ a, u ∈ b → v ∈ b → u = v) :
    (block a).edges &&& (block b).edges = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hh : ((block a).edges.testBit i && (block b).edges.testBit i) = true
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨ha', hb'⟩ := hh
    obtain ⟨u, hu, v, hv, huv, he⟩ := (edge_test a i).mp ha'
    obtain ⟨w, hw, z, hz, _, hz'⟩ := (edge_test b i).mp hb'
    have hv12 := ha v hv
    have hz12 := hb z hz
    have hu' : u = w := by omega
    have hv' : v = z := by omega
    have hEq := hlinear u hu v hv (hu'.symm ▸ hw) (hv'.symm ▸ hz)
    omega
  · exact Bool.eq_false_iff.mpr hh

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

private theorem block_disjoint_sound {a b : List Nat}
    (h : ((block a).vertices &&& (block b).vertices) = 0) :
    ∀ v ∈ a, v ∉ b := by
  intro v ha hb
  have ha' : (block a).vertices.testBit v = true := by
    simp [block, fold_vertices_test, ha]
  have hb' : (block b).vertices.testBit v = true := by
    simp [block, fold_vertices_test, hb]
  have hh := congrArg (fun z : Nat => z.testBit v) h
  simp [Nat.testBit_and, ha', hb'] at hh

private def eligible (state : State) (bs : List Block) : List Block :=
  bs.filter fun b => disjoint state.forbidden b.edges

private def ordinaryAt (bs : List Block) (v : Nat) : List Block :=
  bs.filter fun b => disjoint b.vertices (1 <<< v)

private def extraClass (bs : List Block) : List Block :=
  bs.filter fun b =>
    let w := b.vertices &&& 7
    disjoint b.vertices 24 && w != 0 && w != 7

private def colorings : List (Array Nat) := [
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 4, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 0, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 1, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 2, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 5, 2, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 5, 3, 4],
  #[0, 1, 1, 2, 2, 2, 3, 3, 2, 0, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 4, 2]
]

private def required (color : Array Nat) : List (Nat × Nat) :=
  (List.range 13).flatMap fun a => (List.range 13).filterMap fun b =>
    if a < b && (getElem! color (a)) == (getElem! color (b)) then some (a, b) else none

private def requirements : List (List (Nat × Nat)) := [
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (11, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 10)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 11)],
  [(0, 1), (0, 2), (0, 8), (1, 2), (1, 8), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 10), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 10), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 11), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 11), (8, 12)],
  [(0, 9), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (10, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 12), (7, 8), (7, 9), (8, 9), (10, 11)]
]

set_option maxRecDepth 4096 in
private theorem requirements_eq : requirements = colorings.map required := by
  decide +kernel

private def fitPairs (vs : Array Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun (i, j) => disjoint (getElem! vs (i)) (getElem! vs (j))

private theorem colorsRange : colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((getElem! c (i)) < 6))) = true := by decide +kernel

private def paint (c : Array Nat) (hc : c ∈ colorings) (i : Fin 13) : Fin 6 :=
  ⟨(getElem! c (i.val)), of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp colorsRange c hc) i.val
      (List.mem_range.mpr i.isLt))⟩

private theorem required_mem {c : Array Nat} {a b : Fin 13}
    (hab : a < b) (hc : (getElem! c (a.val)) = (getElem! c (b.val))) :
    (a.val, b.val) ∈ required c := by
  apply List.mem_flatMap.mpr
  refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
  have hab' : (a.val : Nat) < b.val := hab
  simp [hab', hc]

theorem paint_sound {vs c : Array Nat} (hc : c ∈ colorings)
    (h : fitPairs vs (required c) = true) (a b : Fin 13) (hne : a ≠ b)
    (heq : paint c hc a = paint c hc b) : (getElem! vs (a.val)) &&& (getElem! vs (b.val)) = 0 := by
  have hEq : (getElem! c (a.val)) = (getElem! c (b.val)) := congrArg Fin.val heq
  have hn : a.val ≠ b.val := fun he => hne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hn with hab | hba
  · exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hab hEq))
  · rw [Nat.and_comm]
    exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hba hEq.symm))

private def unpack (word : Nat) : State :=
  { fixed := ((List.range 9).map (fun j => (word >>> (1 + 12 * j)) &&& 4095)).toArray
    forbidden := word >>> 109
    quadInO := word % 2 == 1 }

private def packState (state : State) : Nat :=
  state.fixed.toList.zipIdx.foldl (fun t (vertices, j) => t ||| (vertices <<< (1 + 12 * j)))
    ((state.forbidden <<< 109) ||| (if state.quadInO then 1 else 0))

private def packedStates : Array Nat := #[
  0x1001801c01a01d01781301d61481ac11e9030e001c2320884450910488244,
  0x1001801c01a01d01781441921781ac11f1030e001c2308884460910488244,
  0x1001801c01a01d01781881d617812411e5030e001c23088a0450910488244,
  0x1001801c01a01d01781901461781ac11f1030e001c2308884450920488244,
  0x1001801c01a01d017819017a1441ac11e9030e001c2310884448920490244,
  0x1001801c01a01d017819017a1ac14411e5030e001c2310888444920490248,
  0x1001801c01a01d01781d41321481ac11d9030e001c2310884460920488244,
  0x1001801c01a01d01781d414a1301ac11d9030e001c2308884460920490244,
  0x1001801c01a01d01781d414a1ac13011d5030e001c2304888460920490248,
  0x1001801c01a01d01781d417a12418811cd030e001c2310884460920490248,
  0x1001801c01a01d01781d417a18812411cd030e001c2310888460920490244,
  0x1001801c01a01d01781d418a17812411d5030e001c2308890460920488244,
  0x1001801c01c01701b81281921cc17411f1030e001c25042a0848910488244,
  0x1001801c01c01701b81501ba1cc12411e5030e001c2520290848910488244,
  0x1001801c01c01701b81841ba14817411e9030e001c2504290860910488244,
  0x1001801c01c01701b819012a1cc17411f1030e001c2504290848920488244,
  0x1001801c01c01701b81901ce12817411e9030e001c2504288850920490244,
  0x1001801c01c01701b81901ce17412811e5030e001c2508284850920490248,
  0x1001801c01c01701b81b814a17418411d5030e001c25082a0844920490248,
  0x1001801c01c01701b81b814a18417411d9030e001c25042a0848920490244,
  0x1001801c01c01701b81b81521cc12411d5030e001c25102a0848920488244,
  0x1001801c01c01701b81b818614817411d9030e001c25042a0850920488244,
  0x1001801c01c01701b81b81ce12415011cd030e001c25042a0850920490248,
  0x1001801c01c01701b81b81ce15012411cd030e001c25082a0850920490244
]

private def admissible (state : State) : List (Array Nat) :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.flatMap fun a => os1.flatMap fun b =>
    if disjoint a.edges b.edges then
      let ab := a.edges ||| b.edges
      os2.flatMap fun c =>
        if disjoint ab c.edges then
          let abc := ab ||| c.edges
          extra.filterMap fun d =>
            if disjoint abc d.edges then
              some ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices)
            else none
        else []
    else []

private def checkSuffixes : List (Array Nat) → Nat → Nat → Bool
  | [], n, _ => n == 0
  | x :: xs, n + 1, word =>
    match requirements[word &&& 15]? with
    | some req => fitPairs x req && checkSuffixes xs n (word >>> 4)
    | none => false
  | _ :: _, 0, _ => false

private theorem admissible_mem {state : State} {a b c d : Block}
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices) ∈
      admissible state := by
  unfold admissible
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, ?_⟩
  simp only [hab, if_true]
  apply List.mem_flatMap.mpr
  refine ⟨c, hc, ?_⟩
  simp only [habc, if_true]
  exact List.mem_filterMap.mpr ⟨d, hd, by simp [habcd]⟩

private theorem checked_suffix_color {forms : List (Array Nat)} {xs : Array Nat}
    {count word : Nat} (h : checkSuffixes forms count word = true) (hm : xs ∈ forms) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  induction forms generalizing count word with
  | nil => simp at hm
  | cons x tail ih =>
    cases count with
    | zero => simp [checkSuffixes] at h
    | succ n =>
      simp only [checkSuffixes] at h
      cases he : requirements[word &&& 15]? with
      | none => simp [he] at h
      | some q =>
        rw [he, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | ht
        · have hqm : q ∈ requirements := List.mem_iff_getElem?.mpr ⟨_, he⟩
          rw [requirements_eq] at hqm
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqm
          exact ⟨c, hc, h.1⟩
        · exact ih h.2 ht

private def w012StateIndices : List Nat := List.range' 0 24

private def w012Generated : List State := rawW012.filterMap (mkState false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem w012_table_complete :
    w012Generated.all (fun state => packedStates.toList.contains (packState state)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem w012_roundtrip :
    w012Generated.all (fun state => decide (unpack (packState state) = state)) = true := by
  decide +kernel


end C00NormalizedCertificate
end


section
/- Membership for the W012 layout obtained by normalizing its assigned
pairs, the two matchings, and the order of the first matching. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (positivePartners shifts permutations3 associate Tx rawW012)

namespace C00W012Raw

private def allowed (u w : Fin 5) : Prop := w ≠ 0 ∧ w ≠ u

private instance (u w : Fin 5) : Decidable (allowed u w) := by
  unfold allowed
  infer_instance

private def slots (a b c : Fin 5) : List (List Nat) :=
  [[a.val], [b.val], [c.val]]

private theorem positivePartner : ∀ u : Fin 5, u ≠ 0 → u.val ∈ positivePartners := by
  decide +kernel

private theorem shiftOfNonzero : ∀ k : Fin 3, k ≠ 0 → k.val ∈ shifts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem first_slots :
    ∀ u a b c : Fin 5, u ≠ 0 → allowed u a → allowed u b → allowed u c →
      a < b → b < c → slots a b c = (positivePartners.erase u.val).map List.singleton := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem second_slots :
    ∀ v a b c : Fin 5, v ≠ 0 → allowed v a → allowed v b → allowed v c →
      a ≠ b → a ≠ c → b ≠ c →
      slots a b c ∈ permutations3 ((positivePartners.erase v.val).map List.singleton) := by
  decide +kernel

private def layout (u v a b c d e f : Fin 5) (k : Fin 3) : Raw :=
  (associate (slots a b c) 0 ++ associate (slots d e f) k.val ++
    [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u.val], [0, v.val]])

theorem layout_mem (u v a b c d e f : Fin 5) (k : Fin 3)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hk : k ≠ 0)
    (h1 : allowed u a) (h2 : allowed u b) (h3 : allowed u c)
    (hab : a < b) (hbc : b < c)
    (h4 : allowed v d) (h5 : allowed v e) (h6 : allowed v f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    layout u v a b c d e f k ∈ rawW012 := by
  unfold rawW012
  refine List.mem_flatMap.mpr ⟨u.val, positivePartner u hu, ?_⟩
  refine List.mem_flatMap.mpr ⟨v.val, ?_, ?_⟩
  · apply (List.mem_erase_of_ne ?_).mpr (positivePartner v hv)
    exact fun he => huv (Fin.ext he.symm)
  refine List.mem_flatMap.mpr ⟨k.val, shiftOfNonzero k hk, ?_⟩
  apply List.mem_map.mpr
  refine ⟨slots d e f, second_slots v d e f hv h4 h5 h6 hde hdf hef, ?_⟩
  rw [layout, first_slots u a b c hu h1 h2 h3 hab hbc]

end C00W012Raw
end


section
namespace C00LabelParts

variable {V : Type}

private abbrev Roles := Fin 5 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 1))

private structure Parts (V : Type) where
  W : Fin 5 ↪ V
  Y0 : Fin 3 ↪ V
  Y1 : Fin 3 ↪ V
  x : V
  sepWY0 : ∀ i j, W i ≠ Y0 j
  sepWY1 : ∀ i j, W i ≠ Y1 j
  sepY : ∀ i j, Y0 i ≠ Y1 j
  sepWx : ∀ i, W i ≠ x
  sepY0x : ∀ i, Y0 i ≠ x
  sepY1x : ∀ i, Y1 i ≠ x

private def Parts.point (p : Parts V) : Roles → V
  | .inl i => p.W i
  | .inr (.inl i) => p.Y0 i
  | .inr (.inr (.inl i)) => p.Y1 i
  | .inr (.inr (.inr _)) => p.x

theorem Parts.point_injective (p : Parts V) : Function.Injective p.point := by
  rintro (i | i | i | i) (j | j | j | j) h
  · exact congrArg Sum.inl (p.W.injective h)
  · exact (p.sepWY0 i j h).elim
  · exact (p.sepWY1 i j h).elim
  · exact (p.sepWx i h).elim
  · exact (p.sepWY0 j i h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inl k)) (p.Y0.injective h)
  · exact (p.sepY i j h).elim
  · exact (p.sepY0x i h).elim
  · exact (p.sepWY1 j i h.symm).elim
  · exact (p.sepY j i h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k))) (p.Y1.injective h)
  · exact (p.sepY1x i h).elim
  · exact (p.sepWx j h.symm).elim
  · exact (p.sepY0x j h.symm).elim
  · exact (p.sepY1x j h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subsingleton.elim i j)

private def roleIndex : Roles ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv (m := 3) (n := 1)))).trans
    ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv (m := 3) (n := 4))).trans
      (finSumFinEquiv (m := 5) (n := 7)))

private noncomputable def Parts.pointEquiv [Fintype V] (p : Parts V)
    (h : Fintype.card V = 12) : Roles ≃ V := by
  have hc : Fintype.card Roles = Fintype.card V := by rw [h]; decide
  exact Equiv.ofBijective p.point
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨p.point_injective, hc⟩)

private noncomputable def Parts.label [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    V ≃ Fin 12 :=
  (p.pointEquiv h).symm.trans roleIndex

theorem Parts.label_point [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (r : Roles) : p.label h (p.point r) = roleIndex r := by
  change roleIndex ((p.pointEquiv h).symm ((p.pointEquiv h) r)) = roleIndex r
  rw [Equiv.symm_apply_apply]

private theorem roleIndex_W : ∀ i : Fin 5, (roleIndex (.inl i)).val = i.val := by
  decide +kernel

private theorem roleIndex_Y0 :
    ∀ i : Fin 3, (roleIndex (.inr (.inl i))).val = 5 + i.val := by
  decide +kernel

private theorem roleIndex_Y1 :
    ∀ i : Fin 3, (roleIndex (.inr (.inr (.inl i)))).val = 8 + i.val := by
  decide +kernel

theorem Parts.label_W [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 5) : (p.label h (p.W i)).val = i.val :=
  (congrArg Fin.val (p.label_point h (.inl i))).trans (roleIndex_W i)

theorem Parts.label_Y0 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y0 i)).val = 5 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inl i)))).trans (roleIndex_Y0 i)

theorem Parts.label_Y1 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y1 i)).val = 8 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inl i))))).trans (roleIndex_Y1 i)

theorem Parts.label_x [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    (p.label h p.x).val = 11 :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inr 0))))).trans (by decide +kernel)


open Finset

private noncomputable def keyImage {α β : Type} [Fintype α] [DecidableEq β]
    (key : α → β) : Finset β := univ.image key

private noncomputable def keyEquiv {α β : Type} [Fintype α] [DecidableEq β]
    (key : α ↪ β) : α ≃ ↑(keyImage key) := by
  let k : α → ↑(keyImage key) := fun a => ⟨key a, mem_image.mpr ⟨a, mem_univ a, rfl⟩⟩
  refine Equiv.ofBijective k ⟨fun a b h => key.injective (congrArg Subtype.val h), ?_⟩
  intro b
  obtain ⟨a, _, ha⟩ := mem_image.mp b.2
  exact ⟨a, Subtype.ext ha⟩

private noncomputable def sortedByKey {α β : Type} [Fintype α] [LinearOrder β]
    (key : α ↪ β) : Fin (Fintype.card α) ≃ α := by
  have hc : (keyImage key).card = Fintype.card α := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (keyEquiv key)).symm
  exact ((keyImage key).orderIsoOfFin hc).toEquiv.trans (keyEquiv key).symm

theorem sortedByKey_strict {α β : Type} [Fintype α] [LinearOrder β] (key : α ↪ β) :
    StrictMono (fun i : Fin (Fintype.card α) => key (sortedByKey key i)) := by
  have hc : (keyImage key).card = Fintype.card α := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (keyEquiv key)).symm
  intro i j hij
  change key ((keyEquiv key).symm ((keyImage key).orderIsoOfFin hc i)) <
    key ((keyEquiv key).symm ((keyImage key).orderIsoOfFin hc j))
  have hkey (b : keyImage key) : key ((keyEquiv key).symm b) = b.1 :=
    congrArg Subtype.val ((keyEquiv key).apply_symm_apply b)
  rw [hkey, hkey]
  exact ((keyImage key).orderIsoOfFin hc).strictMono hij

end C00LabelParts
end


section
/- Point labels with the selected W012 vertex at zero. -/

open Finset
open E19H4Absorb7Pd9
open private V B nb remaining from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x Circumstances.M Circumstances.A from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y w0 w1 w2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW ordinaryColor outerW rootedW WbyGroup rootedW_mem Wset_eq Wset_card)

namespace C00W012Labels

private theorem chooseRoot (D : Circumstances) {w : V} (hw : w ∈ W D) :
    ∃ root : Fin 3, ordinaryW D root = w := by
  simp only [W, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem rootedOrdinary (D : Circumstances) (root j : Fin 3) :
    rootedW D root (Fin.castAdd 2 j) = ordinaryW D (Equiv.swap 0 root j) := by
  let e := finSumFinEquiv (m := 3) (n := 2)
  have he : e.symm (Fin.castAdd 2 j) = .inl j := e.symm_apply_eq.mpr rfl
  change WbyGroup D ((Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _))
    (e.symm (Fin.castAdd 2 j))) = _
  rw [he]
  rfl

private theorem rootedZero (D : Circumstances) (root : Fin 3) :
    rootedW D root 0 = ordinaryW D root := by
  change rootedW D root (Fin.castAdd 2 (0 : Fin 3)) = ordinaryW D root
  rw [rootedOrdinary, Equiv.swap_apply_left]

private theorem rootedOuter (D : Circumstances) (root : Fin 3) (j : Fin 2) :
    rootedW D root (Fin.natAdd 3 j) = outerW D j := by
  let e := finSumFinEquiv (m := 3) (n := 2)
  have he : e.symm (Fin.natAdd 3 j) = .inr j := e.symm_apply_eq.mpr rfl
  change WbyGroup D ((Equiv.sumCongr (Equiv.swap 0 root) (Equiv.refl _))
    (e.symm (Fin.natAdd 3 j))) = _
  rw [he]
  rfl

private noncomputable def rootedWEquiv (D : Circumstances) (root : Fin 3) :
    Fin 5 ≃ ↥(W D ∪ W34 D) := by
  let f : Fin 5 → ↥(W D ∪ W34 D) := fun i => ⟨rootedW D root i, rootedW_mem D root i⟩
  have hinj : Function.Injective f := fun _ _ h =>
    (rootedW D root).injective (congrArg Subtype.val h)
  have hC : Fintype.card (Fin 5) = Fintype.card ↥(W D ∪ W34 D) := by
    rw [Fintype.card_fin, Fintype.card_coe, Wset_card D]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hC⟩)

private lemma y_not_x (D : Circumstances) {v : V} (hv : v ∈ Y D) : v ≠ Circumstances.x D := by
  intro he
  have hx : Circumstances.x D ∈ Y D := he ▸ hv
  exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl

private def frameParts (D : Circumstances) (root : Fin 3) {L R : B}
    (eL : Fin 3 ≃ ↥L) (eR : Fin 3 ≃ ↥R) (hL : L ⊆ Y D) (hR : R ⊆ Y D)
    (hLR : Disjoint L R) : C00LabelParts.Parts V := by
  have hWsep (i : Fin 5) : rootedW D root i ∉ insert (Circumstances.x D) (Y D) := by
    have hw := rootedW_mem D root i
    rw [Wset_eq D] at hw
    exact (mem_sdiff.mp hw).2
  refine ⟨rootedW D root,
    ⟨fun i => (eL i).1, fun _ _ he => eL.injective (Subtype.ext he)⟩,
    ⟨fun i => (eR i).1, fun _ _ he => eR.injective (Subtype.ext he)⟩,
    Circumstances.x D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j he => hWsep i (mem_insert_of_mem (he.symm ▸ hL (eL j).2))
  · exact fun i j he => hWsep i (mem_insert_of_mem (he.symm ▸ hR (eR j).2))
  · intro i j he
    change (eL i).1 = (eR j).1 at he
    exact disjoint_left.mp hLR (eL i).2 (he.symm ▸ (eR j).2)
  · exact fun i he => hWsep i (mem_insert.mpr (Or.inl he))
  · exact fun i => y_not_x D (hL (eL i).2)
  · exact fun i => y_not_x D (hR (eR i).2)

end C00W012Labels
end


section
/- Index the W point of each triple by the fixed five-point labeling.
The first free color uses these indices in increasing order. -/

open Finset
open private V B I cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (rootedW ordinaryW)
open C00W012Labels (rootedWEquiv rootedZero)

namespace C00W012SlotOrder

private noncomputable def pointIndex (D : Circumstances) (root : Fin 3) (v : V)
    (hv : v ∈ W D ∪ W34 D) : Fin 5 :=
  (rootedWEquiv D root).symm ⟨v, hv⟩

theorem pointIndex_to_point (D : Circumstances) (root : Fin 3) (v : V)
    (hv : v ∈ W D ∪ W34 D) : rootedW D root (pointIndex D root v hv) = v := by
  change ((rootedWEquiv D root) ((rootedWEquiv D root).symm ⟨v, hv⟩)).1 = v
  rw [Equiv.apply_symm_apply]

theorem pointIndex_ne_zero (D : Circumstances) (root : Fin 3) {v : V}
    (hv : v ∈ W D ∪ W34 D) (hne : v ≠ ordinaryW D root) :
    pointIndex D root v hv ≠ 0 := by
  intro h0
  have hp := pointIndex_to_point D root v hv
  rw [h0, rootedZero] at hp
  exact hne hp.symm

private def include_slot (D : Circumstances) (p : B) :
    ↥((W D ∪ W34 D) \ p) ↪ ↥(W D ∪ W34 D) :=
  ⟨fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩, fun a b h =>
    Subtype.ext (congrArg (fun v : ↥(W D ∪ W34 D) => v.1) h)⟩

private noncomputable def slotIndex (D : Circumstances) (root : Fin 3) {g : I} {p : B}
    (e : ↥(cblk (Circumstances.c D) g) ≃ ↥((W D ∪ W34 D) \ p)) :
    ↥(cblk (Circumstances.c D) g) ↪ Fin 5 :=
  e.toEmbedding.trans ((include_slot D p).trans (rootedWEquiv D root).symm.toEmbedding)

theorem slotIndex_to_point (D : Circumstances) (root : Fin 3) {g : I} {p : B}
    (e : ↥(cblk (Circumstances.c D) g) ≃ ↥((W D ∪ W34 D) \ p))
    (T : ↥(cblk (Circumstances.c D) g)) :
    rootedW D root (slotIndex D root e T) = (e T).1 :=
  pointIndex_to_point D root (e T).1 (mem_sdiff.mp (e T).2).1

theorem slotIndex_avoids_pair (D : Circumstances) (root : Fin 3) {g : I} {p : B}
    (e : ↥(cblk (Circumstances.c D) g) ≃ ↥((W D ∪ W34 D) \ p))
    (T : ↥(cblk (Circumstances.c D) g)) {i : Fin 5} (hi : rootedW D root i ∈ p) :
    slotIndex D root e T ≠ i := by
  intro he
  have hp := slotIndex_to_point D root e T
  rw [he] at hp
  exact (mem_sdiff.mp (e T).2).2 (hp ▸ hi)

private noncomputable def sortedThree {α : Type} [Fintype α] (e : α ↪ Fin 5)
    (h : Fintype.card α = 3) : Fin 3 ≃ α :=
  (finCongr h.symm).trans (C00LabelParts.sortedByKey e)

theorem sortedThree_strict {α : Type} [Fintype α] (e : α ↪ Fin 5)
    (h : Fintype.card α = 3) : StrictMono (fun i => e (sortedThree e h i)) := by
  intro i j hij
  exact C00LabelParts.sortedByKey_strict e
    (show (finCongr h.symm) i < (finCongr h.symm) j from hij)

end C00W012SlotOrder
end


section
/- Extract the first six rows of the normalized W012 layout from the
two free colors, their two halves of Y, and their assigned pairs. -/

open Finset C00NormalizedCertificate C00W012Matching C00W012SlotOrder
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW rootedW ordinaryW_mem otherBlock_is_triple pairsInColor)
open C00W012Labels (frameParts rootedZero)
open C00NormalizedCertificate (rawW012)

namespace C00W012FreeLayout

private structure Layout (D : Circumstances) (root : Fin 3) (g j : I) (L R : B) where
  matching : IndexedMatchings D g j L R
  points : C00LabelParts.Parts V
  points_W : points.W = rootedW D root
  points_x : points.x = Circumstances.x D
  points_L : ∀ i, points.Y0 i = (matching.left i).1
  points_R : ∀ i, points.Y1 i = (matching.right i).1
  partnerG : Fin 5
  partnerJ : Fin 5
  slotsG : Fin 3 → Fin 5
  slotsJ : Fin 3 → Fin 5
  first_pair : (({points.W 0, points.W partnerG} : B), g) ∈ Circumstances.A D
  second_pair : (({points.W 0, points.W partnerJ} : B), j) ∈ Circumstances.A D
  first_triples : ∀ i, (matching.first i).1.1 = {points.W (slotsG i), points.Y0 i, points.Y1 i}
  second_triples : ∀ i, (matching.second i).1.1 =
    {points.W (slotsJ i), points.Y0 i, points.Y1 (i + matching.shift)}
  raw_mem : C00W012Raw.layout partnerG partnerJ (slotsG 0) (slotsG 1) (slotsG 2)
    (slotsJ 0) (slotsJ 1) (slotsJ 2) matching.shift ∈ rawW012

private theorem eq_triple_of_points (p : C00LabelParts.Parts V) (s : B) (hc : s.card = 3)
    (w : Fin 5) (a b : Fin 3) (hw : p.W w ∈ s) (ha : p.Y0 a ∈ s) (hb : p.Y1 b ∈ s) :
    s = {p.W w, p.Y0 a, p.Y1 b} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset hw (insert_subset ha (singleton_subset_iff.mpr hb)))
  rw [hc]
  simp [p.sepWY0 w a, p.sepWY1 w b, p.sepY a b]


end C00W012FreeLayout
end


section
/- Identify the two blocks of the two-block free color and put their
quad point in the zero position of the W012 layout. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c oneQuadThirteen finalSubcases
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW rootedW Wset_eq)
open C00W012Labels (chooseRoot rootedZero)

namespace C00W012Quad

private structure QuadLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) where
  root : Fin 3
  firstColor : I
  secondColor : I
  first_free : firstColor ∈ F D
  second_free : secondColor ∈ F D
  colors_ne : firstColor ≠ secondColor
  quad_ne_first : Circumstances.c D Q ≠ firstColor
  quad_ne_second : Circumstances.c D Q ≠ secondColor
  L : B
  R : B
  L_in_Y : L ⊆ Y D
  R_in_Y : R ⊆ Y D
  other : ↑(Triples (Circumstances.M D))
  other_ne : other ≠ Q
  other_color : Circumstances.c D other = Circumstances.c D Q
  free : C00W012FreeLayout.Layout D root firstColor secondColor L R
  quad_points : Q.1 = insert (free.points.W 0) L
  other_points : other.1 = R


end C00W012Quad
end


section
/- The low-residual case cannot put all three extra distinguished
points in Y: a two-block free color covers Y and meets each extra
block in at most one point per block. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.hWeq SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12
  SubA2Frame.hi13 SubA2Frame.hi23 suba2_sum_I_split suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.core Circumstances.frame Circumstances.nonemptyColors Circumstances.valid Circumstances.residualSix
  Circumstances.A oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F O i0 i1 i2 i3 w0 w1 w2 wCount yCount use0 low
  coverageSize_of_two freeColorLower yLargeCover not_two_free_classes from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (proper_disjoint pairsInColor freeClassFull freeColorUsage classUpper Wset_eq)

namespace C00H3LowNoW

set_option maxHeartbeats 800000 in
private theorem two_block_free (D : Circumstances) (hc : colorSize D = 2)
    (hcounts : oneQuadThirteen D) (hlow : low D) (hwy : wCount D + yCount D = 3) :
    ∃ f ∈ F D, csz (Circumstances.c D) f = 2 := by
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
  exact hex


set_option maxHeartbeats 800000 in
theorem no_low_no_W (D : Circumstances) (hc : colorSize D = 2)
    (hcounts : oneQuadThirteen D) (hlow : low D) (hwy : wCount D + yCount D = 3)
    (hw : wCount D = 0) : False := by
  obtain ⟨B0, hne, hBc, hmin, hmax, hcover⟩ := coverageSize_of_two D hc
  have hB3 : B0.1.card = 3 := by omega
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  have hdisj := proper_disjoint D
    (show Tx ∈ cblk (Circumstances.c D) (i3 D) from
      mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc (Circumstances.labels D)⟩)
    (show B0 ∈ cblk (Circumstances.c D) (i3 D) from mem_filter.mpr ⟨mem_attach _ _, hBc⟩)
    hne.symm
  have hBsub : B0.1 ⊆ Y D := by
    intro v hv
    by_contra hy
    have hTxv : v ∉ Tx.1 := fun he => disjoint_left.mp hdisj he hv
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)] at hTxv
    have hx : v ≠ Circumstances.x D := fun he => hTxv (mem_insert.mpr (Or.inl he))
    have hvW : v ∈ univ \ insert (Circumstances.x D) (Y D) :=
      mem_sdiff.mpr ⟨mem_univ _, by simp [hx, hy]⟩
    rw [SubA2Frame.hWeq (Circumstances.labels D)] at hvW
    have hvW' : v ∈ W D := by
      simp only [W, mem_insert, mem_singleton] at hvW hTxv ⊢
      tauto
    have hu : use0 D v := mem_union_left _ (mem_tc.mpr ⟨B0, hv, hBc⟩)
    have hh : v ∈ (W D).filter (use0 D) := mem_filter.mpr ⟨hvW', hu⟩
    have he : ((W D).filter (use0 D)).card = 0 := hw
    rw [card_eq_zero.mp he] at hh
    exact notMem_empty _ hh
  obtain ⟨f, hf, hf2⟩ := two_block_free D hc hcounts hlow hwy
  obtain ⟨P, R, _, hPR⟩ := card_eq_two.mp hf2
  have hYsub : Y D ⊆ P.1 ∪ R.1 := by
    intro v hv
    obtain ⟨T, hT, hvT⟩ := yLargeCover D hlow hwy hf hv
    rw [hPR, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact mem_union_left _ hvT
    · exact mem_union_right _ hvT
  have hbsub' : B0.1 ⊆ (B0.1 ∩ P.1) ∪ (B0.1 ∩ R.1) := by
    intro v hv
    rcases mem_union.mp (hYsub (hBsub hv)) with hvP | hvR
    · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvP⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvR⟩)
  have hFne : f ≠ i3 D := fun he => (mem_sdiff.mp hf).2 (mem_insert.mpr (Or.inl he))
  have hBound (T : ↑(Triples (Circumstances.M D))) (hT : T ∈ cblk (Circumstances.c D) f) :
      (B0.1 ∩ T.1).card ≤ 1 := by
    have hTc : Circumstances.c D T = f := (mem_filter.mp hT).2
    have hne : B0.1 ≠ T.1 := fun he => hFne (hTc.symm.trans ((Subtype.ext he : B0 = T) ▸ hBc))
    exact QuadFrame.linear (Circumstances.frame D) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp B0.2).1) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) hne
  have hP := hBound P (by rw [hPR]; simp)
  have hR := hBound R (by rw [hPR]; simp)
  have hle := (card_le_card hbsub').trans (card_union_le _ _)
  omega


set_option maxHeartbeats 800000 in
/- Low residual degrees and exactly three additional covered points
force thirteen large blocks, with exactly one quad. -/
theorem low_three_forces_one_quad_thirteen (D : Circumstances) (hc : colorSize D = 2)
    (hlow : low D) (hwy : wCount D + yCount D = 3) : oneQuadThirteen D := by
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
  let n := (Triples (Circumstances.M D)).card
  let q := ((Triples (Circumstances.M D)).filter (fun b => b.card = 4)).card
  have hsum : ∑ i : I, csz (Circumstances.c D) i = n := by
    simpa only [csz, cblk, card_attach, n] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hFset : F D = (univ \ {i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    ext i
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
      or_comm, or_left_comm]
  have hsp : n = (∑ i ∈ F D, csz (Circumstances.c D) i) +
      (∑ i ∈ O D, csz (Circumstances.c D) i) + 2 := by
    rw [hFset, ← hsum, ← show csz (Circumstances.c D) (i3 D) = 2 from hc]
    exact suba2_sum_I_split (Circumstances.labels D) (csz (Circumstances.c D))
  have hOlo : 3 ≤ ∑ i ∈ O D, csz (Circumstances.c D) i := by
    calc
      3 = ∑ _i ∈ O D, 1 := by rw [sum_const, smul_eq_mul, mul_one, hO]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have hFlo : 8 ≤ ∑ i ∈ F D, csz (Circumstances.c D) i := by
    by_cases hex : ∃ f ∈ F D, csz (Circumstances.c D) f = 2
    · obtain ⟨f, hf, hf2⟩ := hex
      let S := (F D).erase f
      have hS : S.card = 2 := by simp [S, hf, hF]
      have hl (g) (hg : g ∈ S) : 3 ≤ csz (Circumstances.c D) g := by
        obtain ⟨hgf, hgF⟩ := mem_erase.mp hg
        have hgl := hlo g hgF
        by_contra hne
        exact not_two_free_classes D hlow hwy hf hgF hgf.symm hf2 (by omega)
      have hsumS : 6 ≤ ∑ i ∈ S, csz (Circumstances.c D) i := by
        calc
          6 = ∑ _i ∈ S, 3 := by rw [sum_const, smul_eq_mul, hS]
          _ ≤ _ := sum_le_sum hl
      rw [← add_sum_erase (F D) _ hf, hf2]
      exact Nat.add_le_add_left hsumS 2
    · have h9 : 9 ≤ ∑ i ∈ F D, csz (Circumstances.c D) i := by
        calc
          9 = ∑ _i ∈ F D, 3 := by rw [sum_const, smul_eq_mul, hF]
          _ ≤ _ := sum_le_sum fun i hi => by
            have h2 := hlo i hi
            have hne : csz (Circumstances.c D) i ≠ 2 := fun he => hex ⟨i, hi, he⟩
            omega
      omega
  obtain ⟨h13, hbudget, hzero⟩ := suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)
  change n ≤ 13 at h13
  change 2 * n + 3 * q ≤ 30 at hbudget
  change q = 0 → n ≤ 12 at hzero
  have hn : n = 13 := by omega
  have hq : q = 1 := by
    by_cases hz : q = 0
    · have := hzero hz
      omega
    · omega
  exact ⟨hq, hn⟩


set_option maxHeartbeats 800000 in
theorem full_ordinary_block (D : Circumstances) (hc : colorSize D = 2)
    (hwy : wCount D + yCount D = 3) (hy : yCount D = 0) :
    ∃ T : ↑(Triples (Circumstances.M D)), T ≠ SubA2Frame.Tx (Circumstances.labels D) ∧
      Circumstances.c D T = i3 D ∧ T.1 = W D := by
  obtain ⟨B0, hne, hBc, hmin, hmax, hcount⟩ := coverageSize_of_two D hc
  have hB3 : B0.1.card = 3 := by omega
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  have hdisj := proper_disjoint D
    (show Tx ∈ cblk (Circumstances.c D) (i3 D) from
      mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc (Circumstances.labels D)⟩)
    (show B0 ∈ cblk (Circumstances.c D) (i3 D) from mem_filter.mpr ⟨mem_attach _ _, hBc⟩)
    hne.symm
  have hsub : B0.1 ⊆ W D := by
    intro v hv
    have hvUse : use0 D v := mem_union_left _ (mem_tc.mpr ⟨B0, hv, hBc⟩)
    have hvY : v ∉ Y D := by
      intro hY
      have he : ((Y D).filter (use0 D)).card = 0 := hy
      have hvY' : v ∈ (Y D).filter (use0 D) := mem_filter.mpr ⟨hY, hvUse⟩
      rw [card_eq_zero.mp he] at hvY'
      exact notMem_empty _ hvY'
    have hTx : v ∉ Tx.1 := fun he => disjoint_left.mp hdisj he hv
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)] at hTx
    have hvx : v ≠ Circumstances.x D := fun he => hTx (mem_insert.mpr (Or.inl he))
    have hvW : v ∈ univ \ insert (Circumstances.x D) (Y D) :=
      mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
    rw [SubA2Frame.hWeq (Circumstances.labels D)] at hvW
    simp only [W, mem_insert, mem_singleton] at hvW hTx ⊢
    tauto
  have hW3 : (W D).card = 3 := by
    let L := Circumstances.labels D
    have h01 := SubA2Frame.hw01 L
    have h02 := SubA2Frame.hw02 L
    have h12 := SubA2Frame.hw12 L
    simp [W, w0, w1, w2, L, h01, h02, h12]
  exact ⟨B0, hne, hBc, eq_of_subset_of_card_le hsub (by rw [hW3, hB3])⟩

set_option maxHeartbeats 800000 in
theorem full_ordinary_forces_free_intersection (D : Circumstances) (hc : colorSize D = 2)
    (hwy : wCount D + yCount D = 3) (hy : yCount D = 0) {f : I} (hf : f ∈ F D)
    (hf2 : 2 ≤ csz (Circumstances.c D) f)
    (hNoW : ∀ T ∈ cblk (Circumstances.c D) f, Disjoint T.1 (W D)) : False := by
  obtain ⟨B0, _, _, hBW⟩ := full_ordinary_block D hc hwy hy
  let P := pairsInColor D f
  have hcov : W D ⊆ P.biUnion (fun p => p.1 ∩ W D) := by
    intro v hv
    have huse := (mem_filter.mp (freeClassFull D hf (mem_union_left _ hv))).2
    rcases mem_union.mp huse with hT | hp
    · obtain ⟨T, hvT, hTc⟩ := mem_tc.mp hT
      exact (disjoint_left.mp (hNoW T (mem_filter.mpr ⟨mem_attach _ _, hTc⟩)) hvT hv).elim
    · obtain ⟨p, hpA, hvp, hpc⟩ := mem_pc.mp hp
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpc⟩, mem_inter.mpr ⟨hvp, hv⟩⟩
  have hple (p : B × I) (hp : p ∈ P) : (p.1 ∩ W D).card ≤ 1 := by
    have hPair := ((Circumstances.valid D).1 _ (mem_filter.mp hp).1).1
    have h2 := pair2 hPair
    by_contra hpos
    have hEq : p.1 ∩ W D = p.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hSub : p.1 ⊆ B0.1 := hBW.symm ▸ inter_eq_left.mp hEq
    have hne : p.1 ≠ B0.1 := by
      intro he
      have hmin := (mem_filter.mp B0.2).2
      rw [he] at h2
      omega
    have hLin := QuadFrame.linear (Circumstances.frame D) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp hPair).1) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp B0.2).1) hne
    rw [inter_eq_left.mpr hSub, h2] at hLin
    omega
  have hW3 : (W D).card = 3 := by
    let L := Circumstances.labels D
    have h01 := SubA2Frame.hw01 L
    have h02 := SubA2Frame.hw02 L
    have h12 := SubA2Frame.hw12 L
    simp [W, w0, w1, w2, L, h01, h02, h12]
  have h3P : 3 ≤ P.card := by
    calc
      3 = (W D).card := hW3.symm
      _ ≤ _ := card_le_card hcov
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _p ∈ P, 1 := sum_le_sum hple
      _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  have hmass := freeColorUsage D hf
  change _ + _ + 2 * P.card ≤ 11 at hmass
  omega

set_option maxHeartbeats 1000000 in
theorem low_full_ordinary_quad_location (D : Circumstances) (hc : colorSize D = 2)
    (hcounts : oneQuadThirteen D) (hlow : low D) (hwy : wCount D + yCount D = 3)
    (hy : yCount D = 0) :
    ∃ Q : ↑(Triples (Circumstances.M D)), Q.1.card = 4 ∧
      Circumstances.c D Q ∈ F D ∧ csz (Circumstances.c D) (Circumstances.c D Q) = 2 ∧
      ∃ w ∈ W D, w ∈ Q.1 := by
  obtain ⟨f, hf, hf2⟩ := two_block_free D hc hcounts hlow hwy
  have h01 : i0 D ≠ i1 D := SubA2Frame.hi01 (Circumstances.labels D)
  have h02 : i0 D ≠ i2 D := SubA2Frame.hi02 (Circumstances.labels D)
  have h12 : i1 D ≠ i2 D := SubA2Frame.hi12 (Circumstances.labels D)
  have h30 : i3 D ≠ i0 D := (SubA2Frame.hi03 (Circumstances.labels D)).symm
  have h31 : i3 D ≠ i1 D := (SubA2Frame.hi13 (Circumstances.labels D)).symm
  have h32 : i3 D ≠ i2 D := (SubA2Frame.hi23 (Circumstances.labels D)).symm
  have hF : (F D).card = 3 := by
    have h4 : ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4 := by
      simp [h01, h02, h12, h30, h31, h32]
    change (univ \ {i3 D, i0 D, i1 D, i2 D} : Finset I).card = 3
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  have hpos : 0 < ((F D).erase f).card := by rw [card_erase_of_mem hf, hF]; decide
  obtain ⟨g, hg⟩ := card_pos.mp hpos
  obtain ⟨hgf, hgF⟩ := mem_erase.mp hg
  have hg3 : csz (Circumstances.c D) g ≤ 3 :=
    classUpper D (fun he => (mem_sdiff.mp hgF).2 (mem_insert.mpr (Or.inl he)))
  have hTmax (T : ↑(Triples (Circumstances.M D))) (hT : T ∈ cblk (Circumstances.c D) f) :
      (T.1 ∩ Y D).card ≤ 3 := by
    let C := cblk (Circumstances.c D) g
    have hsub : T.1 ∩ Y D ⊆ C.biUnion (fun U => T.1 ∩ U.1) := by
      intro v hv
      obtain ⟨U, hU, hvU⟩ := yLargeCover D hlow hwy hgF (mem_inter.mp hv).2
      exact mem_biUnion.mpr ⟨U, hU, mem_inter.mpr ⟨(mem_inter.mp hv).1, hvU⟩⟩
    have hcap (U : ↑(Triples (Circumstances.M D))) (hU : U ∈ C) :
        (T.1 ∩ U.1).card ≤ 1 := by
      have hTc : Circumstances.c D T = f := (mem_filter.mp hT).2
      have hUc : Circumstances.c D U = g := (mem_filter.mp hU).2
      have hn : T.1 ≠ U.1 := fun he => hgf (hUc.symm.trans ((Subtype.ext he : T = U) ▸ hTc))
      exact QuadFrame.linear (Circumstances.frame D) _
        (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) _
        (QuadCore.subset (Circumstances.core D) (mem_filter.mp U.2).1) hn
    calc
      _ ≤ (C.biUnion _).card := card_le_card hsub
      _ ≤ ∑ U ∈ C, (T.1 ∩ U.1).card := card_biUnion_le
      _ ≤ ∑ _U ∈ C, 1 := sum_le_sum hcap
      _ = C.card := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 := hg3
  obtain ⟨P, U, _, hset⟩ := card_eq_two.mp hf2
  have hP : P ∈ cblk (Circumstances.c D) f := by rw [hset]; simp
  have hU : U ∈ cblk (Circumstances.c D) f := by rw [hset]; simp
  have hsub : Y D ⊆ (P.1 ∩ Y D) ∪ (U.1 ∩ Y D) := by
    intro v hv
    obtain ⟨T, hT, hvT⟩ := yLargeCover D hlow hwy hf hv
    rw [hset, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨hvT, hv⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hvT, hv⟩)
  have hY6 : (Y D).card = 6 :=
    (nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) _).trans (Circumstances.residualSix D)
  have hsum := (card_le_card hsub).trans (card_union_le _ _)
  have hP3 := hTmax P hP
  have hU3 := hTmax U hU
  have heach (T) (hT : T ∈ cblk (Circumstances.c D) f) : (T.1 ∩ Y D).card = 3 := by
    rw [hset, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl <;> omega
  have hex : ∃ Q ∈ cblk (Circumstances.c D) f, (Q.1 ∩ W D).Nonempty := by
    by_contra hn
    apply full_ordinary_forces_free_intersection D hc hwy hy hf hf2.ge
    intro Q hQ
    rw [disjoint_iff_inter_eq_empty]
    apply not_nonempty_iff_eq_empty.mp
    exact fun hh => hn ⟨Q, hQ, hh⟩
  obtain ⟨Q, hQ, w, hw⟩ := hex
  have hwW := (mem_inter.mp hw).2
  have hwY : w ∉ Y D := by
    have hv : w ∈ W D ∪ W34 D := mem_union_left _ hwW
    rw [Wset_eq D] at hv
    exact fun he => (mem_sdiff.mp hv).2 (mem_insert_of_mem he)
  have hmin := card_le_card (insert_subset (mem_inter.mp hw).1
    (show Q.1 ∩ Y D ⊆ Q.1 from inter_subset_left))
  rw [card_insert_of_notMem (fun he => hwY (mem_inter.mp he).2), heach Q hQ] at hmin
  have hmax := QuadFrame.maxSize (Circumstances.frame D) Q.1
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp Q.2).1)
  have hQc := (mem_filter.mp hQ).2
  exact ⟨Q, by omega, hQc.symm ▸ hf, hQc.symm ▸ hf2, w, hwW, (mem_inter.mp hw).1⟩

end C00H3LowNoW
end


section
/- Large-block shapes of the three free color classes in C00 H4. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9

open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Triples Pairs csz cblk remaining nb used pd td ac rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq SubA2Frame.hx_not
  suba2_used_x suba2_full_W012 suba2_full_Y suba2_color_used_card suba2_color_cover_card
  suba2_pair_deg_ge_14 suba2_sum_V_split suba2_sum_I_split suba2_f_pair_rdeg_ge5 suba2_swap_add_r5
  suba2_edge_cov uFOf SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.minimal Circumstances.coverage
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge Circumstances.nonemptyColors
  colorSize oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

open private F O Y W W34 w0 w1 w2 wCount yCount use0 i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open private low noFPairY yLargeCover freeColorLower not_two_free_classes from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (proper_disjoint freeClassFull pairsInColor otherBlock_is_triple halfEquiv halfMap_mem Wset_eq Wset_card oneW_of_free_triple)

namespace C00H3FullGeometry

private def Geometry (D : Circumstances) : Prop :=
  low D ∧ wCount D + yCount D = 3 ∧ ((F D).filter fun g => csz (Circumstances.c D) g = 3).card = 2

set_option maxHeartbeats 800000 in
theorem of_low (D : Circumstances) (hc : colorSize D = 2) (hcounts : oneQuadThirteen D)
    (hlow : low D) (hwy : wCount D + yCount D = 3) : Geometry D := by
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
  have hthree : ((F D).filter fun i => csz (Circumstances.c D) i = 3) = S := by
    ext g
    constructor
    · intro hg
      have hge := (mem_filter.mp hg).2
      exact mem_erase.mpr ⟨fun he => by rw [he, hf2] at hge; omega, (mem_filter.mp hg).1⟩
    · intro hg
      exact mem_filter.mpr ⟨(mem_erase.mp hg).2, hforce g hg⟩
  exact ⟨hlow, hwy, by rw [hthree]; exact hS⟩

private theorem free_three_classes (D : Circumstances) (h : Geometry D) :
    ∃ g ∈ F D, ∃ j ∈ F D, g ≠ j ∧
      csz (Circumstances.c D) g = 3 ∧ csz (Circumstances.c D) j = 3 := by
  let S := (F D).filter fun t => csz (Circumstances.c D) t = 3
  have hS : S.card = 2 := h.2.2
  obtain ⟨g, j, hgj, hset⟩ := card_eq_two.mp hS
  have hg : g ∈ S := by rw [hset]; simp
  have hj : j ∈ S := by rw [hset]; simp
  exact ⟨g, (mem_filter.mp hg).1, j, (mem_filter.mp hj).1, hgj,
    (mem_filter.mp hg).2, (mem_filter.mp hj).2⟩

private theorem row_Y_bound (D : Circumstances) (h : Geometry D)
    (T : ↑(Triples (Circumstances.M D))) : (T.1 ∩ Y D).card ≤ 3 := by
  obtain ⟨g, hg, j, hj, hgj, hg3, hj3⟩ := free_three_classes D h
  have hex : ∃ f ∈ F D, Circumstances.c D T ≠ f ∧ csz (Circumstances.c D) f = 3 := by
    by_cases he : Circumstances.c D T = g
    · exact ⟨j, hj, fun hn => hgj (he.symm.trans hn), hj3⟩
    · exact ⟨g, hg, he, hg3⟩
  obtain ⟨f, hf, hTf, hf3⟩ := hex
  let C := cblk (Circumstances.c D) f
  have hsub : T.1 ∩ Y D ⊆ C.biUnion (fun U => T.1 ∩ U.1) := by
    intro v hv
    obtain ⟨U, hU, hvU⟩ := yLargeCover D h.1 h.2.1 hf (mem_inter.mp hv).2
    exact mem_biUnion.mpr ⟨U, hU, mem_inter.mpr ⟨(mem_inter.mp hv).1, hvU⟩⟩
  have hcap (U : ↑(Triples (Circumstances.M D))) (hU : U ∈ C) : (T.1 ∩ U.1).card ≤ 1 := by
    have hn : T.1 ≠ U.1 := fun he => hTf ((Subtype.ext he : T = U).symm ▸ (mem_filter.mp hU).2)
    exact QuadFrame.linear (Circumstances.frame D) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp U.2).1) hn
  calc
    _ ≤ (C.biUnion _).card := card_le_card hsub
    _ ≤ ∑ U ∈ C, (T.1 ∩ U.1).card := card_biUnion_le
    _ ≤ ∑ _U ∈ C, 1 := sum_le_sum hcap
    _ = 3 := by rw [sum_const, smul_eq_mul, mul_one]; exact hf3

private lemma sameClass_Y_split (D : Circumstances) (h : Geometry D) {f : I} (hf : f ∈ F D)
    {P Q : ↑(Triples (Circumstances.M D))} (hPQ : P ≠ Q)
    (hclass : cblk (Circumstances.c D) f = {P, Q}) :
    (P.1 ∩ Y D).card = 3 ∧ (Q.1 ∩ Y D).card = 3 ∧
      Y D = (P.1 ∩ Y D) ∪ (Q.1 ∩ Y D) ∧ Disjoint (P.1 ∩ Y D) (Q.1 ∩ Y D) := by
  have hdPQ := proper_disjoint D
    (show P ∈ cblk (Circumstances.c D) f by rw [hclass]; simp)
    (show Q ∈ cblk (Circumstances.c D) f by rw [hclass]; simp) hPQ
  have hd : Disjoint (P.1 ∩ Y D) (Q.1 ∩ Y D) :=
    hdPQ.mono inter_subset_left inter_subset_left
  have hY : Y D = (P.1 ∩ Y D) ∪ (Q.1 ∩ Y D) := by
    ext v
    constructor
    · intro hv
      obtain ⟨T, hT, hvT⟩ := yLargeCover D h.1 h.2.1 hf hv
      rw [hclass, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact mem_union_left _ (mem_inter.mpr ⟨hvT, hv⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hvT, hv⟩)
    · intro hv
      exact (mem_union.mp hv).elim (fun hv => (mem_inter.mp hv).2)
        (fun hv => (mem_inter.mp hv).2)
  have hcard : (Y D).card = 6 :=
    (nb_card (fun _ he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  rw [hY, card_union_of_disjoint hd] at hcard
  have hmax := row_Y_bound D h
  exact ⟨by have := hmax P; have := hmax Q; omega,
    by have := hmax P; have := hmax Q; omega, hY, hd⟩

private lemma oneFromEachHalf (D : Circumstances) (h : Geometry D) {f g : I}
    (hf : f ∈ F D) (hg : g ∈ F D) (hfg : f ≠ g) (h3 : csz (Circumstances.c D) g = 3)
    {P Q : ↑(Triples (Circumstances.M D))} (hPQ : P ≠ Q)
    (hclass : cblk (Circumstances.c D) f = {P, Q}) :
    ∀ T ∈ cblk (Circumstances.c D) g,
      (T.1 ∩ (P.1 ∩ Y D)).card = 1 ∧ (T.1 ∩ (Q.1 ∩ Y D)).card = 1 := by
  have hs := sameClass_Y_split D h hf hPQ hclass
  have each (U : ↑(Triples (Circumstances.M D))) (hU : U ∈ cblk (Circumstances.c D) f)
      (hc : (U.1 ∩ Y D).card = 3) :
      ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ (U.1 ∩ Y D)).card = 1 := by
    let C := cblk (Circumstances.c D) g
    let Z := U.1 ∩ Y D
    have hle (T) (ht : T ∈ C) : (T.1 ∩ Z).card ≤ 1 := by
      have hTU : T.1 ≠ U.1 := by
        intro he
        apply hfg
        have ht' : T = U := Subtype.ext he
        exact (mem_filter.mp hU).2.symm.trans (ht' ▸ (mem_filter.mp ht).2)
      have hm (T : ↑(Triples (Circumstances.M D))) :=
        QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
      exact (card_le_card (inter_subset_inter_left inter_subset_left)).trans
        (QuadFrame.linear (Circumstances.frame D) _ (hm T) _ (hm U) hTU)
    have hC : C.card = 3 := h3
    have hsum := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) g C
      (fun T hT => (mem_filter.mp hT).2) ∅ (by simp) Z
    simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hsum
    have hcover : C.biUnion (fun T => T.1 ∩ Z) = Z := by
      ext v; constructor
      · intro hv
        obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hv).2
      · intro hv
        obtain ⟨T, hT, hvT⟩ := yLargeCover D h.1 h.2.1 hg (mem_inter.mp hv).2
        exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hvT, hv⟩⟩
    rw [hcover, hc] at hsum
    intro T ht
    have hT := hle T ht
    have he : ∑ U ∈ C.erase T, (U.1 ∩ Z).card ≤ 2 := by
      calc
        _ ≤ ∑ _U ∈ C.erase T, 1 :=
          sum_le_sum fun U hU => hle U (mem_erase.mp hU).2
        _ = _ := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ht, hC]
    change 3 = ∑ U ∈ C, (U.1 ∩ Z).card at hsum
    rw [← add_sum_erase C _ ht] at hsum
    have hleThree : 3 ≤ (T.1 ∩ Z).card + 2 := by
      calc
        3 = (T.1 ∩ Z).card + ∑ U ∈ C.erase T, (U.1 ∩ Z).card := hsum
        _ ≤ _ := Nat.add_le_add_left he _
    exact le_antisymm hT (Nat.le_of_add_le_add_right (show 1 + 2 ≤ _ + 2 from hleThree))
  have hp : P ∈ cblk (Circumstances.c D) f := by rw [hclass]; simp
  have hq : Q ∈ cblk (Circumstances.c D) f := by rw [hclass]; simp
  exact fun T ht => ⟨each P hp hs.1 T ht, each Q hq hs.2.1 T ht⟩

private theorem freeClassOnlyWAssigned (D : Circumstances) (h : Geometry D)
    {f : I} (hf : f ∈ F D) {p : B × I} (hp : p ∈ pairsInColor D f) :
    p.1 ⊆ W D ∪ W34 D := by
  obtain ⟨hpA, hpf⟩ := mem_filter.mp hp
  have hfx : f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  intro v hv
  have hvx : v ≠ Circumstances.x D := fun he =>
    hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, he ▸ hv, hpf⟩))
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (pair2 ((Circumstances.valid D).1 _ hpA).1)
  have hpair : (({a, b} : B), f) ∈ Circumstances.A D :=
    (show p = (({a, b} : B), f) from Prod.ext he hpf) ▸ hpA
  have hpair' : (({b, a} : B), f) ∈ Circumstances.A D := by
    rw [Finset.pair_comm b a]
    exact hpair
  have hvY : v ∉ Y D := by
    intro hy
    have hv' : v = a ∨ v = b := by simpa [he] using hv
    rcases hv' with rfl | rfl
    · exact noFPairY D h.1 h.2.1 hf hy hpair
    · exact noFPairY D h.1 h.2.1 hf hy hpair'
  have hxW : v ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) :=
    mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY]⟩
  rw [SubA2Frame.hWeq (Circumstances.labels D)] at hxW
  simp only [W, W34, w0, w1, w2, mem_union, mem_insert, mem_singleton] at hxW ⊢
  tauto

private theorem quad_two_block_YSplit (D : Circumstances) (h : Geometry D)
    {f : I} (hf : f ∈ F D) (h2 : csz (Circumstances.c D) f = 2)
    (Q : ↑(Triples (Circumstances.M D))) (hQ : Q.1.card = 4)
    (hcounts : oneQuadThirteen D) (hc : Circumstances.c D Q = f) :
    (Q.1 ∩ Y D).card = 3 ∧ ∃ T ∈ cblk (Circumstances.c D) f,
      T ≠ Q ∧ T.1 ∩ Y D = Y D \ (Q.1 ∩ Y D) ∧ T.1.card = 3 := by
  have hCQ : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, hc⟩
  obtain ⟨P, T, hPT, hC⟩ := card_eq_two.mp h2
  rw [hC, mem_insert, mem_singleton] at hCQ
  have hCT : ∃ T ≠ Q, cblk (Circumstances.c D) f = {Q, T} := by
    rcases hCQ with rfl | rfl
    · exact ⟨T, hPT.symm, hC⟩
    · exact ⟨P, hPT, hC.trans (Finset.pair_comm _ _)⟩
  obtain ⟨U, hU, hset⟩ := hCT
  have hs := sameClass_Y_split D h hf hU.symm hset
  have hdiff : U.1 ∩ Y D = Y D \ (Q.1 ∩ Y D) := by
    ext v
    constructor
    · intro hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, fun hvQ => disjoint_left.mp hs.2.2.2 hvQ hv⟩
    · intro hv
      have hm := (mem_sdiff.mp hv).1
      rw [hs.2.2.1] at hm
      exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hv).2
  have hUb : U ∈ cblk (Circumstances.c D) f := by rw [hset]; simp
  have hU_card : 3 ≤ U.1.card := (mem_filter.mp U.2).2
  have hU_ub : U.1.card ≤ 4 := QuadFrame.maxSize (Circumstances.frame D) U.1
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp U.2).1)
  refine ⟨hs.1, U, hUb, hU, hdiff, ?_⟩
  by_contra hu
  have hu4 : U.1.card = 4 := by omega
  have hQ4 : Q.1 ∈ (Triples (Circumstances.M D)).filter (fun T => T.card = 4) :=
    mem_filter.mpr ⟨Q.2, hQ⟩
  have hU4 : U.1 ∈ (Triples (Circumstances.M D)).filter (fun T => T.card = 4) :=
    mem_filter.mpr ⟨U.2, hu4⟩
  have hne : Q.1 ≠ U.1 := fun he => hU (Subtype.ext he).symm
  have htwo := card_le_card (insert_subset hQ4 (singleton_subset_iff.mpr hU4))
  rw [card_pair hne] at htwo
  have hone : ((Triples (Circumstances.M D)).filter (fun T => T.card = 4)).card = 1 := hcounts.1
  omega

private theorem forced_pair_at_quad_W012 (D : Circumstances) (h : Geometry D)
    {f g : I} (hf : f ∈ F D) (hg : g ∈ F D) (hfg : f ≠ g)
    (h2 : csz (Circumstances.c D) f = 2) (h3 : csz (Circumstances.c D) g = 3)
    (Q : ↑(Triples (Circumstances.M D))) (_hQ : Q.1.card = 4)
    (hqf : Circumstances.c D Q = f) {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) :
    ∃ z : V, z ∈ W D ∪ W34 D ∧ (({w, z} : B), g) ∈ Circumstances.A D := by
  have hCQ : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, hqf⟩
  obtain ⟨P, U, hPU, hC⟩ := card_eq_two.mp h2
  have hpair : ∃ U ≠ Q, cblk (Circumstances.c D) f = {Q, U} := by
    rw [hC, mem_insert, mem_singleton] at hCQ
    rcases hCQ with rfl | rfl
    · exact ⟨U, hPU.symm, hC⟩
    · exact ⟨P, hPU, hC.trans (Finset.pair_comm _ _)⟩
  obtain ⟨U, hU, hset⟩ := hpair
  have hNoLarge (T : ↑(Triples (Circumstances.M D))) (ht : T ∈ cblk (Circumstances.c D) g) :
      w ∉ T.1 := by
    intro hwT
    have hTc : Circumstances.c D T = g := (mem_filter.mp ht).2
    have he : T.1 ≠ Q.1 := fun he =>
      hfg (hqf.symm.trans ((show T = Q from Subtype.ext he) ▸ hTc))
    have hI := (oneFromEachHalf D h hf hg hfg h3 hU.symm hset T ht).1
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hI]; decide)
    have hvT : v ∈ T.1 := (mem_inter.mp hv).1
    have hvQ : v ∈ Q.1 := (mem_inter.mp (mem_inter.mp hv).2).1
    have hvY : v ∈ Y D := (mem_inter.mp (mem_inter.mp hv).2).2
    have hnv : w ≠ v := by
      intro he
      have hW : w ∈ (univ : Finset V) \ insert (Circumstances.x D) (Y D) := by
        rw [SubA2Frame.hWeq (Circumstances.labels D)]
        simp only [W, w0, w1, w2, mem_insert, mem_singleton] at hw ⊢
        tauto
      exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (he.symm ▸ hvY))
    have hL := QuadFrame.linear (Circumstances.frame D) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp Q.2).1) he
    exact hnv (card_le_one.mp hL _ (mem_inter.mpr ⟨hwT, hwQ⟩) _ (mem_inter.mpr ⟨hvT, hvQ⟩))
  have hu := (mem_filter.mp (freeClassFull D hg (mem_union_left _ hw))).2
  rcases mem_union.mp hu with ht | hp
  · obtain ⟨T, hwT, hTg⟩ := mem_tc.mp ht
    exact (hNoLarge T (mem_filter.mpr ⟨mem_attach _ _, hTg⟩) hwT).elim
  · obtain ⟨p, hpA, hwp, hpg⟩ := mem_pc.mp hp
    have hpF : p ∈ pairsInColor D g := mem_filter.mpr ⟨hpA, hpg⟩
    have hsub := freeClassOnlyWAssigned D h hg hpF
    obtain ⟨a,b,_, he⟩ := card_eq_two.mp (pair2 ((Circumstances.valid D).1 _ hpA).1)
    have hpa : p = (({a,b} : B), g) := Prod.ext he hpg
    have h' : (({a,b} : B), g) ∈ Circumstances.A D := hpa ▸ hpA
    have he' : w = a ∨ w = b := by simpa [he] using hwp
    rcases he' with rfl | rfl
    · exact ⟨b, hsub (by simp [he]), h'⟩
    · exact ⟨a, hsub (by simp [he]), by simpa only [Finset.pair_comm a w] using h'⟩

private theorem threeClassWSlots (D : Circumstances) (h : Geometry D)
    (hcounts : oneQuadThirteen D) {g : I} (hg : g ∈ F D)
    (h3 : csz (Circumstances.c D) g = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4) (hQg : Circumstances.c D Q ≠ g)
    (L R : B) (hYR : Y D = L ∪ R) (hd : Disjoint L R)
    (hL : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hR : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    {p : B × I} (hp : p ∈ pairsInColor D g) :
    let Z := (W D ∪ W34 D) \ p.1
    ∃ e : ↥(cblk (Circumstances.c D) g) ≃ ↥Z, ∀ T, (e T).1 ∈ T.1.1 := by
  let Z := (W D ∪ W34 D) \ p.1
  have hpA := (mem_filter.mp hp).1
  have hpg := (mem_filter.mp hp).2
  have hpW := freeClassOnlyWAssigned D h hg hp
  have hZ : Z.card = 3 := by
    dsimp only [Z]
    rw [card_sdiff_of_subset hpW, Wset_card D, pair2 ((Circumstances.valid D).1 _ hpA).1]
  have hWNoY {v : V} (hw : v ∈ W D ∪ W34 D) : v ∉ Y D := by
    rw [Wset_eq D] at hw
    exact fun hy => (mem_sdiff.mp hw).2 (mem_insert_of_mem hy)
  have each (T : ↑(Triples (Circumstances.M D))) (hT : T ∈ cblk (Circumstances.c D) g) :
      (T.1 ∩ Z).card = 1 := by
    have hTg := (mem_filter.mp hT).2
    have hTQ : T ≠ Q := fun he => hQg (he ▸ hTg)
    have hTc := otherBlock_is_triple D hcounts Q hq hTQ
    obtain ⟨a, ha, b, hb, w, hw, hTw⟩ :=
      oneW_of_free_triple D hg L R hYR hd hT hTc (hL T hT) (hR T hT)
    have hdisj := (Circumstances.valid D).1 _ hpA |>.2 T (hTg.trans hpg.symm)
    have hwT : w ∈ T.1 := by rw [hTw]; simp
    have hwZ : w ∈ Z := mem_sdiff.mpr ⟨hw, fun hv => disjoint_left.mp hdisj hwT hv⟩
    have hE : T.1 ∩ Z = {w} := by
      ext v
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hv, hvZ⟩
        have hnY := hWNoY (mem_sdiff.mp hvZ).1
        rw [hTw, mem_insert, mem_insert, mem_singleton] at hv
        rcases hv with he | he | he
        · exact he
        · exact (hnY (hYR.symm ▸ mem_union_left R (he.symm ▸ ha))).elim
        · exact (hnY (hYR.symm ▸ mem_union_right L (he.symm ▸ hb))).elim
      · rintro rfl
        exact ⟨hwT, hwZ⟩
    rw [hE, card_singleton]
  let e := halfEquiv D g Z each (h3.trans hZ.symm)
  exact ⟨e, fun T => halfMap_mem _ _ each T⟩

private theorem assignedPartners_at_W012_quad (D : Circumstances) (h : Geometry D)
    {f g j : I} (hf : f ∈ F D) (hg : g ∈ F D) (hj : j ∈ F D) (hgj : g ≠ j)
    (hf2 : csz (Circumstances.c D) f = 2)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q = f) {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) :
    ∃ u ∈ W D ∪ W34 D, ∃ v ∈ W D ∪ W34 D,
      w ≠ u ∧ w ≠ v ∧ u ≠ v ∧
      (({w, u} : B), g) ∈ Circumstances.A D ∧ (({w, v} : B), j) ∈ Circumstances.A D := by
  have hfg : f ≠ g := fun he => by rw [he, hg3] at hf2; omega
  have hfj : f ≠ j := fun he => by rw [he, hj3] at hf2; omega
  obtain ⟨u, hu, hgu⟩ := forced_pair_at_quad_W012 D h hf hg hfg hf2 hg3 Q hq hQf hw hwQ
  obtain ⟨v, hv, hjv⟩ := forced_pair_at_quad_W012 D h hf hj hfj hf2 hj3 Q hq hQf hw hwQ
  have hgu2 := pair2 ((Circumstances.valid D).1 _ hgu).1
  have hjv2 := pair2 ((Circumstances.valid D).1 _ hjv).1
  have hwu : w ≠ u := fun he => by rw [← he] at hgu2; simp at hgu2
  have hwv : w ≠ v := fun he => by rw [← he] at hjv2; simp at hjv2
  have huv : u ≠ v := by
    intro he
    have hne : (({w, u} : B), g) ≠ (({w, v} : B), j) :=
      fun hp => hgj (congrArg Prod.snd hp)
    have hp := ((Circumstances.valid D).2 _ hgu _ hjv hne).1
    exact hp (by rw [he])
  exact ⟨u, hu, v, hv, hwu, hwv, huv, hgu, hjv⟩

end C00H3FullGeometry
end


section
/- Extract the first six rows of the normalized W012 layout from the
two free colors, their two halves of Y, and their assigned pairs. -/

open Finset C00NormalizedCertificate C00W012Matching C00W012SlotOrder
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  oneQuadThirteen from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW rootedW ordinaryW_mem otherBlock_is_triple pairsInColor)
open C00W012Labels (frameParts rootedZero)
open C00NormalizedCertificate (rawW012)


open C00W012FreeLayout (Layout)
open C00W012FreeLayout (eq_triple_of_points)
open C00H3FullGeometry (assignedPartners_at_W012_quad threeClassWSlots)

namespace C00H3FullFreeLayout

set_option maxHeartbeats 1000000 in
theorem construct (D : Circumstances) (h : C00H3FullGeometry.Geometry D) (hcounts : oneQuadThirteen D)
    {f g j : I} (hf : f ∈ F D) (hg : g ∈ F D) (hj : j ∈ F D) (hgj : g ≠ j)
    (hf2 : csz (Circumstances.c D) f = 2)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (Q : ↑(Triples (Circumstances.M D))) (hQ : Q.1.card = 4)
    (hQf : Circumstances.c D Q = f) (root : Fin 3) (hroot : ordinaryW D root ∈ Q.1)
    (L R : B) (hYR : Y D = L ∪ R) (hLR : Disjoint L R) (hL : L.card = 3) (hR : R.card = 3)
    (hgl : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ L).card = 1)
    (hgr : ∀ T ∈ cblk (Circumstances.c D) g, (T.1 ∩ R).card = 1)
    (hjl : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ L).card = 1)
    (hjr : ∀ T ∈ cblk (Circumstances.c D) j, (T.1 ∩ R).card = 1) :
    Nonempty (Layout D root g j L R) := by
  let w := ordinaryW D root
  obtain ⟨u, hu, v, hv, hwu, hwv, huv, hgu, hjv⟩ :=
    assignedPartners_at_W012_quad D h hf hg hj hgj hf2 hg3 hj3 Q hQ hQf
      (ordinaryW_mem D root) hroot
  have hQcg : Circumstances.c D Q ≠ g := by
    rw [hQf]
    intro he
    rw [he, hg3] at hf2
    omega
  have hQcj : Circumstances.c D Q ≠ j := by
    rw [hQf]
    intro he
    rw [he, hj3] at hf2
    omega
  have hpg : (({w, u} : B), g) ∈ pairsInColor D g := mem_filter.mpr ⟨hgu, rfl⟩
  have hpj : (({w, v} : B), j) ∈ pairsInColor D j := mem_filter.mpr ⟨hjv, rfl⟩
  obtain ⟨eG, heG⟩ := threeClassWSlots D h hcounts hg hg3 Q hQ hQcg
    L R hYR hLR hgl hgr hpg
  obtain ⟨eJ, heJ⟩ := threeClassWSlots D h hcounts hj hj3 Q hQ hQcj
    L R hYR hLR hjl hjr hpj
  have hCg : Fintype.card ↥(cblk (Circumstances.c D) g) = 3 := by
    rw [Fintype.card_coe]
    exact hg3
  let first := sortedThree (slotIndex D root eG) hCg
  obtain ⟨M, hM⟩ := indexed_matchings D hgj L R hLR hgl hgr hjl hjr
    (hg3.trans hL.symm) (hg3.trans hR.symm) (hj3.trans hL.symm) (hj3.trans hR.symm) first
  let P := frameParts D root M.left M.right
    (hYR.symm ▸ subset_union_left) (hYR.symm ▸ subset_union_right) hLR
  let a := pointIndex D root u hu
  let b := pointIndex D root v hv
  let A : Fin 3 → Fin 5 := fun i => slotIndex D root eG (M.first i)
  let B' : Fin 3 → Fin 5 := fun i => slotIndex D root eJ (M.second i)
  have ha : P.W a = u := pointIndex_to_point D root u hu
  have hb : P.W b = v := pointIndex_to_point D root v hv
  have hz : P.W 0 = w := rootedZero D root
  have hA (i : Fin 3) : A i ≠ 0 ∧ A i ≠ a :=
    ⟨slotIndex_avoids_pair D root eG (M.first i) (by
        change P.W 0 ∈ ({w, u} : B)
        rw [hz]
        simp),
      slotIndex_avoids_pair D root eG (M.first i) (by
        change P.W a ∈ ({w, u} : B)
        rw [ha]
        simp)⟩
  have hB (i : Fin 3) : B' i ≠ 0 ∧ B' i ≠ b :=
    ⟨slotIndex_avoids_pair D root eJ (M.second i) (by
        change P.W 0 ∈ ({w, v} : B)
        rw [hz]
        simp),
      slotIndex_avoids_pair D root eJ (M.second i) (by
        change P.W b ∈ ({w, v} : B)
        rw [hb]
        simp)⟩
  have hsort : StrictMono A := by
    change StrictMono (fun i => slotIndex D root eG (M.first i))
    rw [hM]
    exact sortedThree_strict (slotIndex D root eG) hCg
  have hinj : Function.Injective B' := (slotIndex D root eJ).injective.comp M.second.injective
  have ha0 : a ≠ 0 := pointIndex_ne_zero D root hu hwu.symm
  have hb0 : b ≠ 0 := pointIndex_ne_zero D root hv hwv.symm
  have hab : a ≠ b := fun he => huv (ha.symm.trans ((congrArg P.W he).trans hb))
  have hmemb := C00W012Raw.layout_mem a b (A 0) (A 1) (A 2) (B' 0) (B' 1) (B' 2) M.shift
    ha0 hb0 hab M.shift_ne (hA 0) (hA 1) (hA 2)
    (hsort (by decide : (0 : Fin 3) < 1)) (hsort (by decide : (1 : Fin 3) < 2))
    (hB 0) (hB 1) (hB 2)
    (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he))
    (fun he => (by decide : (0 : Fin 3) ≠ 2) (hinj he))
    (fun he => (by decide : (1 : Fin 3) ≠ 2) (hinj he))
  refine ⟨⟨M, P, rfl, rfl, fun _ => rfl, fun _ => rfl, a, b, A, B', ?_, ?_, ?_, ?_, hmemb⟩⟩
  · rw [hz, ha]
    exact hgu
  · rw [hz, hb]
    exact hjv
  · intro i
    have hTc := (mem_filter.mp (M.first i).2).2
    have h3 := otherBlock_is_triple D hcounts Q hQ (fun he => hQcg (he ▸ hTc))
    apply eq_triple_of_points P _ h3
    · change rootedW D root (slotIndex D root eG (M.first i)) ∈ (M.first i).1.1
      rw [slotIndex_to_point]
      exact heG (M.first i)
    · exact M.first_left i
    · exact M.first_right i
  · intro i
    have hTc := (mem_filter.mp (M.second i).2).2
    have h3 := otherBlock_is_triple D hcounts Q hQ (fun he => hQcj (he ▸ hTc))
    apply eq_triple_of_points P _ h3
    · change rootedW D root (slotIndex D root eJ (M.second i)) ∈ (M.second i).1.1
      rw [slotIndex_to_point]
      exact heJ (M.second i)
    · exact M.second_left i
    · exact M.second_right i

end C00H3FullFreeLayout
end


section
/- Identify the two blocks of the two-block free color and put their
quad point in the zero position of the W012 layout. -/

open Finset
open private V B I csz cblk Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private W W34 Y F from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW rootedW Wset_eq)
open C00W012Labels (chooseRoot rootedZero)


open C00W012Quad (QuadLayout)
open C00H3FullGeometry (sameClass_Y_split oneFromEachHalf free_three_classes quad_two_block_YSplit)

namespace C00H3FullQuad

set_option maxHeartbeats 800000 in
theorem extract (D : Circumstances) (h : C00H3FullGeometry.Geometry D) (hcounts : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hf : Circumstances.c D Q ∈ F D) (h2 : csz (Circumstances.c D) (Circumstances.c D Q) = 2)
    {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) : Nonempty (QuadLayout D Q) := by
  let f := Circumstances.c D Q
  obtain ⟨_, U, hUc, hUQ, _, hU3⟩ := quad_two_block_YSplit D h hf h2 Q hq hcounts rfl
  have hQf : Q ∈ cblk (Circumstances.c D) f := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hC : cblk (Circumstances.c D) f = {Q, U} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hQf (singleton_subset_iff.mpr hUc))
    rw [card_pair hUQ.symm]
    exact h2.le
  let L := Q.1 ∩ Y D
  let R := U.1 ∩ Y D
  obtain ⟨hL, hR, hYR, hLR⟩ := sameClass_Y_split D h hf hUQ.symm hC
  obtain ⟨root, hroot⟩ := chooseRoot D hw
  obtain ⟨g, hg, j, hj, hgj, hg3, hj3⟩ := free_three_classes D h
  have hfg : f ≠ g := fun he => by
    have hf2 : csz (Circumstances.c D) f = 2 := h2
    rw [he, hg3] at hf2
    omega
  have hfj : f ≠ j := fun he => by
    have hf2 : csz (Circumstances.c D) f = 2 := h2
    rw [he, hj3] at hf2
    omega
  have hg1 := oneFromEachHalf D h hf hg hfg hg3 hUQ.symm hC
  have hj1 := oneFromEachHalf D h hf hj hfj hj3 hUQ.symm hC
  obtain ⟨M⟩ := C00H3FullFreeLayout.construct D h hcounts hf hg hj hgj h2 hg3 hj3 Q hq rfl root
    (hroot.symm ▸ hwQ) L R hYR hLR hL hR
    (fun T ht => (hg1 T ht).1) (fun T ht => (hg1 T ht).2)
    (fun T ht => (hj1 T ht).1) (fun T ht => (hj1 T ht).2)
  have hZero : M.points.W 0 = w := by rw [M.points_W, rootedZero, hroot]
  have hwL : w ∉ L := by
    have hW := Wset_eq D ▸ mem_union_left (W34 D) hw
    exact fun he => (mem_sdiff.mp hW).2 (mem_insert_of_mem (mem_inter.mp he).2)
  have hQL : Q.1 = insert w L := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hwQ inter_subset_left)
    rw [card_insert_of_notMem hwL, hq]
    change 4 ≤ (Q.1 ∩ Y D).card + 1
    rw [hL]
  have hUR : U.1 = R := by
    symm
    apply eq_of_subset_of_card_le inter_subset_left
    rw [hU3]
    exact hR.ge
  exact ⟨⟨root, g, j, hg, hj, hgj, hfg, hfj, L, R, inter_subset_right, inter_subset_right, U, hUQ, (mem_filter.mp hUc).2,
    M, hZero.symm ▸ hQL, hUR⟩⟩

end C00H3FullQuad
end


section
/- Positive six-colorings for the extra block consisting of all
three W012 points, under the W012 quad normalization. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (block triples ordinaryAt eligible disjoint admissible rawW012 mkState checkSuffixes checked_suffix_color packedStates packState unpack w012Generated w012StateIndices w012_table_complete w012_roundtrip fitPairs required)

namespace C00W012FullOrdinary

private def witnessWords : Array (Nat × Nat) := #[
  (0, 0x0),
  (74, 0x11126211111111122611111123211100242111223002240000003100100400113001001004),
  (0, 0x0),
  (74, 0x11126211111111122611111123211100242111223002240000003100100400113001001004),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (74, 0x11126211111111122611111123211100242111223002240000003100100400113001001004),
  (0, 0x0),
  (0, 0x0),
  (74, 0x11126211111111122611111123211100242111223002240000003100100400113001001004),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0),
  (0, 0x0)
]

private def fullBlock : Block := block [0, 1, 2]

private def fullForms (state : State) : List (Array Nat) :=
  let ts := eligible state triples
  let os0 := ordinaryAt ts 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  if disjoint state.forbidden fullBlock.edges then
    os0.flatMap fun a => os1.flatMap fun b =>
      if disjoint a.edges b.edges then
        let ab := a.edges ||| b.edges
        os2.filterMap fun c =>
          if disjoint ab c.edges && disjoint (ab ||| c.edges) fullBlock.edges then
            some ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push fullBlock.vertices)
          else none
      else []
  else []

private def checkWord (i : Nat) : Bool :=
  let (count, word) := (getElem! witnessWords (i))
  checkSuffixes (fullForms (unpack (getElem! packedStates (i)))) count word

private def checkWindow (start count : Nat) : Bool :=
  (List.range' start count).all checkWord

private theorem appendWindows {start a b : Nat}
    (ha : checkWindow start a = true) (hb : checkWindow (start + a) b = true) :
    checkWindow start (a + b) = true := by
  unfold checkWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_0_2 : checkWindow 0 2 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_2_2 : checkWindow 2 2 = true := by
  decide +kernel

private theorem wordWindow_0_4 : checkWindow 0 4 = true :=
  appendWindows (start := 0) (a := 2) (b := 2) wordWindow_0_2 wordWindow_2_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_4_2 : checkWindow 4 2 = true := by
  decide +kernel

private theorem wordWindow_0_6 : checkWindow 0 6 = true :=
  appendWindows (start := 0) (a := 4) (b := 2) wordWindow_0_4 wordWindow_4_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_6_2 : checkWindow 6 2 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_8_2 : checkWindow 8 2 = true := by
  decide +kernel

private theorem wordWindow_6_4 : checkWindow 6 4 = true :=
  appendWindows (start := 6) (a := 2) (b := 2) wordWindow_6_2 wordWindow_8_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_10_2 : checkWindow 10 2 = true := by
  decide +kernel

private theorem wordWindow_6_6 : checkWindow 6 6 = true :=
  appendWindows (start := 6) (a := 4) (b := 2) wordWindow_6_4 wordWindow_10_2

private theorem wordWindow_0_12 : checkWindow 0 12 = true :=
  appendWindows (start := 0) (a := 6) (b := 6) wordWindow_0_6 wordWindow_6_6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_12_2 : checkWindow 12 2 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_14_2 : checkWindow 14 2 = true := by
  decide +kernel

private theorem wordWindow_12_4 : checkWindow 12 4 = true :=
  appendWindows (start := 12) (a := 2) (b := 2) wordWindow_12_2 wordWindow_14_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_16_2 : checkWindow 16 2 = true := by
  decide +kernel

private theorem wordWindow_12_6 : checkWindow 12 6 = true :=
  appendWindows (start := 12) (a := 4) (b := 2) wordWindow_12_4 wordWindow_16_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_18_2 : checkWindow 18 2 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_20_2 : checkWindow 20 2 = true := by
  decide +kernel

private theorem wordWindow_18_4 : checkWindow 18 4 = true :=
  appendWindows (start := 18) (a := 2) (b := 2) wordWindow_18_2 wordWindow_20_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem wordWindow_22_2 : checkWindow 22 2 = true := by
  decide +kernel

private theorem wordWindow_18_6 : checkWindow 18 6 = true :=
  appendWindows (start := 18) (a := 4) (b := 2) wordWindow_18_4 wordWindow_22_2

private theorem wordWindow_12_12 : checkWindow 12 12 = true :=
  appendWindows (start := 12) (a := 6) (b := 6) wordWindow_12_6 wordWindow_18_6

private theorem wordWindow_0_24 : checkWindow 0 24 = true :=
  appendWindows (start := 0) (a := 12) (b := 12) wordWindow_0_12 wordWindow_12_12

private theorem all_words : w012StateIndices.all checkWord = true := wordWindow_0_24

theorem normalized_color {raw : Raw} {state : State} {xs : Array Nat}
    (hraw : raw ∈ rawW012) (hstate : mkState false raw = some state)
    (hm : xs ∈ fullForms state) : ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  have hs : state ∈ w012Generated := List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩
  have hw : packState state ∈ packedStates.toList :=
    List.contains_iff_mem.mp (List.all_eq_true.mp w012_table_complete state hs)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
  have hie : i < packedStates.size := by simpa using hi
  have hi24 : i ∈ w012StateIndices := List.mem_range'.mpr ⟨i, hie, by simp⟩
  have hpack : (getElem! packedStates (i)) = packState state := by simpa [hie] using he
  have hr : unpack (packState state) = state :=
    of_decide_eq_true (List.all_eq_true.mp w012_roundtrip state hs)
  have hchk := List.all_eq_true.mp all_words i hi24
  have hi' : xs ∈ fullForms (unpack (getElem! packedStates (i))) := by simpa [hpack, hr] using hm
  exact checked_suffix_color hchk hi'

end C00W012FullOrdinary
end


section
/- A checked bit-mask coloring gives a proper coloring of the original
blocks once their order and point labels have been specified. -/

open C00NormalizedCertificate Finset
open C00NormalizedCertificate (block fitPairs required block_disjoint_sound rawW012 mkState admissible linear_masks)
open private Circumstances Circumstances.M Circumstances.noSix from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00DecodeColor


/- Thirteen distinct large blocks exhaust a family of thirteen blocks. -/
private noncomputable def blockOrder {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (hL : L.card = 13) (blocks : List ↑L) (hlen : blocks.length = 13)
    (hd : blocks.Nodup) : Fin 13 ≃ ↑L := by
  let get : Fin 13 → ↑L := fun i => blocks.get (Fin.cast hlen.symm i)
  have hinj : Function.Injective get := by
    intro i j he
    exact Fin.ext (congrArg (fun k : Fin blocks.length => k.val) (hd.injective_get he))
  have hcard : Fintype.card (Fin 13) = Fintype.card ↑L := by
    simp [hL]
  exact Equiv.ofBijective get ((Fintype.bijective_iff_injective_and_card get).mpr ⟨hinj, hcard⟩)

theorem blockOrder_apply {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (hL : L.card = 13) (blocks : List ↑L) (hlen : blocks.length = 13)
    (hd : blocks.Nodup) (i : Fin 13) :
    blockOrder L hL blocks hlen hd i = blocks.get (Fin.cast hlen.symm i) := rfl

theorem properFromPacking {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (order : Fin 13 ≃ ↑L) (label : V ↪ Fin 12) (encoded c : Array Nat)
    (hc : c ∈ colorings) (hfit : fitPairs encoded (required c) = true)
    (hmask : ∀ i : Fin 13, (getElem! encoded (i.val)) =
      (block ((order i).1.toList.map fun v => (label v).val)).vertices) :
    ∃ c : ↑L → Fin 6, ∀ A B : ↑L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let c' : ↑L → Fin 6 := fun T => paint c hc (order.symm T)
  refine ⟨c', ?_⟩
  intro A B hn hAB heq
  have hne : order.symm A ≠ order.symm B := fun h => hn (order.symm.injective h)
  have hdisj := paint_sound hc hfit (order.symm A) (order.symm B) hne heq
  rw [hmask, hmask, order.apply_symm_apply, order.apply_symm_apply] at hdisj
  obtain ⟨v, hv⟩ := hAB
  have hA : (label v).val ∈ A.1.toList.map (fun w => (label w).val) :=
    List.mem_map.mpr ⟨v, mem_toList.mpr (mem_inter.mp hv).1, rfl⟩
  have hB : (label v).val ∈ B.1.toList.map (fun w => (label w).val) :=
    List.mem_map.mpr ⟨v, mem_toList.mpr (mem_inter.mp hv).2, rfl⟩
  exact block_disjoint_sound hdisj _ hA hB



private noncomputable def orderedPoints {V : Type} (label : V ↪ Fin 12) (A : Finset V) : List Nat :=
  (A.toList.map fun v => (label v).val).mergeSort

private theorem mem_orderedPoints {V : Type} (label : V ↪ Fin 12) (A : Finset V) (n : Nat) :
    n ∈ orderedPoints label A ↔ ∃ v ∈ A, (label v).val = n := by
  simp [orderedPoints, List.mem_mergeSort]

theorem pairMasksOfLinearBlocks {V : Type} [DecidableEq V] (label : V ↪ Fin 12)
    {A B : Finset V} (h : (A ∩ B).card ≤ 1) :
    (block (orderedPoints label A)).edges &&& (block (orderedPoints label B)).edges = 0 := by
  apply linear_masks
  · intro v hv
    obtain ⟨u, _, rfl⟩ := (mem_orderedPoints label A v).mp hv
    exact (label u).isLt
  · intro v hv
    obtain ⟨u, _, rfl⟩ := (mem_orderedPoints label B v).mp hv
    exact (label u).isLt
  · intro u hu v hv huB hvB
    obtain ⟨a, ha, ha_u⟩ := (mem_orderedPoints label A u).mp hu
    obtain ⟨b, hb, hb_v⟩ := (mem_orderedPoints label A v).mp hv
    obtain ⟨a', ha', ha'_u⟩ := (mem_orderedPoints label B u).mp huB
    obtain ⟨b', hb', hb'_v⟩ := (mem_orderedPoints label B v).mp hvB
    have haa : a = a' := label.injective (Fin.ext (ha_u.trans ha'_u.symm))
    have hbb : b = b' := label.injective (Fin.ext (hb_v.trans hb'_v.symm))
    have he := card_le_one.mp h a (mem_inter.mpr ⟨ha, haa.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, hbb.symm ▸ hb'⟩)
    calc
      u = (label a).val := ha_u.symm
      _ = (label b).val := congrArg (fun t => (label t).val) he
      _ = v := hb_v

/- The remaining transport obligation is to extract this layout from the
large blocks and their colors without strengthening the H4 hypotheses. -/

end C00DecodeColor
end


section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (block edge_test fold_vertices_test mergeEdgeMasks_exists unionEdges triples quads triplesFrom quadsFrom triples_eq quads_eq eligible ordinaryAt extraClass disjoint xEdges mkState admissible admissible_mem)

namespace C00MaskBridge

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

private def merge (bs : List Block) (acc : Nat) : Option Nat :=
  bs.foldlM (m := Option) (fun acc b =>
    if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc

private theorem merge_value {bs : List Block} {acc k : Nat}
    (h : merge bs acc = some k) :
    (bs.map Block.edges).foldl (· ||| ·) acc = k := by
  induction bs generalizing acc with
  | nil => simpa [merge] using h
  | cons a tail ih =>
    have hf : merge (a :: tail) acc =
        if acc &&& a.edges == 0 then merge tail (acc ||| a.edges) else none := by
      simp only [merge, List.foldlM_cons]
      split <;> rfl
    rw [hf] at h
    split at h
    · exact ih h
    · contradiction

theorem merge_fixed (bs : List Block)
    (h : bs.Pairwise fun a b => a.edges &&& b.edges = 0) :
    unionEdges bs = some ((bs.map Block.edges).foldl (· ||| ·) 0) := by
  obtain ⟨k, hk⟩ := mergeEdgeMasks_exists bs 0 h (by simp)
  have hm : merge bs 0 = some k := hk
  have he := merge_value hm
  change merge bs 0 = _
  rw [he]
  exact hm

theorem fold_edges_avoids (bs : List Block) {acc : Nat} (b : Block)
    (ha : acc &&& b.edges = 0) (h : ∀ a ∈ bs, a.edges &&& b.edges = 0) :
    ((bs.map Block.edges).foldl (· ||| ·) acc) &&& b.edges = 0 := by
  induction bs generalizing acc with
  | nil => exact ha
  | cons a tail ih =>
    change ((tail.map Block.edges).foldl (· ||| ·) (acc ||| a.edges)) &&& b.edges = 0
    apply ih
    · rw [Nat.and_or_distrib_right, ha, h a (by simp)]
      rfl
    · exact fun c hc => h c (List.mem_cons_of_mem _ hc)


private theorem triple_list_mem {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 11) :
    [a, b, c] ∈ triplesFrom (List.range 11) := by
  unfold triplesFrom
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, by simp [hab, hbc]⟩

theorem triple_block_mem {points : List Nat} {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c]) : block points ∈ triples := by
  rw [block_eq_of_mem hpoints, triples_eq]
  exact List.mem_map.mpr ⟨[a, b, c], triple_list_mem hab hbc hc, rfl⟩

theorem quad_block_mem {points : List Nat} {a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c, d]) : block points ∈ quads := by
  rw [block_eq_of_mem hpoints, quads_eq]
  apply List.mem_map.mpr
  refine ⟨[a, b, c, d], ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  have hhead : a < ([b, c, d] : List Nat).head! := hab
  exact List.mem_filterMap.mpr ⟨[b, c, d], triple_list_mem hbc hcd hd, by rw [if_pos hhead]⟩

private theorem vertex_mask_bit (points : List Nat) (v : Nat) :
    (block points).vertices.testBit v = true ↔ v ∈ points := by
  simp [block, fold_vertices_test]

theorem avoids_vertex {points : List Nat} {v : Nat} (h : v ∉ points) :
    (block points).vertices &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.one_shiftLeft]
  by_cases hi : v = i
  · subst i
    have hv : (block points).vertices.testBit v = false := Bool.eq_false_iff.mpr
      (fun he => h ((vertex_mask_bit points v).mp he))
    simp [hv]
  · simp [Nat.testBit_two_pow_of_ne hi]

theorem ordinary_mem {state : State} {candidates : List Block} {points : List Nat} {v : Nat}
    (hc : block points ∈ candidates)
    (he : state.forbidden &&& (block points).edges = 0)
    (h : v ∉ points) : block points ∈ ordinaryAt (eligible state candidates) v := by
  simp [ordinaryAt, eligible, disjoint, hc, he, avoids_vertex h]

private theorem low_three_bit : ∀ v : Fin 3, (7 : Nat).testBit v.val = true := by
  decide +kernel

theorem extra_mem {state : State} {points : List Nat}
    (hc : block points ∈ triples)
    (hp : state.forbidden &&& (block points).edges = 0)
    (h3 : 3 ∉ points) (h4 : 4 ∉ points)
    (present absent : Fin 3) (hyes : present.val ∈ points) (hno : absent.val ∉ points) :
    block points ∈ extraClass (eligible state triples) := by
  have h34 : (block points).vertices &&& 24 = 0 := by
    change (block points).vertices &&& ((1 <<< 3) ||| (1 <<< 4)) = 0
    rw [Nat.and_or_distrib_left, avoids_vertex h3, avoids_vertex h4]
    rfl
  have hhit : (block points).vertices &&& 7 ≠ 0 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit present.val) he
    simp only [Nat.testBit_and, Nat.zero_testBit, low_three_bit,
      (vertex_mask_bit points present.val).mpr hyes, Bool.and_self] at hb
    contradiction
  have hmiss : (block points).vertices &&& 7 ≠ 7 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit absent.val) he
    have hbit : (block points).vertices.testBit absent.val = false := Bool.eq_false_iff.mpr
      (fun h => hno ((vertex_mask_bit points absent.val).mp h))
    simp only [Nat.testBit_and, low_three_bit, hbit, Bool.and_true] at hb
    contradiction
  simp [extraClass, eligible, disjoint, hc, hp, h34, hhit, hmiss]


/- A linear list of labeled blocks and reserved pairs gives an admissible
suffix for the W012 checker. -/
theorem admissible_w012_of_linear (raw : Raw) (a b c d : List Nat)
    (ha : block a ∈ triples) (hb : block b ∈ triples)
    (hc : block c ∈ triples) (hd : block d ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c) (h3 : 3 ∉ d) (h4 : 4 ∉ d)
    (yes no : Fin 3) (hyes : yes.val ∈ d) (hno : no.val ∉ d)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, block d]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState false raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push (block d).vertices) ∈ admissible state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, false⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState false raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, block d]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  have hdd := extra_mem (state := state) hd (hres (block d) (by simp)) h3 h4 yes no hyes hno
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA (block d) (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB (block d) (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 (block d) (by simp)
  refine ⟨state, hm, admissible_mem haa hbb hcc hdd ?_ ?_ ?_⟩
  · simp [disjoint, hab]
  · simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  · simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]

end C00MaskBridge
end


section
/- Transport a checked W012 coloring through an explicit block list. -/

open Finset C00NormalizedCertificate C00DecodeColor
open C00NormalizedCertificate (block rawW012 mkState admissible)
open private Circumstances Circumstances.M from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00W012Assembly

private noncomputable def maskOf {A : Type} [DecidableEq A]
    (label : A ↪ Fin 12) (s : Finset A) : Nat :=
  (block (s.toList.map fun v => (label v).val)).vertices


end C00W012Assembly
end


section
/- The mask and coloring transport for every quad position in H4. -/

open Finset C00NormalizedCertificate C00MaskBridge C00DecodeColor
open C00NormalizedCertificate (block)
open C00NormalizedCertificate (triples quads xEdges mkState unionEdges admissible admissible_mem ordinaryAt eligible disjoint fitPairs required)
open C00W012Assembly (maskOf)
open private Circumstances Circumstances.M Circumstances.noSix from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private V Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace C00GeneralTransport

theorem admissible_of_linear (quadInO : Bool) (raw : Raw) (a b c d : List Nat)
    (ha : block a ∈ if quadInO then quads else triples) (hb : block b ∈ triples)
    (hc : block c ∈ triples) (hd : block d ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c) (h3 : 3 ∉ d) (h4 : 4 ∉ d)
    (yes no : Fin 3) (hyes : yes.val ∈ d) (hno : no.val ∉ d)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, block d]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState quadInO raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push (block d).vertices) ∈ admissible state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, quadInO⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState quadInO raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, block d]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  have hdd := extra_mem (state := state) hd (hres (block d) (by simp)) h3 h4 yes no hyes hno
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA (block d) (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB (block d) (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 (block d) (by simp)
  have haa' : block a ∈ ordinaryAt
      (if state.quadInO then eligible state quads else eligible state triples) 0 := by
    cases quadInO <;> exact haa
  refine ⟨state, hm, admissible_mem haa' hbb hcc hdd ?_ ?_ ?_⟩
  · simp [disjoint, hab]
  · simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  · simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]


theorem contradiction_of_colored_list (D : Circumstances)
    (hcard : (Triples (Circumstances.M D)).card = 13)
    (label : V ↪ Fin 12) (actual : List ↑(Triples (Circumstances.M D)))
    (hlen : actual.length = 13) (hd : actual.Nodup)
    (encoded : Array Nat) (hfit : encoded = (actual.map fun s => maskOf label s.1).toArray)
    (hcolor : ∃ c ∈ colorings, fitPairs encoded (required c) = true) : False := by
  let order := blockOrder (Triples (Circumstances.M D)) hcard actual hlen hd
  have hmask (i : Fin 13) : (getElem! encoded (i.val)) =
      (block ((order i).1.toList.map fun v => (label v).val)).vertices := by
    have hi : i.val < (actual.map fun s => maskOf label s.1).toArray.size := by
      simp [hlen, i.isLt]
    change (getElem! encoded (i.val)) = maskOf label (order i).1
    rw [hfit, getElem!_pos (actual.map fun s => maskOf label s.1).toArray i.val hi]
    simp [order, blockOrder_apply]
  obtain ⟨color, hc, hcolor⟩ := hcolor
  exact Circumstances.noSix D (properFromPacking (Triples (Circumstances.M D))
    order label encoded color hc hcolor hmask)

end C00GeneralTransport
end


section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00NormalizedCertificate C00MaskBridge
open C00NormalizedCertificate (block linear_masks triples quads)

namespace C00EncodedFamily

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

theorem masks_eq_of_family_encoding {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (h : List.Forall₂ (Encodes label) points blocks) :
    points.map block = blocks.map (fun s => block (enumerate label s)) := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp [block_eq_of_encoding he, ih]

theorem mask_linear {label : V ↪ Fin 12} {xs ys : List Nat} {s t : Finset V}
    (hx : Encodes label xs s) (hy : Encodes label ys t) (hlin : (s ∩ t).card ≤ 1) :
    (block xs).edges &&& (block ys).edges = 0 := by
  apply linear_masks
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hx n).mp hn
    exact (label v).isLt
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hy n).mp hn
    exact (label v).isLt
  · intro n hn m hm hn' hm'
    obtain ⟨a, ha, hr⟩ := (hx n).mp hn
    obtain ⟨b, hb, hs⟩ := (hx m).mp hm
    obtain ⟨a', ha', hr'⟩ := (hy n).mp hn'
    obtain ⟨b', hb', hs'⟩ := (hy m).mp hm'
    have ea : a = a' := label.injective (Fin.ext (hr.trans hr'.symm))
    have eb : b = b' := label.injective (Fin.ext (hs.trans hs'.symm))
    have e := card_le_one.mp hlin a (mem_inter.mpr ⟨ha, ea.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, eb.symm ▸ hb'⟩)
    exact hr.symm.trans ((congrArg (fun v => (label v).val) e).trans hs)

theorem family_mask_linear {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (he : List.Forall₂ (Encodes label) points blocks)
    (hl : blocks.Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    (points.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  rw [masks_eq_of_family_encoding he, List.pairwise_map]
  exact hl.imp fun h => mask_linear (enumerate_encodes label _) (enumerate_encodes label _) h

private def embedIndex (label : V ↪ Fin 12) : V ↪ Nat :=
  ⟨fun v => (label v).val, fun _ _ he => label.injective (Fin.ext he)⟩

theorem triple_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 3)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ triples := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcxs : c ∈ xs := (hs c).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he c).mp hcxs
    apply triple_block_mem hab hbc (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

theorem quad_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 4)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ quads := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hdxs : d ∈ xs := (hs d).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he d).mp hdxs
    apply quad_block_mem hab hbc hcd (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

end C00EncodedFamily
end


section
/- Encode the two blocks in the distinguished color. -/

open Finset C00EncodedFamily
open private V B I Triples cblk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  colorSize finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W w0 w1 w2 i3 wCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW rootedW outerW proper_disjoint)
open C00W012Labels (rootedOrdinary rootedOuter chooseRoot)

namespace C00W012Extra

private noncomputable def label (p : C00LabelParts.Parts V) : V ↪ Fin 12 :=
  (p.label (by decide)).toEmbedding

private theorem label_W (p : C00LabelParts.Parts V) (i : Fin 5) :
    (label p (p.W i)).val = i.val := p.label_W (by decide) i

private theorem label_x (p : C00LabelParts.Parts V) : (label p p.x).val = 11 :=
  p.label_x (by decide)

theorem avoids_named_point {p : C00LabelParts.Parts V} {s : B} {vs : List Nat}
    {u : V} {n : Nat} (he : Encodes (label p) vs s) (hn : (label p u).val = n)
    (hu : u ∉ s) : n ∉ vs := by
  intro h
  obtain ⟨v, hv, hvn⟩ := (he n).mp h
  have e := (label p).injective (Fin.ext (hvn.trans hn.symm))
  exact hu (e ▸ hv)

theorem label_outer₃ (D : Circumstances) (root : Fin 3) (p : C00LabelParts.Parts V)
    (hp : p.W = rootedW D root) : (label p (SubA2Frame.w3 (Circumstances.labels D))).val = 3 := by
  have he : p.W 3 = SubA2Frame.w3 (Circumstances.labels D) := by
    rw [hp]
    exact rootedOuter D root 0
  rw [← he]
  exact label_W p 3

theorem label_outer₄ (D : Circumstances) (root : Fin 3) (p : C00LabelParts.Parts V)
    (hp : p.W = rootedW D root) : (label p (SubA2Frame.w4 (Circumstances.labels D))).val = 4 := by
  have he : p.W 4 = SubA2Frame.w4 (Circumstances.labels D) := by
    rw [hp]
    exact rootedOuter D root 1
  rw [← he]
  exact label_W p 4

theorem tx_encoding (D : Circumstances) (root : Fin 3) (p : C00LabelParts.Parts V)
    (hp : p.W = rootedW D root) (hx : p.x = Circumstances.x D) :
    Encodes (label p) [3, 4, 11] (SubA2Frame.Tx (Circumstances.labels D)).1 := by
  intro n
  have hx' : (label p (Circumstances.x D)).val = 11 := hx ▸ label_x p
  rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  rw [hx', label_outer₃ D root p hp, label_outer₄ D root p hp]
  tauto

theorem all_below_x {D : Circumstances} {p : C00LabelParts.Parts V} (hx : p.x = Circumstances.x D)
    {s : B} (hs : Circumstances.x D ∉ s) : ∀ v ∈ s, (label p v).val < 11 := by
  intro v hv
  have hlt := (label p v).isLt
  have he : (label p v).val ≠ 11 := by
    intro he
    have hvx : v = p.x := (label p).injective (Fin.ext (he.trans (label_x p).symm))
    exact hs ((hvx.trans hx) ▸ hv)
  omega

theorem covered_w_index (D : Circumstances) (root : Fin 3) (p : C00LabelParts.Parts V)
    (hp : p.W = rootedW D root) {w : V} (hw : w ∈ W D) :
    ∃ i : Fin 3, p.W (Fin.castAdd 2 i) = w ∧ (label p w).val = i.val := by
  obtain ⟨j, hj⟩ := chooseRoot D hw
  let i := Equiv.swap 0 root j
  have he : p.W (Fin.castAdd 2 i) = w := by
    rw [hp, rootedOrdinary]
    change ordinaryW D (Equiv.swap 0 root (Equiv.swap 0 root j)) = w
    rw [Equiv.swap_apply_self]
    exact hj
  refine ⟨i, he, ?_⟩
  rw [← he]
  exact label_W p (Fin.castAdd 2 i)

private structure ExtraRow (D : Circumstances) (p : C00LabelParts.Parts V) where
  T : ↑(Triples (Circumstances.M D))
  distinct : T ≠ SubA2Frame.Tx (Circumstances.labels D)
  color : Circumstances.c D T = i3 D
  size : T.1.card = 3
  below : ∀ v ∈ T.1, (label p v).val < 11
  avoidsThree : 3 ∉ enumerate (label p) T.1
  avoidsFour : 4 ∉ enumerate (label p) T.1
  present : Fin 3
  absent : Fin 3
  hasPresent : present.val ∈ enumerate (label p) T.1
  lacksAbsent : absent.val ∉ enumerate (label p) T.1


end C00W012Extra
end


section
/- The nine reserved pairs through label 11 share no pair with a block
that avoids label 11. The fixed block through 11 avoids the nine pairs. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (rawW012 block xEdges Tx linear_masks disjoint)

namespace C00W012FixedEdges

private theorem raw_avoids_x_except_Tx :
    rawW012.all (fun r => (r.1 ++ r.2).all
      (fun vs => vs == Tx || vs.all (fun n => decide (n < 11)))) = true := by
  decide +kernel

private theorem Tx_avoids_x_edges :
    xEdges.all (fun e => disjoint (block Tx).edges (block e).edges) = true := by
  decide +kernel

private theorem x_pairwise :
    (xEdges.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  decide +kernel

private theorem avoids_x_edge (vs e : List Nat) (hvs : ∀ n ∈ vs, n < 11)
    (he : e ∈ xEdges) : (block vs).edges &&& (block e).edges = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hlt : i < 11 := by
    rcases List.mem_append.mp hi with hi | hi
    · have := List.mem_range.mp hi
      omega
    · obtain ⟨j, hj, hi⟩ := List.mem_range'.mp hi
      omega
  apply linear_masks (fun n hn => Nat.lt_trans (hvs n hn) (by decide))
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
  · intro u hu v hv huE hvE
    have hU := hvs u hu
    have hV := hvs v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at huE hvE
    rcases huE with rfl | rfl <;> rcases hvE with rfl | rfl <;> omega

private theorem raw_compatible (r : Raw) (hr : r ∈ rawW012) (vs : List Nat)
    (hv : vs ∈ r.1 ++ r.2) (e : List Nat) (he : e ∈ xEdges) :
    (block vs).edges &&& (block e).edges = 0 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp raw_avoids_x_except_Tx r hr) vs hv
  rcases Bool.or_eq_true_iff.mp hh with hTx | hb
  · rw [beq_iff_eq.mp hTx]
    exact beq_iff_eq.mp (List.all_eq_true.mp Tx_avoids_x_edges e he)
  · apply avoids_x_edge vs e _ he
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp hb n hn)

theorem add_x_edges (r : Raw) (hr : r ∈ rawW012) (suffix : List (List Nat))
    (hbound : ∀ s ∈ suffix, ∀ n ∈ s, n < 11)
    (hlin : ((r.1.map block ++ r.2.map block) ++ suffix.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0)) :
    ((r.1.map block ++ (r.2 ++ xEdges).map block) ++ suffix.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0) := by
  let a := r.1.map block ++ r.2.map block
  let b := xEdges.map block
  let c := suffix.map block
  obtain ⟨hA, hC, hAC⟩ := List.pairwise_append.mp hlin
  have hAB : (a ++ b).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
    refine List.pairwise_append.mpr ⟨hA, x_pairwise, ?_⟩
    intro s hs t ht
    change s ∈ r.1.map block ++ r.2.map block at hs
    rw [← List.map_append] at hs
    obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact raw_compatible r hr vs hvs e he
  have hAll : ((a ++ b) ++ c).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
    refine List.pairwise_append.mpr ⟨hAB, hC, ?_⟩
    intro s hs t ht
    rcases List.mem_append.mp hs with ha | hb
    · exact hAC s ha t ht
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp ht
      rw [Nat.and_comm]
      exact avoids_x_edge vs e (hbound vs hvs) he
  simpa [a, b, c, List.map_append, List.append_assoc] using hAll

end C00W012FixedEdges
end


section
/- The fixed rows of the W012 certificate encode nine actual large
blocks and two actual assigned pairs. -/

open Finset C00EncodedFamily C00NormalizedCertificate C00W012Extra
open private V B Triples from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NormalizedCertificate (associate Tx rawW012)
open C00W012Raw (slots)

namespace C00W012Rows

private abbrev QLayout (D : Circumstances) (Q : ↑(Triples (Circumstances.M D))) :=
  C00W012Quad.QuadLayout D Q

private def raw {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : Raw :=
  let m := K.free
  C00W012Raw.layout m.partnerG m.partnerJ
    (m.slotsG 0) (m.slotsG 1) (m.slotsG 2) (m.slotsJ 0) (m.slotsJ 1) (m.slotsJ 2) m.matching.shift

theorem raw_mem {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    raw K ∈ rawW012 := K.free.raw_mem

private def firstRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matching.first i).1

private def secondRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  List.ofFn fun i => (K.free.matching.second i).1

private def fixedRows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) :
    List ↑(Triples (Circumstances.M D)) :=
  firstRows K ++ secondRows K ++ [Q, K.other, SubA2Frame.Tx (Circumstances.labels D)]

private def freePairs {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))} (K : QLayout D Q) : List B :=
  [{K.free.points.W 0, K.free.points.W K.free.partnerG},
    {K.free.points.W 0, K.free.points.W K.free.partnerJ}]

private theorem encodes_triple (p : C00LabelParts.Parts V) (w : Fin 5) (a b : Fin 3) :
    Encodes (label p) [w.val, 5 + a.val, 8 + b.val] {p.W w, p.Y0 a, p.Y1 b} := by
  intro n
  have hw : (label p (p.W w)).val = w.val := p.label_W (by decide) w
  have ha : (label p (p.Y0 a)).val = 5 + a.val := p.label_Y0 (by decide) a
  have hb : (label p (p.Y1 b)).val = 8 + b.val := p.label_Y1 (by decide) b
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left, hw, ha, hb]
  tauto

private theorem encodes_pair (p : C00LabelParts.Parts V) (a b : Fin 5) :
    Encodes (label p) [a.val, b.val] {p.W a, p.W b} := by
  intro n
  have ha : (label p (p.W a)).val = a.val := p.label_W (by decide) a
  have hb : (label p (p.W b)).val = b.val := p.label_W (by decide) b
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton,
    exists_eq_or_imp, exists_eq_left, ha, hb]
  tauto

private theorem half_mem (k n : Nat) :
    n ∈ [k, k + 1, k + 2] ↔ ∃ i : Fin 3, k + i.val = n := by
  constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h0 | h1 | h2)
    · exact ⟨0, (Nat.add_zero k).trans h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

private theorem half_encoding (p : C00LabelParts.Parts V) (k : Nat) {S : B}
    (e : Fin 3 ≃ ↥S) (h : ∀ i, (label p (e i).1).val = k + i.val) :
    Encodes (label p) [k, k + 1, k + 2] S := by
  intro n
  rw [half_mem]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(e i).1, (e i).2, (h i).trans hi⟩
  · rintro ⟨v, hv, he⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
    exact ⟨i, (h i).symm.trans (by rw [hi]; exact he)⟩

private theorem encoded_left {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [5, 6, 7] K.L := by
  apply half_encoding K.free.points 5 K.free.matching.left
  intro i
  rw [← K.free.points_L i]
  exact K.free.points.label_Y0 (by decide) i

private theorem encoded_right {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [8, 9, 10] K.R := by
  apply half_encoding K.free.points 8 K.free.matching.right
  intro i
  rw [← K.free.points_R i]
  exact K.free.points.label_Y1 (by decide) i

private theorem encoded_Q {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) : Encodes (label K.free.points) [0, 5, 6, 7] Q.1 := by
  intro n
  rw [K.quad_points, List.mem_cons, encoded_left K n]
  simp only [mem_insert, exists_eq_or_imp]
  have h0 : (label K.free.points (K.free.points.W 0)).val = 0 :=
    K.free.points.label_W (by decide) 0
  rw [h0]
  tauto

theorem fixed_rows_encoding {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    List.Forall₂ (Encodes (label K.free.points))
      (raw K).1 ((fixedRows K).map Subtype.val) := by
  let M := K.free
  have hg (i : Fin 3) :
      Encodes (label M.points) [(M.slotsG i).val, 5 + i.val, 8 + i.val] (M.matching.first i).1.1 := by
    rw [M.first_triples]
    exact encodes_triple M.points (M.slotsG i) i i
  have hj (i : Fin 3) :
      Encodes (label M.points) [(M.slotsJ i).val, 5 + i.val, 8 + (i + M.matching.shift).val]
        (M.matching.second i).1.1 := by
    rw [M.second_triples]
    exact encodes_triple M.points (M.slotsJ i) i (i + M.matching.shift)
  have hU : Encodes (label M.points) [8, 9, 10] K.other.1 :=
    K.other_points.symm ▸ encoded_right K
  exact .cons (hg 0) (.cons (hg 1) (.cons (hg 2)
    (.cons (hj 0) (.cons (hj 1) (.cons (hj 2) (.cons (encoded_Q K)
      (.cons hU (.cons (tx_encoding D K.root M.points M.points_W M.points_x) .nil))))))))

theorem fixed_pairs_encoding {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    List.Forall₂ (Encodes (label K.free.points)) (raw K).2 (freePairs K) := by
  exact .cons (encodes_pair _ 0 K.free.partnerG) (.cons (encodes_pair _ 0 K.free.partnerJ) .nil)

end C00W012Rows
end


section
/- Select the three ordinary blocks in the order of their excluded
W012 points. -/

open Finset
open private V B I cblk Triples csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.nonemptyColors oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi12
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private O F i0 i1 i2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (ordinaryW ordinaryColor rootedW ordinaryColor_mem chosen_ordinary_pair ordinary_block_avoids_pair otherBlock_is_triple)
open C00W012Labels (rootedOrdinary)

namespace C00W012Ordinary

private def colorAt (D : Circumstances) (root i : Fin 3) : I :=
  ordinaryColor D (Equiv.swap 0 root i)

theorem colorAt_mem (D : Circumstances) (root i : Fin 3) : colorAt D root i ∈ O D :=
  ordinaryColor_mem D _

private lemma ordinaryColor_injective (D : Circumstances) :
    Function.Injective (ordinaryColor D) := by
  let F := Circumstances.labels D
  have h01 := SubA2Frame.hi01 F
  have h02 := SubA2Frame.hi02 F
  have h12 := SubA2Frame.hi12 F
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp [ordinaryColor, i0, i1, i2, F, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hab ⊢

theorem colorAt_injective (D : Circumstances) (root : Fin 3) :
    Function.Injective (colorAt D root) :=
  (ordinaryColor_injective D).comp (Equiv.swap 0 root).injective

private structure Rows (D : Circumstances) (root : Fin 3) where
  blockAt : Fin 3 → ↑(Triples (Circumstances.M D))
  colors : ∀ i, Circumstances.c D (blockAt i) = colorAt D root i
  avoidsX : ∀ i, Circumstances.x D ∉ (blockAt i).1
  avoidsW : ∀ i, rootedW D root (Fin.castAdd 2 i) ∉ (blockAt i).1
  size : ∀ i, (blockAt i).1.card = 3

theorem rows_injective {D : Circumstances} {root : Fin 3} (r : Rows D root) :
    Function.Injective r.blockAt := by
  intro i j he
  exact colorAt_injective D root ((r.colors i).symm.trans
    ((congrArg (Circumstances.c D) he).trans (r.colors j)))

theorem extract (D : Circumstances) (root : Fin 3) (hcounts : oneQuadThirteen D)
    (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q ∈ F D) : Nonempty (Rows D root) := by
  have hrow (i : Fin 3) : ∃ T : ↑(Triples (Circumstances.M D)),
      Circumstances.c D T = colorAt D root i := by
    have hpos : 0 < (cblk (Circumstances.c D) (colorAt D root i)).card :=
      Circumstances.nonemptyColors D _
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    exact ⟨T, (mem_filter.mp hT).2⟩
  choose row hcolor using hrow
  have haver (i : Fin 3) : Circumstances.x D ∉ (row i).1 ∧
      rootedW D root (Fin.castAdd 2 i) ∉ (row i).1 := by
    rw [rootedOrdinary]
    exact ordinary_block_avoids_pair D
      (chosen_ordinary_pair D (Equiv.swap 0 root i)) (hcolor i)
  refine ⟨⟨row, hcolor, fun i => (haver i).1, fun i => (haver i).2, ?_⟩⟩
  intro i
  apply otherBlock_is_triple D hcounts Q hq
  intro he
  have ho := colorAt_mem D root i
  have hQi : Circumstances.c D Q = colorAt D root i := he ▸ hcolor i
  exact (mem_sdiff.mp hQf).2 (mem_insert_of_mem (hQi.symm ▸ ho))

end C00W012Ordinary
end


section
/- Close the W012 quad case by assembling the original thirteen blocks
and applying the checked positive coloring certificate. -/

open Finset E19H4Absorb7Pd9
open C00NormalizedCertificate C00EncodedFamily C00MaskBridge C00W012Rows C00W012Extra
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.valid
  Circumstances.frame Circumstances.core oneQuadThirteen finalSubcases colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W O F i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (rootedW)
open C00NormalizedCertificate (block mkState unionEdges xEdges)
open C00W012Assembly (maskOf)

namespace C00W012Finish

private theorem nodup_append_colors {α β : Type} (color : α → β) {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ r, color a ≠ color b) : (l ++ r).Nodup :=
  List.nodup_append.mpr ⟨hl, hr, fun a ha b hb he => hd a ha b hb (congrArg color he)⟩

private def ordinaryList {D : Circumstances} {root : Fin 3} (R : C00W012Ordinary.Rows D root) :
    List ↑(Triples (Circumstances.M D)) := List.ofFn R.blockAt

private theorem pair_rows {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) :
    (freePairs K).Nodup ∧ ∀ b ∈ freePairs K, b ∈ Circumstances.M D ∧ b.card = 2 := by
  have ha := (Circumstances.valid D).1 _ K.free.first_pair |>.1
  have hb := (Circumstances.valid D).1 _ K.free.second_pair |>.1
  have hne := ((Circumstances.valid D).2 _ K.free.first_pair _ K.free.second_pair
    (fun he => K.colors_ne (congrArg Prod.snd he))).1
  refine ⟨by simp [freePairs, hne], ?_⟩
  intro b hb'
  simp only [freePairs, List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl
  · exact ⟨(mem_filter.mp ha).1, pair2 ha⟩
  · exact ⟨(mem_filter.mp hb).1, pair2 hb⟩

set_option maxHeartbeats 800000 in
private theorem linear_original_order (D : Circumstances) {a b : List ↑(Triples (Circumstances.M D))}
    (hab : (a ++ b).Nodup) {pairs : List B} (hp : pairs.Nodup)
    (hPairs : ∀ s ∈ pairs, s ∈ Circumstances.M D ∧ s.card = 2) :
    ((a.map Subtype.val ++ pairs) ++ b.map Subtype.val).Pairwise (fun s t => (s ∩ t).card ≤ 1) := by
  let l := a.map Subtype.val
  let r := b.map Subtype.val
  have hbig : (l ++ r).Nodup := by
    change (a.map Subtype.val ++ b.map Subtype.val).Nodup
    rw [← List.map_append]
    exact hab.map Subtype.val_injective
  have hL {s} (hs : s ∈ l) : s ∈ Circumstances.M D ∧ 3 ≤ s.card := by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨(mem_filter.mp T.2).1, (mem_filter.mp T.2).2⟩
  have hR {s} (hs : s ∈ r) : s ∈ Circumstances.M D ∧ 3 ≤ s.card := by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨(mem_filter.mp T.2).1, (mem_filter.mp T.2).2⟩
  obtain ⟨hl, hr, hlr⟩ := List.nodup_append.mp hbig
  have hLP : (l ++ pairs).Nodup := List.nodup_append.mpr ⟨hl, hp, fun s hs t ht he => by
    have h1 := (hL hs).2
    have h2 := (hPairs t ht).2
    rw [he] at h1
    omega⟩
  have hn : ((l ++ pairs) ++ r).Nodup := List.nodup_append.mpr ⟨hLP, hr, fun s hs t ht he => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hlr s hs t ht he
    · have h1 := (hR ht).2
      have h2 := (hPairs s hs).2
      rw [← he] at h1
      omega⟩
  have hm {s} (hs : s ∈ (l ++ pairs) ++ r) : s ∈ Circumstances.M D := by
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact (hL hs).1
      · exact (hPairs s hs).1
    · exact (hR hs).1
  change ((l ++ pairs) ++ r).Pairwise (fun s t => s ≠ t) at hn
  exact hn.imp_of_mem (fun hs ht he => QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (hm hs)) _
    (QuadCore.subset (Circumstances.core D) (hm ht)) he)


end C00W012Finish
end


section
/- Close the W012 quad case by assembling the original thirteen blocks
and applying the checked positive coloring certificate. -/

open Finset E19H4Absorb7Pd9
open C00NormalizedCertificate C00EncodedFamily C00MaskBridge C00W012Rows C00W012Extra
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.valid
  Circumstances.frame Circumstances.core oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private W O F i0 i1 i2 i3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00NormalizeGeometry (rootedW)
open C00NormalizedCertificate (block mkState unionEdges xEdges)
open C00W012Assembly (maskOf)


open private low wCount yCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
open C00W012Labels (chooseRoot rootedOrdinary)
open C00NormalizeGeometry (ordinaryW ordinaryW_mem)
open C00W012Finish (ordinaryList pair_rows nodup_append_colors linear_original_order)
open C00NormalizedCertificate (ordinaryAt eligible triples disjoint)
open C00W012FullOrdinary (fullBlock)

namespace C00H3FullFinish

set_option maxHeartbeats 800000 in
private theorem large_distinct {D : Circumstances} {Q : ↑(Triples (Circumstances.M D))}
    (K : QLayout D Q) (hQf : Circumstances.c D Q ∈ F D)
    (R : C00W012Ordinary.Rows D K.root) (T : ↑(Triples (Circumstances.M D)))
    (hTc : Circumstances.c D T = i3 D)
    (hTne : T ≠ SubA2Frame.Tx (Circumstances.labels D)) :
    (fixedRows K ++ (ordinaryList R ++ [T])).Nodup := by
  let c := Circumstances.c D
  let Tx := SubA2Frame.Tx (Circumstances.labels D)
  have h3o : i3 D ∉ O D := by
    simp [O, i0, i1, i2, i3, (SubA2Frame.hi03 (Circumstances.labels D)).symm,
      (SubA2Frame.hi13 (Circumstances.labels D)).symm,
      (SubA2Frame.hi23 (Circumstances.labels D)).symm]
  have hG (a) (ha : a ∈ firstRows K) : c a = K.firstColor := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (mem_filter.mp (K.free.matching.first i).2).2
  have hJ (a) (ha : a ∈ secondRows K) : c a = K.secondColor := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (mem_filter.mp (K.free.matching.second i).2).2
  have hO (a) (ha : a ∈ ordinaryList R) : c a ∈ O D := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    change Circumstances.c D (R.blockAt i) ∈ O D
    rw [R.colors i]
    exact C00W012Ordinary.colorAt_mem D K.root i
  have hQuadColor (q) (hq : q ∈ [Q, K.other]) : c q = c Q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rfl
    · exact K.other_color
  have hgn : (firstRows K).Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ he => K.free.matching.first.injective (Subtype.ext he))
  have hjn : (secondRows K).Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ he => K.free.matching.second.injective (Subtype.ext he))
  have hqn : ([Q, K.other] : List ↑(Triples (Circumstances.M D))).Nodup := by
    simp [K.other_ne.symm]
  have hgj := nodup_append_colors c hgn hjn (fun a ha b hb => by
    rw [hG a ha, hJ b hb]
    exact K.colors_ne)
  let free := firstRows K ++ secondRows K ++ [Q, K.other]
  have hfn : free.Nodup := nodup_append_colors c hgj hqn (fun a ha b hb => by
    change a ∈ firstRows K ++ secondRows K at ha
    rw [hQuadColor b hb]
    rcases List.mem_append.mp ha with ha | ha
    · rw [hG a ha]
      exact K.quad_ne_first.symm
    · rw [hJ a ha]
      exact K.quad_ne_second.symm)
  have hfree (a) (ha : a ∈ free) : c a ∈ F D := by
    change a ∈ (firstRows K ++ secondRows K) ++ [Q, K.other] at ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rw [hG a ha]
        exact K.first_free
      · rw [hJ a ha]
        exact K.second_free
    · rw [hQuadColor a ha]
      exact hQf
  have hcf : c Tx = i3 D := SubA2Frame.hTxc (Circumstances.labels D)
  have hp : (fixedRows K).Nodup := by
    change (free ++ [Tx]).Nodup
    apply nodup_append_colors c hfn (by simp)
    intro a ha t ht he
    rw [List.mem_singleton] at ht
    subst t
    have hm := hfree a ha
    rw [he, hcf] at hm
    exact (mem_sdiff.mp hm).2 (mem_insert_self _ _)
  have hon : (ordinaryList R).Nodup := List.nodup_ofFn_ofInjective (C00W012Ordinary.rows_injective R)
  have hs : ((ordinaryList R ++ [T])).Nodup := by
    apply nodup_append_colors c hon (by simp)
    intro a ha b hb he
    rw [List.mem_singleton] at hb
    subst b
    have hm : c T ∈ O D := he ▸ hO a ha
    exact h3o (hTc ▸ hm)
  refine List.nodup_append.mpr ⟨hp, hs, ?_⟩
  intro a ha b hb he
  change a ∈ free ++ [Tx] at ha
  change b ∈ ordinaryList R ++ [T] at hb
  rcases List.mem_append.mp ha with ha | ha
  · have hf := hfree a ha
    rcases List.mem_append.mp hb with hb | hb
    · exact (mem_sdiff.mp hf).2 (mem_insert_of_mem (he.symm ▸ hO b hb))
    · rw [List.mem_singleton] at hb
      have hci : c a = i3 D := (congrArg c (he.trans hb)).trans hTc
      exact (mem_sdiff.mp hf).2 (mem_insert.mpr (Or.inl hci))
  · rw [List.mem_singleton] at ha
    rcases List.mem_append.mp hb with hb | hb
    · have hci : c b = i3 D := (congrArg c (he.symm.trans ha)).trans hcf
      exact h3o (hci ▸ hO b hb)
    · rw [List.mem_singleton] at hb
      exact hTne (hb.symm.trans (he.symm.trans ha))

private theorem full_encoding (D : Circumstances) (root : Fin 3) (P : C00LabelParts.Parts V)
    (hP : P.W = rootedW D root) : Encodes (label P) [0, 1, 2] (W D) := by
  intro n
  have labels (i : Fin 3) : (label P (P.W (Fin.castAdd 2 i))).val = i.val :=
    P.label_W (by decide) (Fin.castAdd 2 i)
  have hnum : n ∈ [0, 1, 2] ↔ ∃ i : Fin 3, i.val = n := by
    constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> decide
  rw [hnum]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨P.W (Fin.castAdd 2 i), ?_, labels i⟩
    rw [hP, rootedOrdinary]
    exact ordinaryW_mem D _
  · rintro ⟨v, hv, hlabel⟩
    obtain ⟨i, rfl⟩ := chooseRoot D hv
    let j := Equiv.swap (0 : Fin 3) root i
    have he : P.W (Fin.castAdd 2 j) = ordinaryW D i := by
      rw [hP, rootedOrdinary]
      simp [j]
    exact ⟨j, (labels j).symm.trans (by rwa [he])⟩

private theorem full_admissible_of_linear (raw : Raw) (a b c : List Nat)
    (ha : block a ∈ triples) (hb : block b ∈ triples) (hc : block c ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, fullBlock]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState false raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push fullBlock.vertices) ∈ C00W012FullOrdinary.fullForms state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, false⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState false raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, fullBlock]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA fullBlock (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB fullBlock (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 fullBlock (by simp)
  have hfd : disjoint state.forbidden fullBlock.edges = true := by
    simp [disjoint, hres fullBlock (by simp)]
  have hab' : disjoint (block a).edges (block b).edges = true := by simp [disjoint, hab]
  have habc : disjoint ((block a).edges ||| (block b).edges) (block c).edges = true := by
    simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  have habcd : disjoint ((block a).edges ||| (block b).edges ||| (block c).edges) fullBlock.edges = true := by
    simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]
  refine ⟨state, hm, ?_⟩
  unfold C00W012FullOrdinary.fullForms
  rw [if_pos hfd]
  refine List.mem_flatMap.mpr ⟨block a, haa, List.mem_flatMap.mpr ⟨block b, hbb, ?_⟩⟩
  rw [if_pos hab']
  refine List.mem_filterMap.mpr ⟨block c, hcc, ?_⟩
  simp [habc, habcd]

set_option maxHeartbeats 1200000 in
private theorem no_quad (D : Circumstances) (hc : colorSize D = 2) (hlow : low D) (hwy : wCount D + yCount D = 3) (hy : yCount D = 0)
    (hcounts : oneQuadThirteen D) (Q : ↑(Triples (Circumstances.M D))) (hq : Q.1.card = 4)
    (hQf : Circumstances.c D Q ∈ F D) (h2 : csz (Circumstances.c D) (Circumstances.c D Q) = 2)
    {w : V} (hw : w ∈ W D) (hwQ : w ∈ Q.1) : False := by
  obtain ⟨K⟩ := C00H3FullQuad.extract D
    (C00H3FullGeometry.of_low D hc hcounts hlow hwy) hcounts Q hq hQf h2 hw hwQ
  let P := K.free.points
  obtain ⟨R⟩ := C00W012Ordinary.extract D K.root hcounts Q hq hQf
  obtain ⟨T, hTne, hTc, hTW⟩ := C00H3LowNoW.full_ordinary_block D hc hwy hy
  let S := ordinaryList R ++ [T]
  let actual := fixedRows K ++ S
  have hN : actual.Nodup := large_distinct K hQf R T hTc hTne
  have hlen : actual.length = 13 := by
    simp [actual, S, fixedRows, firstRows, secondRows, ordinaryList]
  let a := enumerate (label P) (R.blockAt 0).1
  let b := enumerate (label P) (R.blockAt 1).1
  let c := enumerate (label P) (R.blockAt 2).1
  let d := ([0, 1, 2] : List Nat)
  let suf := [a, b, c, d]
  have henc (i : Fin 3) := enumerate_encodes (label P) (R.blockAt i).1
  have hed : Encodes (label P) d T.1 := hTW.symm ▸ full_encoding D K.root P K.free.points_W
  have hs : List.Forall₂ (Encodes (label P)) suf (S.map Subtype.val) :=
    .cons (henc 0) (.cons (henc 1) (.cons (henc 2) (.cons hed .nil)))
  have hbnd (i : Fin 3) := all_below_x K.free.points_x (R.avoidsX i)
  have hbound : ∀ s ∈ suf, ∀ n ∈ s, n < 11 := by
    intro s hS n hn
    simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, rfl⟩ := (henc 0 n).mp hn
      exact hbnd 0 v hv
    · obtain ⟨v, hv, rfl⟩ := (henc 1 n).mp hn
      exact hbnd 1 v hv
    · obtain ⟨v, hv, rfl⟩ := (henc 2 n).mp hn
      exact hbnd 2 v hv
    · simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
  have havoid (i : Fin 3) : i.val ∉ enumerate (label P) (R.blockAt i).1 := by
    have hwi : P.W (Fin.castAdd 2 i) ∉ (R.blockAt i).1 := by rw [K.free.points_W]; exact R.avoidsW i
    exact avoids_named_point (henc i) (P.label_W (by decide) (Fin.castAdd 2 i)) hwi
  have hLin := linear_original_order D hN (pair_rows K).1 (pair_rows K).2
  have hEnc := List.rel_append (List.rel_append (fixed_rows_encoding K) (fixed_pairs_encoding K)) hs
  have hlNum := family_mask_linear hEnc hLin
  have hlNum' : (((raw K).1.map block ++ (raw K).2.map block) ++ suf.map block).Pairwise
      (fun s t => s.edges &&& t.edges = 0) := by simpa [List.map_append] using hlNum
  have hlin := C00W012FixedEdges.add_x_edges (raw K) (raw_mem K) suf hbound hlNum'
  obtain ⟨state, hstate, hAdm⟩ := full_admissible_of_linear (raw K) a b c
    (triple_of_encoding (henc 0) (R.size 0) (hbnd 0))
    (triple_of_encoding (henc 1) (R.size 1) (hbnd 1))
    (triple_of_encoding (henc 2) (R.size 2) (hbnd 2))
    (havoid 0) (havoid 1) (havoid 2) hlin
  let encoded := ((((state.fixed.push (block a).vertices).push (block b).vertices).push
    (block c).vertices).push (block d).vertices)
  have hstateFixed : state.fixed = ((raw K).1.map block |>.map Block.vertices).toArray := by
    change (unionEdges ((raw K).1.map block ++ ((raw K).2 ++ xEdges).map block)).map
      (fun f => ⟨((raw K).1.map block |>.map Block.vertices).toArray, f, false⟩) =
        some state at hstate
    generalize hval : unionEdges ((raw K).1.map block ++ ((raw K).2 ++ xEdges).map block) =
      result at hstate
    cases result with
    | none => simp at hstate
    | some value =>
      have he := Option.some.inj hstate
      exact congrArg State.fixed he.symm
  have hprefixEq : state.fixed = ((fixedRows K).map fun t => maskOf (label P) t.1).toArray := by
    rw [hstateFixed, masks_eq_of_family_encoding (fixed_rows_encoding K)]
    simp [List.map_map, Function.comp_def, maskOf, enumerate, P]
  have hfit : encoded = (actual.map fun t => maskOf (label P) t.1).toArray := by
    apply Array.toList_inj.mp
    simp [encoded, hprefixEq, actual, S, ordinaryList, maskOf, a, b, c, d, enumerate]
    exact congrArg Block.vertices (block_eq_of_encoding hed)

  exact C00GeneralTransport.contradiction_of_colored_list D hcounts.2 (label P)
    actual hlen hN encoded hfit (C00W012FullOrdinary.normalized_color (raw_mem K) hstate hAdm)

theorem no_full_ordinary (D : Circumstances) (hc : colorSize D = 2) (hcounts : oneQuadThirteen D)
    (hlow : low D) (hwy : wCount D + yCount D = 3) (hy : yCount D = 0) : False := by
  obtain ⟨Q, hq, hf, hf2, w, hw, hwQ⟩ :=
    C00H3LowNoW.low_full_ordinary_quad_location D hc hcounts hlow hwy hy
  exact no_quad D hc hlow hwy hy hcounts Q hq hf hf2 hw hwQ

end C00H3FullFinish
end


open private Circumstances colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private coverageSize wCount yCount low from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  wCount D = 0 → yCount D = 3 → ¬ low D → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D → coverageSize D →
  wCount D = 3 → yCount D = 0 → ¬ low D → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 D hc hn hcover hsum hextreme
  by_cases hlow : low D
  · rcases hextreme with ⟨hw, _⟩ | ⟨_, hy⟩
    · exact C00H3LowNoW.no_low_no_W D hc hn hlow hsum hw
    · exact C00H3FullFinish.no_full_ordinary D hc hn hlow hsum hy
  · rcases hextreme with ⟨hw, hy⟩ | ⟨hw, hy⟩
    · exact h1 D hc hn hcover hw hy hlow
    · exact h2 D hc hn hcover hw hy hlow

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

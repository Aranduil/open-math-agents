import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1


namespace E19K7Core

open E19NineStar

abbrev Pt := Fin 12
abbrev Blk := Finset Pt
abbrev Spc := Finset Blk
abbrev Col7 := Fin 7

abbrev TriplesLocal (M : Spc) : Spc := M.filter fun a => 3 ≤ a.card
abbrev PairsLocal (M : Spc) : Spc := M.filter fun a => a.card = 2

lemma pair_other {e : Blk} (h2 : e.card = 2) {x : Pt} (hx : x ∈ e) :
    ∃ y : Pt, y ≠ x ∧ e = {x, y} := by
  have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hy' : y ∈ e.erase x := hy ▸ mem_singleton_self y
  refine ⟨y, (mem_erase.mp hy').1, ?_⟩
  ext v
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hv
    by_cases hvx : v = x
    · exact Or.inl hvx
    · right
      have : v ∈ e.erase x := mem_erase.mpr ⟨hvx, hv⟩
      rw [hy] at this
      exact mem_singleton.mp this
  · rintro (rfl | rfl)
    · exact hx
    · exact (mem_erase.mp hy').2

lemma pair_comm (u v : Pt) : ({u, v} : Blk) = {v, u} := by
  ext w; simp [or_comm]

lemma triples_complete {T : Spc} (hT : Packing T) :
    TriplesLocal (complete T) = T := by
  ext a
  simp only [TriplesLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨ha | ha, h3⟩
    · exact ha
    · have h2 := (mem_powersetCard.mp ha.1).2
      omega
  · intro ha
    exact ⟨Or.inl ha, by rw [Packing.size hT a ha]⟩

lemma mem_pairs_complete {T : Spc} (hT : Packing T) {u v : Pt} (huv : u ≠ v) :
    ({u, v} : Blk) ∈ PairsLocal (complete T) ↔ ∀ t ∈ T, ¬ (u ∈ t ∧ v ∈ t) := by
  simp only [PairsLocal, complete, mem_filter, mem_union]
  constructor
  · rintro ⟨hTmem | ⟨_, hmiss⟩, _⟩
    · have := Packing.size hT {u, v} hTmem
      rw [card_pair huv] at this
      omega
    · intro t ht ⟨hut, hvt⟩
      have hsubt : ({u, v} : Blk) ⊆ t := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact hmiss t ht hsubt
  · intro hmiss
    refine ⟨Or.inr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩, ?_⟩, card_pair huv⟩
    intro t ht hsub
    exact hmiss t ht ⟨hsub (mem_insert_self u {v}), hsub (mem_insert_of_mem (mem_singleton_self v))⟩

lemma complete_size {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, 2 ≤ a.card := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]; omega
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]

lemma complete_upper {T : Spc} (hT : Packing T) : ∀ a ∈ complete T, a.card ≤ 3 := by
  intro a ha
  rcases mem_union.mp ha with haT | haP
  · rw [Packing.size hT a haT]
  · rw [(mem_powersetCard.mp (mem_filter.mp haP).1).2]; omega

lemma complete_linear {T : Spc} (hT : Packing T) :
    ∀ a ∈ complete T, ∀ b ∈ complete T, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hne
  rcases mem_union.mp ha with haT | haP <;> rcases mem_union.mp hb with hbT | hbP
  · exact Packing.linear hT a haT b hbT hne
  · obtain ⟨hp1, hmiss⟩ := mem_filter.mp hbP
    have hcard : b.card = 2 := (mem_powersetCard.mp hp1).2
    by_contra! h2
    have heq : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hmiss a haT (heq ▸ inter_subset_left)
  · obtain ⟨hp1, hmiss⟩ := mem_filter.mp haP
    have hcard : a.card = 2 := (mem_powersetCard.mp hp1).2
    by_contra! h2
    have heq : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hmiss b hbT (heq ▸ inter_subset_right)
  · have hca : a.card = 2 := (mem_powersetCard.mp (mem_filter.mp haP).1).2
    have hcb : b.card = 2 := (mem_powersetCard.mp (mem_filter.mp hbP).1).2
    by_contra! h2
    have h1 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2' : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h1.symm.trans h2')

lemma complete_cover {T : Spc} :
    ∀ u v : Pt, u ≠ v → ∃ a ∈ complete T, u ∈ a ∧ v ∈ a := by
  intro u v huv
  by_cases hex : ∃ t ∈ T, ({u, v} : Blk) ⊆ t
  · obtain ⟨t, ht, hsub⟩ := hex
    exact ⟨t, mem_union_left _ ht, hsub (by simp), hsub (by simp)⟩
  · push Not at hex
    refine ⟨{u, v}, mem_union_right _ (mem_filter.mpr ⟨?_, hex⟩), by simp, by simp⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair huv⟩

lemma pair_deg_complete {T : Spc} (hT : Packing T) (v : Pt) :
    d (PairsLocal (complete T)) v + 2 * d T v = 11 := by
  have h := pair_degree_eq (complete_size hT) (complete_linear hT) complete_cover (complete_upper hT) v
  have ht : TriplesLocal (complete T) = T := triples_complete hT
  simpa only [PairsLocal, TriplesLocal, ht] using h

/-- Compatibility of a 7-color matching family `N : Col7 → Spc` with a proper 7-coloring `c` of `T`. -/
structure Compat7 (T : Spc) (c : ↑T → Col7) (N : Col7 → Spc) : Prop where
  sub : ∀ i, N i ⊆ PairsLocal (complete T)
  match_ : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoid : ∀ A : ↑T, ∀ e ∈ N (c A), Disjoint A.1 e
  disj : ∀ i j, i ≠ j → Disjoint (N i) (N j)

abbrev usedEdges (N : Col7 → Spc) : Spc := (univ : Finset Col7).biUnion N
abbrev degN (N : Col7 → Spc) (v : Pt) : ℕ := d (usedEdges N) v

/-- Bridge from `Compat7` with `degN N x ≥ 4` and `∀ y, d T y = 2 → degN N y ≥ 3`
to `SaturatedRecovery T` (using the star-forest theorem on `B₇ ⊆ {x} ∪ H`). -/
theorem recovery_of_compat7 {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7} (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Col7 → Spc} (hN : Compat7 T c N)
    (hdx : 4 ≤ degN N x) (hdR : ∀ y : Pt, d T y = 2 → 3 ≤ degN N y) :
    SaturatedRecovery T := by
  have htrip : TriplesLocal (complete T) = T := triples_complete hT
  have htrip_mem : ∀ a, a ∈ TriplesLocal (complete T) → a ∈ T := fun a ha => htrip ▸ ha
  let c' : ↑(TriplesLocal (complete T)) → Col7 := fun A => c ⟨A.1, htrip_mem A.1 A.2⟩
  have hc' : ∀ A B : ↑(TriplesLocal (complete T)), A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := by
    intro A B hne hmeet
    exact hc ⟨A.1, htrip_mem A.1 A.2⟩ ⟨B.1, htrip_mem B.1 B.2⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet
  let P := PairsLocal (complete T)
  let U := usedEdges N
  let E := P \ U
  have hU_sub : U ⊆ P := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hN.sub i hi
  have hsplit : ∀ v : Pt, d E v + degN N v = d P v := fun v => by
    have hsub : U.filter (fun e => v ∈ e) ⊆ P.filter (fun e => v ∈ e) :=
      filter_subset_filter _ hU_sub
    have h := card_sdiff_add_card_eq_card hsub
    have heq : (P.filter fun e => v ∈ e) \ (U.filter fun e => v ∈ e) = E.filter (fun e => v ∈ e) := by
      ext e; simp only [E, mem_sdiff, mem_filter]; tauto
    rw [heq] at h
    exact h
  have hdE_le5 : ∀ v : Pt, d E v ≤ 5 := by
    intro v
    have hsp := hsplit v
    have hpd := pair_deg_complete hT v
    change d P v + 2 * d T v = 11 at hpd
    by_cases hvx : v = x
    · subst hvx; omega
    · have hge1 := Packing.full hT v
      have hne1 : d T v ≠ 1 := fun h => hvx (huniq v h)
      by_cases hv2 : d T v = 2
      · have := hdR v hv2; omega
      · omega
  have hdE_R_lt5 : ∀ v : Pt, d T v = 2 → d E v ≤ 4 := by
    intro v hv2
    have hsp := hsplit v
    have hpd := pair_deg_complete hT v
    change d P v + 2 * d T v = 11 at hpd
    have := hdR v hv2
    omega
  refine ⟨7, by decide, c', N, hc', hN.sub, hN.match_, ?_, hN.disj, ?_, ?_⟩
  · intro A e he
    exact hN.avoid ⟨A.1, htrip_mem A.1 A.2⟩ e he
  · intro v
    change d E v ≤ 12 - 7
    have := hdE_le5 v; omega
  · intro W hW hWne
    -- Every hard edge inside W ⊆ B₇ must contain x!
    have hhard_has_x : ∀ e ∈ E,
        2 + ∑ v ∈ e, d T v ≤ 7 → e ⊆ W → x ∈ e := by
      intro e heE hhard heW
      have heP : e ∈ P := (mem_sdiff.mp heE).1
      have he2 : e.card = 2 := (mem_filter.mp heP).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < e.card)
      obtain ⟨v, hvu, heq⟩ := pair_other he2 hu
      by_contra hxe
      have hux : u ≠ x := fun h => hxe (heq ▸ by simp [h])
      have hvx : v ≠ x := fun h => hxe (heq ▸ by simp [h])
      have huW : u ∈ W := heW (heq ▸ by simp)
      have hvW : v ∈ W := heW (heq ▸ by simp)
      have hu5 : d E u = 5 := (mem_filter.mp (hW huW)).2
      have hv5 : d E v = 5 := (mem_filter.mp (hW hvW)).2
      have hdu_ge3 : 3 ≤ d T u := by
        have h1 := Packing.full hT u
        have hne1 : d T u ≠ 1 := fun h => hux (huniq u h)
        have hne2 : d T u ≠ 2 := fun h => by have := hdE_R_lt5 u h; omega
        omega
      have hdv_ge3 : 3 ≤ d T v := by
        have h1 := Packing.full hT v
        have hne1 : d T v ≠ 1 := fun h => hvx (huniq v h)
        have hne2 : d T v ≠ 2 := fun h => by have := hdE_R_lt5 v h; omega
        omega
      rw [heq, sum_pair hvu.symm] at hhard
      omega
    by_cases hW1 : W.card ≤ 1
    · obtain ⟨w, hw⟩ := hWne
      refine ⟨w, hw, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heE, _, heW, _⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        have := card_le_card heW
        omega
      change (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7).card ≤ 1
      rw [hsub]; simp
    · have hne_ex : (W.erase x).Nonempty := by
        rw [← card_pos]
        by_cases hxW : x ∈ W
        · rw [card_erase_of_mem hxW]; omega
        · rw [erase_eq_of_notMem hxW]; omega
      obtain ⟨w, hw_ex⟩ := hne_ex
      have hwx : w ≠ x := (mem_erase.mp hw_ex).1
      have hwW : w ∈ W := (mem_erase.mp hw_ex).2
      refine ⟨w, hwW, ?_⟩
      have hsub : (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7) ⊆ {{w, x}} := by
        intro e he
        obtain ⟨heE, hwe, heW, hhard⟩ := mem_filter.mp he
        have hxe := hhard_has_x e heE hhard heW
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heE).1).2
        have hsub2 : ({w, x} : Blk) ⊆ e := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have heq : ({w, x} : Blk) = e := eq_of_subset_of_card_le hsub2 (by rw [card_pair hwx, he2])
        exact mem_singleton.mpr heq.symm
      change (E.filter fun e => w ∈ e ∧ e ⊆ W ∧ 2 + ∑ v ∈ e, d T v ≤ 7).card ≤ 1
      exact (card_le_card hsub).trans (by simp)

/-- Defect-`d` Hall marriage theorem: if `∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card`,
then there is a `t`-subset `K ⊆ F` and an injection `f : ι → α` on `K` with `f i ∈ A i`. -/
theorem hall_defect {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Inhabited α]
    (F : Finset ι) (A : ι → Finset α) (t : ℕ) (ht : t ≤ F.card)
    (hhall : ∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card) :
    ∃ (K : Finset ι), K ⊆ F ∧ K.card = t ∧
      ∃ f : ι → α, Set.InjOn f (K : Set ι) ∧ ∀ i ∈ K, f i ∈ A i := by
  let d := F.card - t
  let A' : ↑F → Finset (α ⊕ Fin d) := fun i =>
    (A i.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hcond : ∀ s : Finset ↑F, s.card ≤ (s.biUnion A').card := by
    intro s
    let S : Finset ι := s.image Subtype.val
    have hSF : S ⊆ F := fun i hi => by obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact a.2
    have hScard : S.card = s.card := card_image_of_injective _ Subtype.val_injective
    by_cases hse : s = ∅
    · subst hse; simp
    · have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr hse
      have heq : s.biUnion A' =
          (S.biUnion A).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
        ext z
        simp only [mem_biUnion, A', S, mem_union, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, his, ⟨a, ha, rfl⟩ | ⟨k, rfl⟩⟩
          · exact Or.inl ⟨a, ⟨i.1, ⟨i, his, rfl⟩, ha⟩, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨a, ⟨j, ⟨i, his, rfl⟩, ha⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨i, his, Or.inl ⟨a, ha, rfl⟩⟩
          · obtain ⟨i, his⟩ := hsne
            exact ⟨i, his, Or.inr ⟨k, rfl⟩⟩
      rw [heq, card_union_of_disjoint]
      · rw [card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
        have := hhall S hSF
        omega
      · rw [disjoint_left]
        intro z hz1 hz2
        obtain ⟨a, _, rfl⟩ := mem_image.mp hz1
        obtain ⟨k, _, h⟩ := mem_image.mp hz2
        exact Sum.inl_ne_inr h.symm
  obtain ⟨g, hginj, hgam⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective A').mp hcond
  let K0 : Finset ↑F := univ.filter fun i => (g i).isLeft
  let K1 : Finset ↑F := univ.filter fun i => ¬ (g i).isLeft
  have hK1_le : K1.card ≤ d := by
    have hsub : K1.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hnl := (mem_filter.mp hi).2
      cases hg : g i with
      | inl a => rw [hg] at hnl; simp at hnl
      | inr k => exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hginj, card_image_of_injective _ Sum.inr_injective,
      card_univ, Fintype.card_fin] at h1
    exact h1
  have hK0_ge : t ≤ K0.card := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset ↑F)) (p := fun i => (g i).isLeft)
    change K0.card + K1.card = (univ : Finset ↑F).card at hsp
    rw [card_univ, Fintype.card_coe] at hsp
    omega
  obtain ⟨K', hK'K0, hK't⟩ := exists_subset_card_eq hK0_ge
  let K : Finset ι := K'.image Subtype.val
  have hKF : K ⊆ F := fun i hi => by obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact a.2
  have hKt : K.card = t := by rw [card_image_of_injective _ Subtype.val_injective, hK't]
  let f : ι → α := fun i =>
    if hi : i ∈ F then match g ⟨i, hi⟩ with | Sum.inl a => a | Sum.inr _ => default else default
  have hgl : ∀ i (hi : i ∈ K), g ⟨i, hKF hi⟩ = Sum.inl (f i) := fun i hi => by
    obtain ⟨a, haK', haeq⟩ := mem_image.mp hi
    have ha_eq : a = ⟨i, hKF hi⟩ := Subtype.ext haeq
    have hl : (g ⟨i, hKF hi⟩).isLeft := ha_eq ▸ (mem_filter.mp (hK'K0 haK')).2
    dsimp only [f]
    rw [dif_pos (hKF hi)]
    cases hg : g ⟨i, hKF hi⟩ with
    | inl v => simp
    | inr k => rw [hg] at hl; simp at hl
  refine ⟨K, hKF, hKt, f, ?_, ?_⟩
  · intro i hi j hj heq
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have hgi : g ⟨i, hKF hi'⟩ = g ⟨j, hKF hj'⟩ := by rw [hgl i hi', hgl j hj', heq]
    exact congrArg Subtype.val (hginj hgi)
  · intro i hi
    have hmem : Sum.inl (f i) ∈ A' ⟨i, hKF hi⟩ := hgl i hi ▸ hgam ⟨i, hKF hi⟩
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨a, ha, heq⟩ := mem_image.mp h1
      exact Sum.inl.inj heq ▸ ha
    · obtain ⟨k, _, heq⟩ := mem_image.mp h2
      exact absurd heq (Sum.inl_ne_inr.symm)

/-- Triples of color `i`. -/
abbrev colClass {T : Spc} (c : ↑T → Col7) (i : Col7) : Spc :=
  (T.attach.filter fun A => c A = i).image Subtype.val

/-- Vertices covered by triples of color `i`. -/
abbrev covV {T : Spc} (c : ↑T → Col7) (i : Col7) : Blk :=
  (colClass c i).biUnion id

/-- Vertices uncovered by triples of color `i`. -/
abbrev uncV {T : Spc} (c : ↑T → Col7) (i : Col7) : Blk :=
  univ \ covV c i

/-- Pair-neighbors of `v` in `complete T`. -/
abbrev pNbr (T : Spc) (v : Pt) : Blk :=
  univ.filter fun w => w ≠ v ∧ ∀ t ∈ T, ¬ (v ∈ t ∧ w ∈ t)

/-- Free colors of `v` under `c`. -/
abbrev freeC {T : Spc} (c : ↑T → Col7) (v : Pt) : Finset Col7 :=
  univ.filter fun i => v ∈ uncV c i

lemma mem_colClass {T : Spc} {c : ↑T → Col7} {i : Col7} {t : Blk} :
    t ∈ colClass c i ↔ ∃ h : t ∈ T, c ⟨t, h⟩ = i := by
  simp only [colClass, mem_image, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hci, rfl⟩; exact ⟨ha, hci⟩
  · rintro ⟨ht, hci⟩; exact ⟨⟨t, ht⟩, hci, rfl⟩

lemma card_colClass {T : Spc} (c : ↑T → Col7) (i : Col7) :
    (colClass c i).card = (T.attach.filter fun A => c A = i).card :=
  card_image_of_injective _ Subtype.val_injective

lemma mem_covV {T : Spc} {c : ↑T → Col7} {i : Col7} {v : Pt} :
    v ∈ covV c i ↔ ∃ A : ↑T, c A = i ∧ v ∈ A.1 := by
  simp only [covV, mem_biUnion, id_eq, mem_colClass]
  constructor
  · rintro ⟨t, ⟨ht, hci⟩, hvt⟩; exact ⟨⟨t, ht⟩, hci, hvt⟩
  · rintro ⟨⟨t, ht⟩, hci, hvt⟩; exact ⟨t, ⟨ht, hci⟩, hvt⟩

lemma mem_uncV {T : Spc} {c : ↑T → Col7} {i : Col7} {v : Pt} :
    v ∈ uncV c i ↔ ∀ A : ↑T, c A = i → v ∉ A.1 := by
  simp [uncV, mem_sdiff]

lemma card_covV_le {T : Spc} (hT : Packing T) (c : ↑T → Col7) (i : Col7) :
    (covV c i).card ≤ 3 * (colClass c i).card := by
  calc
    (covV c i).card ≤ ∑ t ∈ colClass c i, t.card := card_biUnion_le
    _ = ∑ _t ∈ colClass c i, 3 := sum_congr rfl fun t ht =>
          Packing.size hT t (mem_colClass.mp ht).1
    _ = 3 * (colClass c i).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma card_uncV_ge6 {T : Spc} (hT : Packing T) {c : ↑T → Col7} {i : Col7}
    (h2 : (colClass c i).card ≤ 2) : 6 ≤ (uncV c i).card := by
  have h1 := card_covV_le hT c i
  rw [uncV, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

lemma card_uncV_ge9 {T : Spc} (hT : Packing T) {c : ↑T → Col7} {i : Col7}
    (h1 : (colClass c i).card ≤ 1) : 9 ≤ (uncV c i).card := by
  have h := card_covV_le hT c i
  rw [uncV, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- Linearity bound: for any `i ≠ j` with `|colClass c i| ≤ 2` and `|colClass c j| ≤ 2`,
`|covV c i ∩ covV c j| ≤ 4`, hence `8 ≤ |uncV c i ∪ uncV c j|`. -/
lemma card_uncV_union2_ge8 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {i j : Col7} (hij : i ≠ j)
    (hi : (colClass c i).card ≤ 2) (hj : (colClass c j).card ≤ 2) :
    8 ≤ (uncV c i ∪ uncV c j).card := by
  have hinter : (covV c i ∩ covV c j).card ≤ 4 := by
    have hsub : covV c i ∩ covV c j ⊆
        (colClass c i ×ˢ colClass c j).biUnion fun p => p.1 ∩ p.2 := by
      intro v hv
      obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
      obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hvi
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvj
      exact mem_biUnion.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, mem_inter.mpr ⟨hva, hvb⟩⟩
    calc
      (covV c i ∩ covV c j).card
          ≤ ((colClass c i ×ˢ colClass c j).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
      _ ≤ ∑ p ∈ colClass c i ×ˢ colClass c j, (p.1 ∩ p.2).card := card_biUnion_le
      _ ≤ ∑ _p ∈ colClass c i ×ˢ colClass c j, 1 := by
            apply sum_le_sum
            intro p hp
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            obtain ⟨haT, hca⟩ := mem_colClass.mp h1
            obtain ⟨hbT, hcb⟩ := mem_colClass.mp h2
            have hab : p.1 ≠ p.2 := by
              intro heq
              have hsubeq : (⟨p.1, haT⟩ : ↑T) = ⟨p.2, hbT⟩ := Subtype.ext heq
              exact hij (hca.symm.trans ((congrArg c hsubeq).trans hcb))
            exact Packing.linear hT p.1 haT p.2 hbT hab
      _ = (colClass c i).card * (colClass c j).card := by
            rw [sum_const, smul_eq_mul, mul_one, card_product]
      _ ≤ 2 * 2 := Nat.mul_le_mul hi hj
  have hcomp : univ \ (covV c i ∩ covV c j) = uncV c i ∪ uncV c j := by
    ext v; simp only [uncV, mem_sdiff, mem_univ, true_and, mem_inter, mem_union]; tauto
  rw [← hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- Linearity bound for 4 distinct paired colors: at most 2 vertices are covered in all 4 colors,
so `10 ≤ |(C.biUnion (uncV c))|`. -/
lemma card_uncV_union4_ge10 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {C : Finset Col7} (hC4 : C.card = 4) (hpair : ∀ i ∈ C, (colClass c i).card ≤ 2) :
    10 ≤ (C.biUnion (uncV c)).card := by
  let W : Blk := univ.filter fun v => ∀ i ∈ C, v ∈ covV c i
  have hcomp : univ \ W = C.biUnion (uncV c) := by
    ext v
    simp only [W, uncV, mem_sdiff, mem_univ, true_and, mem_filter, mem_biUnion]
    push Not
    rfl
  suffices hW2 : W.card ≤ 2 by
    rw [← hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  by_contra! hW3
  obtain ⟨S, hSW, hS3⟩ := exists_subset_card_eq hW3
  -- For each color i ∈ C, ≤ 2 triples cover all 3 points of S, so by pigeonhole some triple in colClass c i
  -- contains ≥ 2 points of S, yielding an injective map C → S.powersetCard 2 (card 3), impossible since 4 > 3!
  have hex : ∀ i ∈ C, ∃ p ∈ S.powersetCard 2, ∃ t ∈ colClass c i, p ⊆ t := by
    intro i hi
    have hcovS : S ⊆ (colClass c i).biUnion fun t => t ∩ S := by
      intro v hv
      have hvi : v ∈ covV c i := (mem_filter.mp (hSW hv)).2 i hi
      obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hvi
      exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hvt, hv⟩⟩
    have hsum : 3 ≤ ∑ t ∈ colClass c i, (t ∩ S).card := by
      have h3 : S.card = 3 := hS3
      rw [← h3]
      exact (card_le_card hcovS).trans card_biUnion_le
    have hgt1 : ∃ t ∈ colClass c i, 2 ≤ (t ∩ S).card := by
      by_contra! hall
      have hle : ∑ t ∈ colClass c i, (t ∩ S).card ≤ ∑ _t ∈ colClass c i, 1 :=
        sum_le_sum fun t ht => Nat.le_of_lt_succ (hall t ht)
      rw [sum_const, smul_eq_mul, mul_one] at hle
      have := hpair i hi
      omega
    obtain ⟨t, ht, h2⟩ := hgt1
    obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq h2
    exact ⟨p, mem_powersetCard.mpr ⟨hp.trans inter_subset_right, hp2⟩, t, ht, hp.trans inter_subset_left⟩
  choose f hfP ht ht_col hsub using hex
  have hinj : Set.InjOn (fun i => if hi : i ∈ C then f i hi else ∅) (C : Set Col7) := by
    intro i hi j hj heq
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    simp only [dif_pos hi', dif_pos hj'] at heq
    by_contra hij
    obtain ⟨haT, hca⟩ := mem_colClass.mp (ht_col i hi')
    obtain ⟨hbT, hcb⟩ := mem_colClass.mp (ht_col j hj')
    have hne : ht i hi' ≠ ht j hj' := by
      intro heqt
      exact hij (hca.symm.trans ((congrArg c (Subtype.ext heqt)).trans hcb))
    have hp_sub : f i hi' ⊆ ht i hi' ∩ ht j hj' :=
      subset_inter (hsub i hi') (heq ▸ hsub j hj')
    have h2 : 2 ≤ (ht i hi' ∩ ht j hj').card := by
      have := card_le_card hp_sub
      rwa [(mem_powersetCard.mp (hfP i hi')).2] at this
    have := Packing.linear hT (ht i hi') haT (ht j hj') hbT hne
    omega
  have hsubP : C.image (fun i => if hi : i ∈ C then f i hi else ∅) ⊆ S.powersetCard 2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    rw [dif_pos hi]
    exact hfP i hi
  have hc := card_le_card hsubP
  rw [card_image_of_injOn hinj, card_powersetCard, hS3, hC4] at hc
  norm_num at hc

lemma card_freeC {T : Spc} {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) (v : Pt) :
    (freeC c v).card + d T v = 7 := by
  have hcov_card : (univ.filter fun i : Col7 => v ∈ covV c i).card = d T v := by
    have heq : (univ.filter fun i : Col7 => v ∈ covV c i) =
        (T.attach.filter fun A => v ∈ A.1).image c := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_covV, mem_image, mem_attach]
      constructor
      · rintro ⟨A, rfl, hv⟩; exact ⟨A, hv, rfl⟩
      · rintro ⟨A, hv, rfl⟩; exact ⟨A, rfl, hv⟩
    rw [heq, card_image_of_injOn]
    · have h1 : (T.attach.filter fun A => v ∈ A.1).card = ((T.attach.filter fun A => v ∈ A.1).image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      rw [h1]
      congr 1; ext t
      simp only [mem_image, mem_filter, mem_attach, true_and]
      exact ⟨by rintro ⟨⟨a, ha⟩, hva, rfl⟩; exact ⟨ha, hva⟩, fun ⟨ht, hvt⟩ => ⟨⟨t, ht⟩, hvt, rfl⟩⟩
    · intro A hA B hB heqc
      have hA' := (mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hB' := (mem_filter.mp (Finset.mem_coe.mp hB)).2
      by_contra hne
      exact hc A B hne ⟨v, mem_inter.mpr ⟨hA', hB'⟩⟩ heqc
  have hsp := card_filter_add_card_filter_not (s := (univ : Finset Col7)) (p := fun i => v ∈ uncV c i)
  have hnot : (univ.filter fun i : Col7 => ¬ v ∈ uncV c i) = univ.filter fun i : Col7 => v ∈ covV c i := by
    ext i; simp [uncV]
  rw [hnot, hcov_card, card_univ, Fintype.card_fin] at hsp
  exact hsp

lemma card_pNbr {T : Spc} (hT : Packing T) (v : Pt) :
    (pNbr T v).card + 2 * d T v = 11 := by
  have heq : (pNbr T v).card = d (PairsLocal (complete T)) v := by
    let f : Pt → Blk := fun w => {v, w}
    have hinj : Set.InjOn f (pNbr T v : Set Pt) := by
      intro w1 hw1 w2 hw2 hfeq
      have h1 : w1 ≠ v := (mem_filter.mp (Finset.mem_coe.mp hw1)).2.1
      have h2 : w2 ≠ v := (mem_filter.mp (Finset.mem_coe.mp hw2)).2.1
      have hfeq' : ({v, w1} : Blk) = {v, w2} := hfeq
      have hmem : w1 ∈ ({v, w2} : Blk) := hfeq' ▸ mem_insert_of_mem (mem_singleton_self w1)
      rcases mem_insert.mp hmem with h | h
      · exact (h1 h).elim
      · exact mem_singleton.mp h
    have himg : (pNbr T v).image f = (PairsLocal (complete T)).filter fun e => v ∈ e := by
      ext e
      simp only [mem_image, mem_filter, pNbr, mem_univ, true_and, f]
      constructor
      · rintro ⟨w, ⟨hwv, hmiss⟩, rfl⟩
        have hP := (mem_pairs_complete hT hwv.symm).mpr hmiss
        exact ⟨mem_filter.mp hP, mem_insert_self v {w}⟩
      · rintro ⟨heP, hve⟩
        have heP' : e ∈ PairsLocal (complete T) := mem_filter.mpr heP
        obtain ⟨w, hwv, rfl⟩ := pair_other heP.2 hve
        exact ⟨w, ⟨hwv, (mem_pairs_complete hT hwv.symm).mp heP'⟩, rfl⟩
    rw [← card_image_of_injOn hinj, himg]
  rw [heq]
  exact pair_deg_complete hT v

/-- Empty `Compat7`. -/
lemma compat7_empty {T : Spc} (c : ↑T → Col7) : Compat7 T c (fun _ => ∅) :=
  ⟨fun _ => empty_subset _, fun _ _ ha => (notMem_empty _ ha).elim,
   fun _ _ he => (notMem_empty _ he).elim, fun _ _ _ => disjoint_empty_left _⟩

/-- Vertices already matched in color `i` of `N`. -/
abbrev usedV (N : Col7 → Spc) (i : Col7) : Blk := (N i).biUnion id

/-- Insert one edge `{u, v}` into color `i` of `N`. -/
def addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) : Col7 → Spc :=
  fun j => if j = i then insert ({u, v} : Blk) (N i) else N j

lemma compat7_addEdge {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {i : Col7} {u v : Pt}
    (huv : u ≠ v) (hp : v ∈ pNbr T u)
    (huU : u ∈ uncV c i) (hvU : v ∈ uncV c i)
    (huM : u ∉ usedV N i) (hvM : v ∉ usedV N i)
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    Compat7 T c (addEdge N i u v) := by
  have heP : ({u, v} : Blk) ∈ PairsLocal (complete T) :=
    (mem_pairs_complete hT huv).mpr (mem_filter.mp hp).2.2
  have hdisj_Ni : ∀ b ∈ N i, Disjoint ({u, v} : Blk) b := by
    intro b hb
    rw [disjoint_left]
    intro w hw hwb
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huM (mem_biUnion.mpr ⟨b, hb, hwb⟩)
    · exact hvM (mem_biUnion.mpr ⟨b, hb, hwb⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [addEdge]
    split_ifs with hji
    · exact insert_subset heP (hN.sub i)
    · exact hN.sub j
  · intro j a ha b hb hab
    dsimp only [addEdge] at ha hb
    split_ifs at ha hb with hji
    · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hdisj_Ni b hb'
      · exact (hdisj_Ni a ha').symm
      · exact hN.match_ i a ha' b hb' hab
    · exact hN.match_ j a ha b hb hab
  · intro A e he
    dsimp only [addEdge] at he
    split_ifs at he with hci
    · rcases mem_insert.mp he with rfl | he'
      · rw [disjoint_right]
        intro w hw hwA
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_uncV.mp huU A hci hwA
        · exact mem_uncV.mp hvU A hci hwA
      · exact hN.avoid A e (hci.symm ▸ he')
    · exact hN.avoid A e he
  · intro j1 j2 hne
    dsimp only [addEdge]
    split_ifs with h1 h2 h3
    · exact (hne (h1.trans h2.symm)).elim
    · rw [disjoint_insert_left]
      exact ⟨fun h => hnew (mem_biUnion.mpr ⟨j2, mem_univ _, h⟩), hN.disj i j2 (h1 ▸ hne)⟩
    · rw [disjoint_insert_right]
      exact ⟨fun h => hnew (mem_biUnion.mpr ⟨j1, mem_univ _, h⟩), hN.disj j1 i (by intro heq; exact hne (heq.trans h3.symm))⟩
    · exact hN.disj j1 j2 hne

lemma usedEdges_addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) :
    usedEdges (addEdge N i u v) = insert ({u, v} : Blk) (usedEdges N) := by
  ext e
  simp only [usedEdges, addEdge, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hji
    · rcases mem_insert.mp hj with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr ⟨i, h'⟩
    · exact Or.inr ⟨j, hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨i, by simp⟩
    · refine ⟨j, ?_⟩
      split_ifs with hji
      · exact mem_insert_of_mem (hji ▸ hj)
      · exact hj

lemma degN_addEdge_le (N : Col7 → Spc) (i : Col7) (u v w : Pt) :
    degN N w ≤ degN (addEdge N i u v) w := by
  unfold degN d
  rw [usedEdges_addEdge]
  exact card_le_card (filter_subset_filter _ (subset_insert _ _))

lemma degN_addEdge_inc (N : Col7 → Spc) (i : Col7) {u v : Pt}
    (hnew : ({u, v} : Blk) ∉ usedEdges N) :
    degN (addEdge N i u v) u = degN N u + 1 ∧ degN (addEdge N i u v) v = degN N v + 1 := by
  constructor <;> {
    unfold degN d
    rw [usedEdges_addEdge, filter_insert]
    simp only [mem_insert, mem_singleton, true_or, or_true, ↓reduceIte]
    rw [card_insert_of_notMem (fun h => hnew (mem_filter.mp h).1)]
  }

/-- Insert a star `{{u, f i} | i ∈ K}` into `N` across colors `K`. -/
def addStar (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) : Col7 → Spc :=
  fun i => if i ∈ K then insert ({u, f i} : Blk) (N i) else N i

lemma compat7_addStar {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {u : Pt} {K : Finset Col7} {f : Col7 → Pt}
    (hinj : Set.InjOn f (K : Set Col7))
    (hp : ∀ i ∈ K, f i ∈ pNbr T u)
    (huU : ∀ i ∈ K, u ∈ uncV c i) (hfU : ∀ i ∈ K, f i ∈ uncV c i)
    (huM : ∀ i ∈ K, u ∉ usedV N i) (hfM : ∀ i ∈ K, f i ∉ usedV N i)
    (hnew : ∀ i ∈ K, ({u, f i} : Blk) ∉ usedEdges N) :
    Compat7 T c (addStar N u K f) := by
  have hfne : ∀ i ∈ K, u ≠ f i := fun i hi => (mem_filter.mp (hp i hi)).2.1.symm
  have heP : ∀ i ∈ K, ({u, f i} : Blk) ∈ PairsLocal (complete T) := fun i hi =>
    (mem_pairs_complete hT (hfne i hi)).mpr (mem_filter.mp (hp i hi)).2.2
  have hdisj_Ni : ∀ i ∈ K, ∀ b ∈ N i, Disjoint ({u, f i} : Blk) b := by
    intro i hi b hb
    rw [disjoint_left]
    intro w hw hwb
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huM i hi (mem_biUnion.mpr ⟨b, hb, hwb⟩)
    · exact hfM i hi (mem_biUnion.mpr ⟨b, hb, hwb⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [addStar]
    split_ifs with hi
    · exact insert_subset (heP i hi) (hN.sub i)
    · exact hN.sub i
  · intro i a ha b hb hab
    dsimp only [addStar] at ha hb
    split_ifs at ha hb with hi
    · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hdisj_Ni i hi b hb'
      · exact (hdisj_Ni i hi a ha').symm
      · exact hN.match_ i a ha' b hb' hab
    · exact hN.match_ i a ha b hb hab
  · intro A e he
    dsimp only [addStar] at he
    split_ifs at he with hi
    · rcases mem_insert.mp he with rfl | he'
      · rw [disjoint_right]
        intro w hw hwA
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_uncV.mp (huU (c A) hi) A rfl hwA
        · exact mem_uncV.mp (hfU (c A) hi) A rfl hwA
      · exact hN.avoid A e he'
    · exact hN.avoid A e he
  · intro i j hij
    dsimp only [addStar]
    split_ifs with hi hj hj2
    · rw [disjoint_insert_left, disjoint_insert_right]
      refine ⟨?_, ?_, hN.disj i j hij⟩
      · intro h
        rcases mem_insert.mp h with heq | hmem
        · have hfi : f i ∈ ({u, f j} : Blk) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hfi with he1 | he2
          · exact hfne i hi he1.symm
          · exact hij (hinj hi hj (mem_singleton.mp he2))
        · exact hnew i hi (mem_biUnion.mpr ⟨j, mem_univ _, hmem⟩)
      · exact fun h => hnew j hj (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
    · rw [disjoint_insert_left]
      exact ⟨fun h => hnew i hi (mem_biUnion.mpr ⟨j, mem_univ _, h⟩), hN.disj i j hij⟩
    · rw [disjoint_insert_right]
      exact ⟨fun h => hnew j hj2 (mem_biUnion.mpr ⟨i, mem_univ _, h⟩), hN.disj i j hij⟩
    · exact hN.disj i j hij

lemma degN_addStar_le (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) (w : Pt) :
    degN N w ≤ degN (addStar N u K f) w := by
  unfold degN d
  apply card_le_card
  apply filter_subset_filter
  intro e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
  dsimp only [addStar]
  split_ifs
  · exact mem_insert_of_mem hi
  · exact hi

lemma degN_addStar_u (N : Col7 → Spc) {u : Pt} {K : Finset Col7} {f : Col7 → Pt}
    (hinj : Set.InjOn f (K : Set Col7))
    (hfne : ∀ i ∈ K, u ≠ f i)
    (hnew : ∀ i ∈ K, ({u, f i} : Blk) ∉ usedEdges N) :
    degN (addStar N u K f) u = degN N u + K.card := by
  have heq : (usedEdges (addStar N u K f)).filter (fun e => u ∈ e) =
      (usedEdges N).filter (fun e => u ∈ e) ∪ K.image (fun i => ({u, f i} : Blk)) := by
    ext e
    simp only [usedEdges, addStar, mem_filter, mem_biUnion, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro ⟨⟨i, hi⟩, hue⟩
      split_ifs at hi with hiK
      · rcases mem_insert.mp hi with rfl | hi'
        · exact Or.inr ⟨i, hiK, rfl⟩
        · exact Or.inl ⟨⟨i, hi'⟩, hue⟩
      · exact Or.inl ⟨⟨i, hi⟩, hue⟩
    · rintro (⟨⟨i, hi⟩, hue⟩ | ⟨i, hiK, rfl⟩)
      · refine ⟨⟨i, ?_⟩, hue⟩
        split_ifs
        · exact mem_insert_of_mem hi
        · exact hi
      · exact ⟨⟨i, by simp [hiK]⟩, by simp⟩
  unfold degN d
  rw [heq, card_union_of_disjoint]
  · rw [card_image_of_injOn]
    intro i hi j hj heq2
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have heq2' : ({u, f i} : Blk) = {u, f j} := heq2
    have hfi : f i ∈ ({u, f j} : Blk) := heq2' ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hfi with h1 | h2
    · exact (hfne i hi' h1.symm).elim
    · exact hinj hi hj (mem_singleton.mp h2)
  · rw [disjoint_right]
    intro e he hmem
    obtain ⟨i, hiK, rfl⟩ := mem_image.mp he
    exact hnew i hiK (mem_filter.mp hmem).1

/-- Universal Step 4 Hall lemma for `x` in `F ⊆ freeC c x` (paired colors):
if `F.card = 6 - r2` (`1 ≤ r2 ≤ 3`), `B` is the excluded set of size `3 + r2` (`x ∈ B`),
and `used : Col7 → Blk` has `∑ i ∈ F, (used i).card ≤ 5 - r2`,
then `x` has a `(4 - r2)`-edge matching in `F` to `(uncV c i \ B) \ used i`. -/
theorem step4_hall_x {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    {F : Finset Col7} {r2 : ℕ} (hr2_lo : 1 ≤ r2) (hr2_hi : r2 ≤ 3)
    (hFcard : F.card = 6 - r2)
    (hpair : ∀ i ∈ F, (colClass c i).card ≤ 2)
    {B : Blk} (hBcard : B.card ≤ 3 + r2)
    (used : Col7 → Blk) (hE : ∑ i ∈ F, (used i).card ≤ 5 - r2) :
    ∃ (K : Finset Col7), K ⊆ F ∧ K.card = 4 - r2 ∧
      ∃ f : Col7 → Pt, Set.InjOn f (K : Set Col7) ∧
        ∀ i ∈ K, f i ∈ (uncV c i \ B) \ used i := by
  let A : Col7 → Blk := fun i => (uncV c i \ B) \ used i
  apply hall_defect F A (4 - r2) (by omega)
  intro S hSF
  by_cases hS2 : S.card ≤ 2
  · omega
  by_contra! hbad
  -- Let U_A := S.biUnion A; we have U_A.card + 2 < S.card (since F.card - (4 - r2) = 2)
  have hA_le : (S.biUnion A).card + 3 ≤ S.card := by omega
  have hS_le : S.card ≤ 5 := by have := card_le_card hSF; omega
  have hES : ∑ i ∈ S, (used i).card ≤ 5 - r2 :=
    (sum_le_sum_of_subset hSF).trans hE
  by_cases hS3 : S.card = 3
  · -- S.card = 3, U_A = ∅, so for every i ∈ S, uncV c i \ B ⊆ used i
    have hA0 : S.biUnion A = ∅ := card_eq_zero.mp (by omega)
    have hsub_u : ∀ i ∈ S, uncV c i \ B ⊆ used i := by
      intro i hi v hv
      by_contra hvu
      have hvA : v ∈ S.biUnion A := mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hv, hvu⟩⟩
      rw [hA0] at hvA; exact notMem_empty v hvA
    -- For every pair i ≠ j in S: |(uncV c i ∪ uncV c j) \ B| ≥ 8 - (3 + r2) = 5 - r2
    have hpair_sum : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        5 - r2 ≤ (used i).card + (used j).card := by
      intro i hi j hj hij
      have h8 := card_uncV_union2_ge8 hT hij (hpair i (hSF hi)) (hpair j (hSF hj))
      have hsub : (uncV c i ∪ uncV c j) \ B ⊆ used i ∪ used j := by
        intro v hv
        obtain ⟨huv, hvB⟩ := mem_sdiff.mp hv
        rcases mem_union.mp huv with h1 | h2
        · exact mem_union_left _ (hsub_u i hi (mem_sdiff.mpr ⟨h1, hvB⟩))
        · exact mem_union_right _ (hsub_u j hj (mem_sdiff.mpr ⟨h2, hvB⟩))
      have h1 : 8 - (3 + r2) ≤ ((uncV c i ∪ uncV c j) \ B).card := by
        have := card_sdiff_add_card_inter (uncV c i ∪ uncV c j) B
        have := card_le_card (inter_subset_right : (uncV c i ∪ uncV c j) ∩ B ⊆ B)
        omega
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      omega
    obtain ⟨i1, i2, i3, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
    have hsum_eq : ∑ i ∈ S, (used i).card = (used i1).card + (used i2).card + (used i3).card := by
      rw [hSeq, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]; omega
    have p12 := hpair_sum i1 (hSeq ▸ by simp) i2 (hSeq ▸ by simp) h12
    have p13 := hpair_sum i1 (hSeq ▸ by simp) i3 (hSeq ▸ by simp) h13
    have p23 := hpair_sum i2 (hSeq ▸ by simp) i3 (hSeq ▸ by simp) h23
    omega
  by_cases hS4 : S.card = 4
  · -- S.card = 4: |(S.biUnion (uncV c)) \ B| ≥ 10 - (3 + r2) = 7 - r2,
    -- while (S.biUnion (uncV c)) \ B ⊆ S.biUnion A ∪ S.biUnion used has card ≤ 1 + (5 - r2) = 6 - r2!
    have h10 := card_uncV_union4_ge10 hT hS4 (fun i hi => hpair i (hSF hi))
    have hsub : (S.biUnion (uncV c)) \ B ⊆ S.biUnion A ∪ S.biUnion used := by
      intro v hv
      obtain ⟨hvu, hvB⟩ := mem_sdiff.mp hv
      obtain ⟨i, hiS, hvi⟩ := mem_biUnion.mp hvu
      by_cases hvu' : v ∈ used i
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiS, hvu'⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hiS, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvi, hvB⟩, hvu'⟩⟩)
    have h1 : 10 - (3 + r2) ≤ ((S.biUnion (uncV c)) \ B).card := by
      have := card_sdiff_add_card_inter (S.biUnion (uncV c)) B
      have := card_le_card (inter_subset_right : (S.biUnion (uncV c)) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    omega
  · -- S.card = 5 (forces r2 = 1, hES ≤ 4): drop a color i* with used i* ≠ ∅ (or any color if all empty)!
    have hS5 : S.card = 5 := by omega
    have hr2_1 : r2 = 1 := by have := card_le_card hSF; omega
    have hex_S' : ∃ S' ⊆ S, S'.card = 4 ∧ ∑ i ∈ S', (used i).card ≤ 3 := by
      by_cases hall0 : ∀ i ∈ S, (used i).card = 0
      · obtain ⟨i0, hi0⟩ := card_pos.mp (by omega : 0 < S.card)
        refine ⟨S.erase i0, erase_subset _ _, by rw [card_erase_of_mem hi0, hS5], ?_⟩
        rw [sum_eq_zero fun i hi => hall0 i (mem_of_mem_erase hi)]; omega
      · push Not at hall0
        obtain ⟨i0, hi0, hpos⟩ := hall0
        refine ⟨S.erase i0, erase_subset _ _, by rw [card_erase_of_mem hi0, hS5], ?_⟩
        have := add_sum_erase S (fun i => (used i).card) hi0
        omega
    obtain ⟨S', hS'S, hS'4, hES'⟩ := hex_S'
    have h10 := card_uncV_union4_ge10 hT hS'4 (fun i hi => hpair i (hSF (hS'S hi)))
    have hsub : (S'.biUnion (uncV c)) \ B ⊆ S.biUnion A ∪ S'.biUnion used := by
      intro v hv
      obtain ⟨hvu, hvB⟩ := mem_sdiff.mp hv
      obtain ⟨i, hiS', hvi⟩ := mem_biUnion.mp hvu
      by_cases hvu' : v ∈ used i
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiS', hvu'⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hS'S hiS', mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvi, hvB⟩, hvu'⟩⟩)
    have h1 : 10 - (3 + r2) ≤ ((S'.biUnion (uncV c)) \ B).card := by
      have := card_sdiff_add_card_inter (S'.biUnion (uncV c)) B
      have := card_le_card (inter_subset_right : (S'.biUnion (uncV c)) ∩ B ⊆ B)
      omega
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    omega

end E19K7Core


namespace E19M15Balanced

open E19NineStar E19K7Core

lemma mem_pNbr_x {T : Spc} {x : Pt} (hx : d T x = 1) {tx : Blk} (htxT : tx ∈ T) (hxtx : x ∈ tx)
    {v : Pt} (hv : v ∉ tx) : v ∈ pNbr T x := by
  have htx_uniq : ∀ t ∈ T, x ∈ t → t = tx := fun t ht hxt =>
    card_le_one.mp (le_of_eq hx) t (mem_filter.mpr ⟨ht, hxt⟩) tx (mem_filter.mpr ⟨htxT, hxtx⟩)
  refine mem_filter.mpr ⟨mem_univ _, fun h => hv (h ▸ hxtx), fun t ht ⟨hxt, hvt⟩ => ?_⟩
  exact hv (htx_uniq t ht hxt ▸ hvt)

lemma pNbr_symm {T : Spc} {u v : Pt} (h : v ∈ pNbr T u) : u ∈ pNbr T v := by
  obtain ⟨_, hvu, hmiss⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _, hvu.symm, fun t ht ⟨hvt, hut⟩ => hmiss t ht ⟨hut, hvt⟩⟩

lemma usedEdges_empty : usedEdges (fun _ => ∅) = ∅ := by
  ext e; simp [usedEdges]

lemma usedV_empty (j : Col7) : usedV (fun _ => ∅) j = ∅ := by
  ext w; simp [usedV]

lemma usedV_addEdge (N : Col7 → Spc) (i : Col7) (u v : Pt) (j : Col7) :
    usedV (addEdge N i u v) j = if j = i then insert u (insert v (usedV N j)) else usedV N j := by
  dsimp only [usedV, addEdge]
  split_ifs with hji
  · subst hji; ext w; simp only [mem_biUnion, id_eq, mem_insert]
    constructor
    · rintro ⟨a, rfl | ha, hwa⟩
      · rcases mem_insert.mp hwa with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.mp h))
      · exact Or.inr (Or.inr ⟨a, ha, hwa⟩)
    · rintro (hw | hw | ⟨a, ha, hwa⟩)
      · exact ⟨{u, v}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨{u, v}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨a, Or.inr ha, hwa⟩
  · rfl

lemma usedV_addStar (N : Col7 → Spc) (u : Pt) (K : Finset Col7) (f : Col7 → Pt) (j : Col7) :
    usedV (addStar N u K f) j = if j ∈ K then insert u (insert (f j) (usedV N j)) else usedV N j := by
  dsimp only [usedV, addStar]
  split_ifs with hj
  · ext w; simp only [mem_biUnion, id_eq, mem_insert]
    constructor
    · rintro ⟨a, rfl | ha, hwa⟩
      · rcases mem_insert.mp hwa with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.mp h))
      · exact Or.inr (Or.inr ⟨a, ha, hwa⟩)
    · rintro (hw | hw | ⟨a, ha, hwa⟩)
      · exact ⟨{u, f j}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨{u, f j}, Or.inl rfl, by simp [hw]⟩
      · exact ⟨a, Or.inr ha, hwa⟩
  · rfl

lemma not_mem_usedEdges_of_not_usedV {N : Col7 → Spc} {u v : Pt}
    (h : ∀ j : Col7, ({u, v} : Blk) ∉ N j) : ({u, v} : Blk) ∉ usedEdges N := by
  intro hm
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
  exact h j hj

end E19M15Balanced


namespace E19M14Color

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 := card_le_card hsub
  rw [card_pair huv] at h2
  have := hlin a ha b hb hne
  omega

private lemma block_inter_deg_eq {K : Space} (hlin : Linear K) {b : Block} (hb : b ∈ K) :
    ((K.erase b).filter fun a => (b ∩ a).Nonempty).card =
      ∑ v ∈ b, ((K.filter fun a => v ∈ a).card - 1) := by
  let S (v : Point) : Space := (K.erase b).filter fun a => v ∈ a
  have hpw : (b : Set Point).PairwiseDisjoint S := by
    intro u hu v hv huv
    change Disjoint (S u) (S v)
    rw [disjoint_left]
    intro a hau hav
    obtain ⟨haE, hua⟩ := mem_filter.mp hau
    obtain ⟨_, hva⟩ := mem_filter.mp hav
    obtain ⟨hne, haK⟩ := mem_erase.mp haE
    exact hne (pair_eq_block hlin huv haK hb hua hva hu hv)
  have hunion : b.biUnion S = (K.erase b).filter fun a => (b ∩ a).Nonempty := by
    ext a
    simp only [S, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨v, hvb, haE, hva⟩
      exact ⟨haE, v, mem_inter.mpr ⟨hvb, hva⟩⟩
    · rintro ⟨haE, v, hv⟩
      obtain ⟨hvb, hva⟩ := mem_inter.mp hv
      exact ⟨v, hvb, haE, hva⟩
  rw [← hunion, card_biUnion hpw]
  refine sum_congr rfl fun v hv => ?_
  have heq : S v = (K.filter fun a => v ∈ a).erase b := by
    ext a; simp only [S, mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb, hv⟩)]


private lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
    ∑ a ∈ K, (a ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  let KU := K.filter fun a => 2 ≤ (a ∩ U).card
  have hpw : (KU : Set Block).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ U).powersetCard 2) ((b ∩ U).powersetCard 2)
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
    have h2 : 2 ≤ (a ∩ b).card := hp2c ▸ card_le_card
      (subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left))
    have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsub : KU.biUnion (fun a => (a ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hpa
    exact mem_powersetCard.mpr ⟨h1.trans inter_subset_right, h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpw, card_powersetCard] at hcard
  have hsum : ∑ a ∈ K, (a ∩ U).card.choose 2 = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card := by
    calc ∑ a ∈ K, (a ∩ U).card.choose 2
        = ∑ a ∈ K, if 2 ≤ (a ∩ U).card then (a ∩ U).card.choose 2 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rfl
          · have : (a ∩ U).card < 2 := by omega
            interval_cases (a ∩ U).card <;> decide
      _ = ∑ a ∈ KU, (a ∩ U).card.choose 2 := (sum_filter _ _).symm
      _ = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card :=
          sum_congr rfl fun a _ => (card_powersetCard 2 _).symm
  rw [hsum]; exact hcard


private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

set_option maxHeartbeats 1200000 in
private lemma paired_coloring_of_no_violator (K : Space) (k : ℕ) (hK : K.card ≤ 2 * k)
    (hntv : ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 2 * k) :
    ∃ c3 : ↑K → Fin k,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin k, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 2 * k - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq; apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨k, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · exact hle1.trans (Nat.pos_of_ne_zero hU0)
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩; rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]; rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj; rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent := iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntvH := hntv H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v; rw [h] at h'; exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq2k : W ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq2k v < eq2k (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq2k (partner v) < eq2k v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h; have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps_k : reps.card = k := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin k := Finset.equivFinOfCardEq hreps_k
  let rep (v : W) : W := if eq2k v < eq2k (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin k := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two


private lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : Linear K) {U : Block} (hU : U.card ≤ 6) (hsub : K.biUnion id ⊆ U) :
    K.card ≤ 4 := by
  have hdeg2 : ∀ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 := by
    intro v hv
    let Sv := K.filter fun a => v ∈ a
    have hpw : (Sv : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
      intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v)
      rw [disjoint_left]; intro w hwa hwb
      exact hab (pair_eq_block hlin (mem_erase.mp hwa).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (mem_erase.mp hwa).2 (mem_filter.mp ha).2 (mem_erase.mp hwb).2 (mem_filter.mp hb).2)
    have hbi : Sv.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, hsub (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hwa).2⟩)⟩
    have h2s : 2 * Sv.card ≤ (U.erase v).card := by
      calc 2 * Sv.card = ∑ _a ∈ Sv, 2 := by simp [mul_comm]
        _ = ∑ a ∈ Sv, (a.erase v).card := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = (Sv.biUnion fun a => a.erase v).card := (card_biUnion hpw).symm
        _ ≤ (U.erase v).card := card_le_card hbi
    rw [card_erase_of_mem hv] at h2s; change Sv.card ≤ 2; omega
  have hsum : ∑ v ∈ U, (K.filter fun a => v ∈ a).card = 3 * K.card := by
    simp only [card_filter]; rw [sum_comm]
    calc ∑ a ∈ K, ∑ v ∈ U, (if v ∈ a then 1 else 0)
        = ∑ a ∈ K, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ a) = a := by
              ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_biUnion.mpr ⟨a, ha, h⟩), h⟩⟩
            rw [heq]
      _ = ∑ _a ∈ K, 3 := sum_congr rfl fun a ha => h3 a ha
      _ = 3 * K.card := by simp [mul_comm]
  have hle : ∑ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 * U.card := by
    calc _ ≤ ∑ _v ∈ U, 2 := sum_le_sum hdeg2
      _ = 2 * U.card := by simp [mul_comm]
  omega

private lemma two_disjoint_of_comp_gt_one {H : Space}
    (C : (disjGraph H).ConnectedComponent)
    (hgt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val).card) :
    ∃ a ∈ (univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val,
      ∃ b ∈ (univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val,
        Disjoint a b := by
  have hc_card : Fintype.card C.supp =
      ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C).image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    refine (card_bij (fun x hx => ⟨x, (mem_filter.mp hx).2⟩) ?_ ?_ ?_).symm
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := C.nonempty_supp
  obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
  change (disjGraph H).Adj a b.1 at hab
  exact ⟨a.1, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩,
    b.1.1, mem_image.mpr ⟨b.1, mem_filter.mpr ⟨mem_univ _, b.2⟩, rfl⟩,
    ((disjGraph_adj a b.1).mp hab).2⟩

set_option maxHeartbeats 1200000 in

private lemma two_non_singleton_comps_14 {H C₁ C₂ : Space}
    (hH14 : H.card = 14) (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H)
    (hC1sub : C₁ ⊆ H) (hC2sub : C₂ ⊆ H) (hdisj : Disjoint C₁ C₂)
    (hC1ge : 5 ≤ C₁.card) (hC2ge : 5 ≤ C₂.card) (hsum14 : C₁.card + C₂.card = 14)
    (hC1odd : Odd C₁.card)
    (hmeet : ∀ a ∈ C₁, ∀ b ∈ C₂, (a ∩ b).Nonempty)
    (hdisj1 : ∃ a ∈ C₁, ∃ b ∈ C₁, Disjoint a b)
    (hdisj2 : ∃ a ∈ C₂, ∃ b ∈ C₂, Disjoint a b) : False := by
  have hcase : (C₁.card = 7 ∧ C₂.card = 7) ∨ (C₁.card = 5 ∧ C₂.card = 9) ∨ (C₁.card = 9 ∧ C₂.card = 5) := by
    obtain ⟨k, hk⟩ := hC1odd; omega
  have h59 : ∀ (A B : Space), A ⊆ H → B ⊆ H → Disjoint A B → A.card = 5 → B.card = 9 →
      (∀ x ∈ A, ∀ y ∈ B, (x ∩ y).Nonempty) → (∃ a ∈ A, ∃ b ∈ A, Disjoint a b) → False := by
    intro A B hAsub hBsub hABdisj hA5 hB9 hABmeet ⟨a, haA, b, hbA, habDisj⟩
    have ha3 : a.card = 3 := h3 a (hAsub haA)
    have hb3 : b.card = 3 := h3 b (hAsub hbA)
    have habNe : a ≠ b := fun h => by
      subst h; have := disjoint_self.mp habDisj; rw [this] at ha3; simp at ha3
    have ht_inter (t : Block) (htB : t ∈ B) : (t ∩ a).card = 1 ∧ (t ∩ b).card = 1 := by
      have hne_a : t ≠ a := fun h => disjoint_left.mp hABdisj (h ▸ haA) htB
      have hne_b : t ≠ b := fun h => disjoint_left.mp hABdisj (h ▸ hbA) htB
      have h1a : 1 ≤ (t ∩ a).card := card_pos.mpr (by rw [inter_comm]; exact hABmeet a haA t htB)
      have h1b : 1 ≤ (t ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hABmeet b hbA t htB)
      have hle_a := hlin t (hBsub htB) a (hAsub haA) hne_a
      have hle_b := hlin t (hBsub htB) b (hAsub hbA) hne_b
      omega
    -- Every pair (x, y) ∈ a × b lies in a unique t ∈ B
    let fB : B → a ×ˢ b := fun t =>
      let hx := card_eq_one.mp (ht_inter t.1 t.2).1
      let hy := card_eq_one.mp (ht_inter t.1 t.2).2
      ⟨(hx.choose, hy.choose), mem_product.mpr
        ⟨(mem_inter.mp (hx.choose_spec ▸ mem_singleton_self _)).2,
         (mem_inter.mp (hy.choose_spec ▸ mem_singleton_self _)).2⟩⟩
    have hfB_mem (t : B) : (fB t).1.1 ∈ t.1 ∧ (fB t).1.2 ∈ t.1 := by
      dsimp only [fB]
      have hx := (card_eq_one.mp (ht_inter t.1 t.2).1).choose_spec
      have hy := (card_eq_one.mp (ht_inter t.1 t.2).2).choose_spec
      exact ⟨(mem_inter.mp (hx ▸ mem_singleton_self _)).1,
             (mem_inter.mp (hy ▸ mem_singleton_self _)).1⟩
    have hfB_ne (t : B) : (fB t).1.1 ≠ (fB t).1.2 := fun heq =>
      disjoint_left.mp habDisj (mem_product.mp (fB t).2).1 (heq ▸ (mem_product.mp (fB t).2).2)
    have hfB_inj : Function.Injective fB := by
      intro t1 t2 heq
      apply Subtype.ext
      have hp := congrArg Subtype.val heq
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      exact pair_eq_block hlin (hfB_ne t1) (hBsub t1.2) (hBsub t2.2)
        (hfB_mem t1).1 (hfB_mem t1).2 (h1 ▸ (hfB_mem t2).1) (h2 ▸ (hfB_mem t2).2)
    have hbij : Function.Bijective fB :=
      (Fintype.bijective_iff_injective_and_card fB).mpr
        ⟨hfB_inj, by simp only [Fintype.card_coe, card_product, hB9, ha3, hb3]⟩
    have hcovAB : ∀ x ∈ a, ∀ y ∈ b, ∃ t ∈ B, x ∈ t ∧ y ∈ t := by
      intro x hx y hy
      obtain ⟨t, ht⟩ := hbij.2 ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
      have h1 : (fB t).1.1 = x := congrArg (fun p : ↑(a ×ˢ b) => p.1.1) ht
      have h2 : (fB t).1.2 = y := congrArg (fun p : ↑(a ×ˢ b) => p.1.2) ht
      exact ⟨t.1, t.2, h1 ▸ (hfB_mem t).1, h2 ▸ (hfB_mem t).2⟩
    have hdeg_le3 (w : Point) (hw : w ∉ a) (hwb : w ∉ b) :
        (B.filter fun t => w ∈ t).card ≤ 3 := by
      let S := B.filter fun t => w ∈ t
      have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := hABmeet a haA t (mem_filter.mp ht).1
        exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      choose g hg using hpick
      let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hw (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [ha3] using Fintype.card_le_of_injective fn hinj
    have hdeg_avoid (w : Point) (hw : w ∉ a) (hwb : w ∉ b) (x : Point) (hx : x ∈ a) :
        (B.filter fun t => w ∈ t ∧ x ∉ t).card ≤ 2 := by
      let S := B.filter fun t => w ∈ t ∧ x ∉ t
      have hpick : ∀ t ∈ S, ∃ y ∈ a.erase x, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hABmeet a haA t (mem_filter.mp ht).1
        have hya := (mem_inter.mp hy).1; have hyt := (mem_inter.mp hy).2
        exact ⟨y, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ hyt), hya⟩, hyt⟩
      choose g hg using hpick
      let fn : S → ↑(a.erase x) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hw (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      have hle := Fintype.card_le_of_injective fn hinj
      simp only [Fintype.card_coe, card_erase_of_mem hx, ha3] at hle
      exact hle
    have hdeg_avoid_b (w : Point) (hw : w ∉ a) (hwb : w ∉ b) (y : Point) (hy : y ∈ b) :
        (B.filter fun t => w ∈ t ∧ y ∉ t).card ≤ 2 := by
      let S := B.filter fun t => w ∈ t ∧ y ∉ t
      have hpick : ∀ t ∈ S, ∃ z ∈ b.erase y, z ∈ t := fun t ht => by
        obtain ⟨z, hz⟩ := hABmeet b hbA t (mem_filter.mp ht).1
        have hzb := (mem_inter.mp hz).1; have hzt := (mem_inter.mp hz).2
        exact ⟨z, mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2.2 (h ▸ hzt), hzb⟩, hzt⟩
      choose g hg using hpick
      let fn : S → ↑(b.erase y) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ w := fun h => hwb (h ▸ mem_of_mem_erase (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2.1 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2.1
      have hle := Fintype.card_le_of_injective fn hinj
      simp only [Fintype.card_coe, card_erase_of_mem hy, hb3] at hle
      exact hle
    have hdeg_a (x : Point) (hx : x ∈ a) : (B.filter fun t => x ∈ t).card ≤ 3 := by
      let S := B.filter fun t => x ∈ t
      have hpick : ∀ t ∈ S, ∃ y ∈ b, y ∈ t := fun t ht => by
        obtain ⟨y, hy⟩ := hABmeet b hbA t (mem_filter.mp ht).1
        exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
      choose g hg using hpick
      let fn : S → b := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ x := fun h => disjoint_left.mp habDisj hx (h ▸ (hg t1.1 t1.2).1)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [hb3] using Fintype.card_le_of_injective fn hinj
    have hdeg_b (y : Point) (hy : y ∈ b) : (B.filter fun t => y ∈ t).card ≤ 3 := by
      let S := B.filter fun t => y ∈ t
      have hpick : ∀ t ∈ S, ∃ x ∈ a, x ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := hABmeet a haA t (mem_filter.mp ht).1
        exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      choose g hg using hpick
      let fn : S → a := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
      have hinj : Function.Injective fn := by
        intro t1 t2 heq; apply Subtype.ext
        have hgx : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
        have hne : g t1.1 t1.2 ≠ y := fun h => disjoint_left.mp habDisj (hg t1.1 t1.2).1 (h ▸ hy)
        exact pair_eq_block hlin hne (hBsub (mem_filter.mp t1.2).1) (hBsub (mem_filter.mp t2.2).1)
          (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hgx ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
      simpa [ha3] using Fintype.card_le_of_injective fn hinj
    -- Every u ∈ A \ {a, b} is disjoint from a ∪ b
    have hdisj_ab (u : Block) (hu : u ∈ A \ {a, b}) : Disjoint u (a ∪ b) := by
      obtain ⟨huA, hunot⟩ := mem_sdiff.mp hu
      have hua_ne : u ≠ a := fun h => hunot (by simp [h])
      have hub_ne : u ≠ b := fun h => hunot (by simp [h])
      have hnot_both : ¬ ((u ∩ a).Nonempty ∧ (u ∩ b).Nonempty) := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        obtain ⟨t, htB, hxt, hyt⟩ := hcovAB x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        have hxy : x ≠ y := fun h => disjoint_left.mp habDisj (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hy).2)
        have hut := pair_eq_block hlin hxy (hAsub huA) (hBsub htB)
          (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxt hyt
        exact disjoint_left.mp hABdisj huA (hut ▸ htB)
      rw [disjoint_left]
      intro z hzu hzab
      rcases mem_union.mp hzab with hza | hzb
      · have hub_emp : Disjoint u b := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
          exact fun hb => hnot_both ⟨⟨z, mem_inter.mpr ⟨hzu, hza⟩⟩, hb⟩
        have hua1 : (u ∩ a).card = 1 := by
          have h1 : 1 ≤ (u ∩ a).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hza⟩⟩
          have hle := hlin u (hAsub huA) a (hAsub haA) hua_ne
          omega
        have hu_sdiff : (u.erase z).card = 2 := by rw [card_erase_of_mem hzu, h3 u (hAsub huA)]
        have hsubB : B ⊆ (B.filter fun t => z ∈ t) ∪
            (u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t) := by
          intro t htB
          by_cases hzt : z ∈ t
          · exact mem_union_left _ (mem_filter.mpr ⟨htB, hzt⟩)
          · obtain ⟨w, hw⟩ := hABmeet u huA t htB
            obtain ⟨hwu, hwt⟩ := mem_inter.mp hw
            have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
            exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwz, hwu⟩, mem_filter.mpr ⟨htB, hwt, hzt⟩⟩)
        have hcardB := (card_le_card hsubB).trans (card_union_le _ _)
        have hbi : ((u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
          refine card_biUnion_le.trans ?_
          calc ∑ w ∈ u.erase z, (B.filter fun t => w ∈ t ∧ z ∉ t).card
              ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
                obtain ⟨hwz, hwu⟩ := mem_erase.mp hw
                have hwa : w ∉ a := fun h => by
                  have hsub2 : ({z, w} : Block) ⊆ u ∩ a :=
                    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzu, hza⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
                  have := card_le_card hsub2; rw [card_pair hwz.symm, hua1] at this; omega
                exact hdeg_avoid w hwa (disjoint_left.mp hub_emp hwu) z hza
            _ = 4 := by simp [hu_sdiff]
        have := hdeg_a z hza
        rw [hB9] at hcardB; omega
      · have hua_emp : Disjoint u a := by
          rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
          exact fun ha => hnot_both ⟨ha, ⟨z, mem_inter.mpr ⟨hzu, hzb⟩⟩⟩
        have hub1 : (u ∩ b).card = 1 := by
          have h1 : 1 ≤ (u ∩ b).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzu, hzb⟩⟩
          have hle := hlin u (hAsub huA) b (hAsub hbA) hub_ne
          omega
        have hu_sdiff : (u.erase z).card = 2 := by rw [card_erase_of_mem hzu, h3 u (hAsub huA)]
        have hsubB : B ⊆ (B.filter fun t => z ∈ t) ∪
            (u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t) := by
          intro t htB
          by_cases hzt : z ∈ t
          · exact mem_union_left _ (mem_filter.mpr ⟨htB, hzt⟩)
          · obtain ⟨w, hw⟩ := hABmeet u huA t htB
            obtain ⟨hwu, hwt⟩ := mem_inter.mp hw
            have hwz : w ≠ z := fun h => hzt (h ▸ hwt)
            exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwz, hwu⟩, mem_filter.mpr ⟨htB, hwt, hzt⟩⟩)
        have hcardB := (card_le_card hsubB).trans (card_union_le _ _)
        have hbi : ((u.erase z).biUnion (fun w => B.filter fun t => w ∈ t ∧ z ∉ t)).card ≤ 4 := by
          refine card_biUnion_le.trans ?_
          calc ∑ w ∈ u.erase z, (B.filter fun t => w ∈ t ∧ z ∉ t).card
              ≤ ∑ _w ∈ u.erase z, 2 := sum_le_sum fun w hw => by
                obtain ⟨hwz, hwu⟩ := mem_erase.mp hw
                have hwb : w ∉ b := fun h => by
                  have hsub2 : ({z, w} : Block) ⊆ u ∩ b :=
                    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzu, hzb⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩)⟩
                  have := card_le_card hsub2; rw [card_pair hwz.symm, hub1] at this; omega
                exact hdeg_avoid_b w (disjoint_left.mp hua_emp hwu) hwb z hzb
            _ = 4 := by simp [hu_sdiff]
        have := hdeg_b z hzb
        rw [hB9] at hcardB; omega
    -- Pick two distinct u₁, u₂ ∈ A \ {a, b}
    have hrem_card : (A \ {a, b}).card = 3 := by
      have hsub : ({a, b} : Space) ⊆ A := insert_subset_iff.mpr ⟨haA, singleton_subset_iff.mpr hbA⟩
      rw [card_sdiff_of_subset hsub, card_pair habNe, hA5]
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := one_lt_card.mp (by omega : 1 < (A \ {a, b}).card)
    have hd1 := hdisj_ab u₁ hu₁
    have hd2 := hdisj_ab u₂ hu₂
    -- Every t ∈ B has |t \ (a ∪ b)| = 1, and meets both u₁ and u₂ outside a ∪ b, so meets u₁ ∩ u₂!
    have hsubB : B ⊆ (u₁ ∩ u₂).biUnion (fun w => B.filter fun t => w ∈ t) := by
      intro t htB
      obtain ⟨w1, hw1⟩ := hABmeet u₁ (mem_sdiff.mp hu₁).1 t htB
      obtain ⟨w2, hw2⟩ := hABmeet u₂ (mem_sdiff.mp hu₂).1 t htB
      have hw1u1 := (mem_inter.mp hw1).1; have hw1t := (mem_inter.mp hw1).2
      have hw2u2 := (mem_inter.mp hw2).1; have hw2t := (mem_inter.mp hw2).2
      have hw1_not : w1 ∉ a ∪ b := disjoint_left.mp hd1 hw1u1
      have hw2_not : w2 ∉ a ∪ b := disjoint_left.mp hd2 hw2u2
      have hweq : w1 = w2 := by
        by_contra hne
        obtain ⟨x, hx⟩ := hABmeet a haA t htB
        obtain ⟨y, hy⟩ := hABmeet b hbA t htB
        have hxab : x ∈ a ∪ b := mem_union_left _ (mem_inter.mp hx).1
        have hyab : y ∈ a ∪ b := mem_union_right _ (mem_inter.mp hy).1
        have hxy : x ≠ y := fun h => disjoint_left.mp habDisj (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hy).1)
        have hsub4 : ({x, y, w1, w2} : Block) ⊆ t := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact (mem_inter.mp hx).2
          · exact (mem_inter.mp hy).2
          · exact hw1t
          · exact hw2t
        have h4 : ({x, y, w1, w2} : Block).card = 4 := by
          simp [card_insert_of_notMem, hxy, hne,
            show x ≠ w1 from fun h => hw1_not (h ▸ hxab),
            show x ≠ w2 from fun h => hw2_not (h ▸ hxab),
            show y ≠ w1 from fun h => hw1_not (h ▸ hyab),
            show y ≠ w2 from fun h => hw2_not (h ▸ hyab)]
        have := card_le_card hsub4
        rw [h4, h3 t (hBsub htB)] at this; omega
      subst hweq
      exact mem_biUnion.mpr ⟨w1, mem_inter.mpr ⟨hw1u1, hw2u2⟩, mem_filter.mpr ⟨htB, hw1t⟩⟩
    have hcardB := (card_le_card hsubB).trans card_biUnion_le
    have hbi : ∑ w ∈ u₁ ∩ u₂, (B.filter fun t => w ∈ t).card ≤ 3 := by
      calc ∑ w ∈ u₁ ∩ u₂, (B.filter fun t => w ∈ t).card
          ≤ ∑ _w ∈ u₁ ∩ u₂, 3 := sum_le_sum fun w hw => by
            have hwnot : w ∉ a ∪ b := disjoint_left.mp hd1 (mem_inter.mp hw).1
            exact hdeg_le3 w (fun h => hwnot (mem_union_left _ h)) (fun h => hwnot (mem_union_right _ h))
        _ = (u₁ ∩ u₂).card * 3 := by simp
        _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 (hlin u₁ (hAsub (mem_sdiff.mp hu₁).1) u₂ (hAsub (mem_sdiff.mp hu₂).1) hu12)
        _ = 3 := by decide
    rw [hB9] at hcardB; omega
  rcases hcase with ⟨h71, h72⟩ | ⟨h5, h9⟩ | ⟨h9, h5⟩
  · -- {7, 7}: 2 * 49 = 98 <= sum_{v in U} 2 * d1(v) * d2(v) <= 3 * 42 - 3 * |U| <= 96
    let U := H.biUnion id
    have hUge10 : 10 ≤ U.card := by
      by_contra! hU9
      have hp := sum_choose_two_triples_le hlin U
      have hsum : ∑ a ∈ H, (a ∩ U).card.choose 2 = 42 := by
        calc ∑ a ∈ H, (a ∩ U).card.choose 2
            = ∑ _a ∈ H, 3 := sum_congr rfl fun a ha => by
              have haU : a ⊆ U := fun x hx => mem_biUnion.mpr ⟨a, ha, hx⟩
              rw [inter_eq_left.mpr haU, h3 a ha]; rfl
          _ = 42 := by simp [hH14]
      rw [hsum] at hp
      have h36 : U.card.choose 2 ≤ 36 := by
        interval_cases h : U.card <;> decide
      omega
    have hdeg5 (v : Point) : deg H v ≤ 5 := by
      have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
      change deg H v * 2 ≤ 11 at this; omega
    have hsplit_deg (v : Point) : deg C₁ v + deg C₂ v ≤ deg H v := by
      have hsub : (C₁.filter fun a => v ∈ a) ∪ (C₂.filter fun a => v ∈ a) ⊆ H.filter fun a => v ∈ a :=
        union_subset (filter_subset_filter _ hC1sub) (filter_subset_filter _ hC2sub)
      have hdj : Disjoint (C₁.filter fun a => v ∈ a) (C₂.filter fun a => v ∈ a) :=
        disjoint_left.mpr fun a h1 h2 => disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint hdj]
      exact card_le_card hsub
    have hprod : C₁.card * C₂.card = ∑ v ∈ U, deg C₁ v * deg C₂ v := by
      have hpair : (C₁ ×ˢ C₂).card = ∑ v ∈ U, ((C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)).card := by
        have hpw : (U : Set Point).PairwiseDisjoint
            (fun v => (C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)) := by
          intro x _ y _ hxy
          change Disjoint _ _
          rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
          obtain ⟨ha1, hb1⟩ := mem_product.mp h1
          obtain ⟨ha2, hb2⟩ := mem_product.mp h2
          have hab := pair_eq_block hlin hxy (hC1sub (mem_filter.mp ha1).1) (hC2sub (mem_filter.mp hb1).1)
            (mem_filter.mp ha1).2 (mem_filter.mp ha2).2 (mem_filter.mp hb1).2 (mem_filter.mp hb2).2
          exact disjoint_left.mp hdisj (mem_filter.mp ha1).1 (hab ▸ (mem_filter.mp hb1).1)
        have hunion : U.biUnion (fun v => (C₁.filter fun a => v ∈ a) ×ˢ (C₂.filter fun b => v ∈ b)) = C₁ ×ˢ C₂ := by
          ext ⟨a, b⟩
          simp only [mem_biUnion, mem_product, mem_filter]
          constructor
          · rintro ⟨_, _, ⟨ha, _⟩, ⟨hb, _⟩⟩; exact ⟨ha, hb⟩
          · rintro ⟨ha, hb⟩
            obtain ⟨v, hv⟩ := hmeet a ha b hb
            exact ⟨v, mem_biUnion.mpr ⟨a, hC1sub ha, (mem_inter.mp hv).1⟩,
              ⟨ha, (mem_inter.mp hv).1⟩, ⟨hb, (mem_inter.mp hv).2⟩⟩
        rw [← hunion, card_biUnion hpw]
      rw [card_product] at hpair
      simpa only [card_product, deg] using hpair
    have hpt (v : Point) (hv : v ∈ U) : 2 * (deg C₁ v * deg C₂ v) + 3 ≤ 3 * deg H v := by
      have hpos : 1 ≤ deg H v := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
        exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
      have h5 := hdeg5 v
      have hs := hsplit_deg v
      have h1 : deg C₁ v ≤ 5 := by omega
      have h2 : deg C₂ v ≤ 5 := by omega
      interval_cases h1v : deg C₁ v <;> interval_cases h2v : deg C₂ v <;> omega
    have hsum_le := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← hprod, sum_const, smul_eq_mul, ← mul_sum] at hsum_le
    have hsumH : ∑ v ∈ U, deg H v = 3 * H.card := by
      have h1 : ∑ v ∈ U, deg H v = ∑ v : Point, deg H v := by
        refine sum_subset (subset_univ _) fun v _ hv => ?_
        apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]
        intro a ha; exact hv (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩)
      rw [h1]
      have h2 : ∑ v : Point, deg H v = ∑ a ∈ H, a.card := by
        simp only [deg, card_filter]; rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_; rw [← card_filter]; congr 1; ext v; simp
      rw [h2]; calc ∑ a ∈ H, a.card = ∑ _a ∈ H, 3 := sum_congr rfl h3
        _ = 3 * H.card := by simp [mul_comm]
    rw [hsumH, h71, h72, hH14] at hsum_le
    omega
  · exact h59 C₁ C₂ hC1sub hC2sub hdisj h5 h9 hmeet hdisj1
  · exact h59 C₂ C₁ hC2sub hC1sub hdisj.symm h5 h9 (fun x hx y hy => by rw [inter_comm]; exact hmeet y hy x hx) hdisj2

set_option maxHeartbeats 1200000 in
private lemma no_tutte_violator_14_of_no_ag23 {T : Space}
    (hT14 : T.card ≤ 14) (h3T : ∀ a ∈ T, a.card = 3) (hlinT : Linear T)
    (hnoag : ∀ K ⊆ T, K.card = 12 → ¬ (K.biUnion id).card ≤ 9)
    (H : Space) (hHT : H ⊆ T) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 14 := by
  have h3 : ∀ a ∈ H, a.card = 3 := fun a ha => h3T a (hHT ha)
  have hlin : Linear H := fun a ha b hb => hlinT a (hHT ha) b (hHT hb)
  have hH14 : H.card ≤ 14 := (card_le_card hHT).trans hT14
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card = Fintype.card C.supp := by
      intro C
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact Subtype.mk.inj h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_coe] at hfib
    calc ∑ C : Comp, Fintype.card C.supp
        = ∑ C : Comp, (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          Finset.sum_congr rfl fun C _ => (hsum_eq C).symm
      _ = H.card := hfib.symm
  have hodd_split : G.oddComponents.ncard = ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH7 : H.card ≤ 7
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]; omega
  by_contra hgt
  have heven : Even (H.card + G.oddComponents.ncard) := by
    rw [← hcard_split, hodd_split, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩ : Even 0) ?_
    intro C _
    rcases Nat.even_or_odd (Fintype.card C.supp) with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hod]; exact hod.add_odd odd_one
  have h16 : 16 ≤ H.card + G.oddComponents.ncard := by
    have h15 : 15 ≤ H.card + G.oddComponents.ncard := by rw [hG_eq]; omega
    rcases heven with ⟨m, hm⟩; omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C; rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne; rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2; have hyC2 := (Finset.mem_filter.mp hy).2
    have hxy_ne : x ≠ y := fun h => hne (hxC1 ▸ hyC2 ▸ h ▸ rfl)
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hadj : G.Adj x y := (disjGraph_adj x y).mpr ⟨hxy_ne, hdisj⟩
    exact hne (hxC1.symm.trans ((SimpleGraph.ConnectedComponent.sound
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans hyC2))
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    rw [hodd_split, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => by rw [hcFin_card]
  have hdeg (v : Point) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this; omega
  have hsingle (C : Comp) (hC : (cFin C).card = 1) (d : ℕ)
      (hd : ∀ v, (H.filter fun b => v ∈ b).card ≤ d) : H.card - 1 ≤ 3 * (d - 1) := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have hbH := hcFin_sub C hb
    have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
      intro a ha
      let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
      have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : C ≠ G.connectedComponentMk A := by
        intro heq
        have hsub : ({a, b} : Space) ⊆ cFin C := by
          rw [heq] at hb ⊢; exact insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hb⟩
        have := card_le_card hsub; rw [card_pair (mem_erase.mp ha).1, hC] at this; omega
      exact hcFin_meet C _ hne b hb a haC
    have heq : (H.erase b).filter (fun a => (b ∩ a).Nonempty) = H.erase b := filter_true_of_mem hmeet
    have hcount := block_inter_deg_eq hlin hbH
    rw [heq, card_erase_of_mem hbH] at hcount
    calc H.card - 1 = ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := hcount
      _ ≤ ∑ _v ∈ b, (d - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hd v) 1
      _ = 3 * (d - 1) := by simp [h3 b hbH]
  have hlarge (d : ℕ) (hd : ∀ C ∈ oddComps, d ≤ (cFin C).card) : d * oddComps.card ≤ H.card := by
    calc d * oddComps.card = ∑ _C ∈ oddComps, d := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hd
      _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := by simpa only [hcFin_card] using hcard_split
  have hodd3 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 3 ≤ (cFin C).card := by
    obtain ⟨i, hi⟩ := (mem_filter.mp hC).2; omega
  have houtside (C : Comp) (hn : 1 < (cFin C).card) : H.card - (cFin C).card ≤ 9 := by
    have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [hcFin_card] at hn)
    obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
    change G.Adj a b.1 at hab
    have hbound := E19Wave5.adj_card_mul_ge_outside H hlin C (A := ⟨a, ha⟩) (B := b) hab
    change H.card - Fintype.card C.supp ≤ a.1.card * b.1.1.card at hbound
    rw [← hcFin_card C, h3 a.1 a.2, h3 b.1.1 b.1.2] at hbound; exact hbound
  -- Case 1: H.card <= 12
  by_cases hH12 : H.card ≤ 12
  · have hncomp : 4 ≤ Fintype.card Comp := by
      have := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at this; omega
    have hdeg3 (v : Point) : (H.filter fun b => v ∈ b).card ≤ 3 := by
      by_contra hv
      let star := H.filter fun b => v ∈ b
      have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) (S : Space) (hS : S ⊆ star)
          (hm : ∀ a ∈ S, (a ∩ B).Nonempty) : S.card ≤ (B ∩ S.biUnion id).card := by
        choose p hp using hm
        let f : S → ↑(B ∩ S.biUnion id) := fun a => ⟨p a.1 a.2, mem_inter.mpr
          ⟨(mem_inter.mp (hp a.1 a.2)).2, mem_biUnion.mpr ⟨a.1, a.2, (mem_inter.mp (hp a.1 a.2)).1⟩⟩⟩
        have hf : Function.Injective f := by
          intro a b hab; apply Subtype.ext
          have heq : p a.1 a.2 = p b.1 b.2 := congrArg Subtype.val hab
          have hva := (mem_filter.mp (hS a.2)).2; have hvb := (mem_filter.mp (hS b.2)).2
          have hpa := mem_inter.mp (hp a.1 a.2); have hpb := mem_inter.mp (hp b.1 b.2)
          exact pair_eq_block hlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
            (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1 hpa.1 hva (heq ▸ hpb.1) hvb
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
      have hhit (C : Comp) : ∃ a ∈ cFin C, v ∈ a := by
        by_contra hC
        obtain ⟨B, hB⟩ := C.nonempty_supp
        have hBC : B.1 ∈ cFin C := mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
        have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
        have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
          let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ C (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩) a hAC B.1 hBC
        have := (hstar B.1 B.2 hvB star (Subset.refl _) hm).trans (card_le_card inter_subset_left)
        rw [h3 B.1 B.2] at this; exact hv this
      have hcover (B : Block) (hBH : B ∈ H) (hvB : v ∉ B) :
          Fintype.card Comp ≤ 4 ∧ (star \ cFin (G.connectedComponentMk (⟨B, hBH⟩ : ↑H))).card = 3 ∧
            B ⊆ (star \ cFin (G.connectedComponentMk (⟨B, hBH⟩ : ↑H))).biUnion id := by
        let C₀ : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
        have hBC : B ∈ cFin C₀ := mem_image.mpr ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        let other := (univ : Finset Comp).erase C₀
        let S := star \ cFin C₀
        have chooseStar (C : other) : ∃ a ∈ S, a ∈ cFin C.1 := by
          obtain ⟨a, haC, hva⟩ := hhit C.1; have hn := (mem_erase.mp C.2).1
          exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
            fun ha₀ => disjoint_left.mp (hcFin_disj _ _ hn) haC ha₀⟩, haC⟩
        let f : other → S := fun C => ⟨(chooseStar C).choose, (chooseStar C).choose_spec.1⟩
        have hf : Function.Injective f := by
          intro C D heq; apply Subtype.ext; by_contra hn
          have he : (chooseStar C).choose = (chooseStar D).choose := congrArg Subtype.val heq
          exact disjoint_left.mp (hcFin_disj _ _ hn) (chooseStar C).choose_spec.2 (he ▸ (chooseStar D).choose_spec.2)
        have hother : other.card ≤ S.card := by simpa using Fintype.card_le_of_injective f hf
        have hother_card : other.card = Fintype.card Comp - 1 := by
          change ((univ : Finset Comp).erase C₀).card = _; rw [card_erase_of_mem (mem_univ C₀), card_univ]
        have hm (a : Block) (ha : a ∈ S) : (a ∩ B).Nonempty := by
          obtain ⟨haS, ha₀⟩ := mem_sdiff.mp ha
          let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C₀ => ha₀ (h ▸ hAC)) a hAC B hBC
        have hS := hstar B hBH hvB S sdiff_subset hm
        have hsub : B ∩ S.biUnion id ⊆ B := inter_subset_left
        have hcap := card_le_card hsub
        rw [h3 B hBH] at hcap
        have hs_eq : B ∩ S.biUnion id = B := eq_of_subset_of_card_le hsub (by rw [h3 B hBH]; omega)
        exact ⟨by omega, by change S.card = 3; omega, fun p hp => (mem_inter.mp (hs_eq.symm ▸ hp)).2⟩
      obtain ⟨B₀, hB₀⟩ : (H \ star).Nonempty := by
        apply card_pos.mp
        have hc := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
        have := hdeg v; change star.card ≤ 5 at this; omega
      obtain ⟨hB₀H, hB₀n⟩ := mem_sdiff.mp hB₀
      have hvB₀ : v ∉ B₀ := fun h => hB₀n (mem_filter.mpr ⟨hB₀H, h⟩)
      have hcomp4 := (hcover B₀ hB₀H hvB₀).1
      have hH12eq : H.card = 12 := by
        have hcard := card_le_card (subset_univ oddComps); rw [card_univ, hodd_card] at hcard; omega
      have hstar5 : star.card ≤ 5 := hdeg v
      by_cases hst4 : star.card = 4
      · -- All blocks of H lie inside star.biUnion id (size <= 9), contradicting no_12_on_9_inside_14!
        have hsubW : H.biUnion id ⊆ insert v (star.biUnion fun a => a.erase v) := by
          intro p hp
          by_cases hpv : p = v
          · exact mem_insert.mpr (Or.inl hpv)
          obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
          have hpa' : p ∈ star.biUnion id := by
            by_cases hva : v ∈ a
            · exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩, hpa⟩
            · have hsub' := (hcover a ha hva).2.2 hpa
              obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hsub'
              exact mem_biUnion.mpr ⟨b, (mem_sdiff.mp hb).1, hpb⟩
          obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hpa'
          exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨b, hb, mem_erase.mpr ⟨hpv, hpb⟩⟩))
        have hW9 : (insert v (star.biUnion fun a => a.erase v)).card ≤ 9 := by
          refine (card_insert_le _ _).trans ?_
          have hstar2 : (star.biUnion fun a => a.erase v).card ≤ 2 * star.card := by
            refine card_biUnion_le.trans ?_
            rw [mul_comm, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
          omega
        exact hnoag H hHT hH12eq ((card_le_card hsubW).trans hW9)
      · -- star.card = 5: every B ∈ H \ star sits in a comp C₀ with |star ∩ C₀| = 2,
        -- so ALL 7 blocks of H \ star live in ONE comp C₀ and inside the 6-set (star \ C₀).biUnion (erase v)!
        have hst5 : star.card = 5 := by change ¬ star.card ≤ 3 at hv; omega
        let C₀ : Comp := G.connectedComponentMk (⟨B₀, hB₀H⟩ : ↑H)
        let S₀ := star \ cFin C₀
        have hS₀3 : S₀.card = 3 := (hcover B₀ hB₀H hvB₀).2.1
        have hC₀_star : (star ∩ cFin C₀).card = 2 := by
          have := card_sdiff_add_card_inter star (cFin C₀); change S₀.card + _ = star.card at this; omega
        have hall_in_C₀ : ∀ B (hB : B ∈ H \ star), G.connectedComponentMk (⟨B, (mem_sdiff.mp hB).1⟩ : ↑H) = C₀ := by
          intro B hB
          obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
          have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
          let CB : Comp := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
          by_contra hne
          have hSB : (star \ cFin CB).card = 3 := (hcover B hBH hvB).2.1
          have hCB_star : (star ∩ cFin CB).card = 2 := by
            have := card_sdiff_add_card_inter star (cFin CB); omega
          have hsum_star : ∑ C : Comp, (star ∩ cFin C).card = star.card := by
            have hpw : ((univ : Finset Comp) : Set Comp).PairwiseDisjoint (fun C => star ∩ cFin C) := fun C1 _ C2 _ h12 =>
              disjoint_left.mpr fun a h1 h2 => disjoint_left.mp (hcFin_disj C1 C2 h12) (mem_inter.mp h1).2 (mem_inter.mp h2).2
            have hun : (univ : Finset Comp).biUnion (fun C => star ∩ cFin C) = star := by
              ext a; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
              constructor
              · rintro ⟨_, ha, _⟩; exact ha
              · intro ha; exact ⟨G.connectedComponentMk ⟨a, (mem_filter.mp ha).1⟩, ha,
                  mem_image.mpr ⟨⟨a, (mem_filter.mp ha).1⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
            calc ∑ C : Comp, (star ∩ cFin C).card
                = ((univ : Finset Comp).biUnion fun C => star ∩ cFin C).card := (card_biUnion hpw).symm
              _ = star.card := by rw [hun]
          have hge1 : ∀ C : Comp, 1 ≤ (star ∩ cFin C).card := fun C => by
            obtain ⟨a, haC, hva⟩ := hhit C
            exact card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hcFin_sub C haC, hva⟩, haC⟩⟩
          have h2others : ((univ : Finset Comp) \ {C₀, CB}).card = Fintype.card Comp - 2 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair (Ne.symm hne)]
          have hsum_ge : 2 + 2 + ((univ : Finset Comp) \ {C₀, CB}).card ≤ ∑ C : Comp, (star ∩ cFin C).card := by
            have hsplit : ∑ C : Comp, (star ∩ cFin C).card =
                (∑ C ∈ ({C₀, CB} : Finset Comp), (star ∩ cFin C).card) +
                ∑ C ∈ (univ : Finset Comp) \ {C₀, CB}, (star ∩ cFin C).card := by
              rw [← sum_union (disjoint_sdiff)]
              congr 1; ext C; simp
            rw [hsplit, sum_pair (Ne.symm hne), hC₀_star, hCB_star]
            have hrest : ((univ : Finset Comp) \ {C₀, CB}).card ≤
                ∑ C ∈ (univ : Finset Comp) \ {C₀, CB}, (star ∩ cFin C).card := by
              calc ((univ : Finset Comp) \ {C₀, CB}).card = ∑ _C ∈ (univ : Finset Comp) \ {C₀, CB}, 1 := by simp
                _ ≤ _ := sum_le_sum fun C _ => hge1 C
            omega
          omega
        let U₆ := S₀.biUnion fun a => a.erase v
        have hU₆_card : U₆.card ≤ 6 := by
          refine card_biUnion_le.trans (le_of_eq ?_)
          calc ∑ a ∈ S₀, (a.erase v).card = ∑ _a ∈ S₀, 2 := sum_congr rfl fun a ha => by
                have has := (mem_sdiff.mp ha).1
                rw [card_erase_of_mem (mem_filter.mp has).2, h3 a (mem_filter.mp has).1]
            _ = 6 := by simp [hS₀3]
        have hsubU₆ : (H \ star).biUnion id ⊆ U₆ := by
          intro p hp
          obtain ⟨B, hB, hpB⟩ := mem_biUnion.mp hp
          obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
          have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
          have hCeq : G.connectedComponentMk (⟨B, hBH⟩ : ↑H) = C₀ := hall_in_C₀ B hB
          have hpS := (hcover B hBH hvB).2.2 hpB
          rw [hCeq] at hpS
          obtain ⟨a, haS₀, hpa⟩ := mem_biUnion.mp hpS
          exact mem_biUnion.mpr ⟨a, haS₀, mem_erase.mpr ⟨fun h => hvB (h ▸ hpB), hpa⟩⟩
        have h7 : (H \ star).card = 7 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hH12eq, hst5]
        have hle4 := six_pts_le_four_triples (fun a ha => h3 a (mem_sdiff.mp ha).1)
          (fun a ha b hb => hlin a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1) hU₆_card hsubU₆
        omega
    have h3odd := hlarge 3 fun C hC => hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
    by_cases h11 : H.card ≤ 11
    · omega
    have hH12eq : H.card = 12 := by omega
    have h5odd := hlarge 5 fun C hC => by
      have hthree := hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
      by_contra! hsmall
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
      have hbH := hcFin_sub C hb
      have hs : H \ cFin C ⊆ (H.erase b).filter (fun a => (b ∩ a).Nonempty) := by
        intro a ha; obtain ⟨haH, haC⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, haH⟩
        have hAmem : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => haC (h.symm ▸ hb), haH⟩,
          hcFin_meet _ _ (fun h => haC (by rw [h]; exact hAmem)) _ hb _ hAmem⟩
      have hcount := block_inter_deg_eq hlin hbH
      have hbound : ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) ≤ 6 := by
        calc _ ≤ ∑ _v ∈ b, 2 := sum_le_sum fun v _ => by have := hdeg3 v; omega
          _ = 6 := by simp [h3 b hbH]
      have hn := card_le_card hs; rw [hcount, card_sdiff_of_subset (hcFin_sub C)] at hn
      have := hn.trans hbound; omega
    omega
  -- Case 2: H.card = 13 or H.card = 14
  by_cases hH13 : H.card = 13
  · -- H.card = 13, oddComps.card >= 3!
    have hodd3ge : 3 ≤ oddComps.card := by omega
    have hnon_ge5 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) : 5 ≤ (cFin C).card := by
      have h3c := hodd3 C hC hn
      have hout := houtside C (by omega)
      obtain ⟨k, hk⟩ := (mem_filter.mp hC).2
      omega
    -- At most 1 singleton component at H.card = 13!
    let singles := oddComps.filter fun C => (cFin C).card = 1
    have hsing_le1 : singles.card ≤ 1 := by
      by_contra! h2
      obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := one_lt_card.mp h2
      have h1_card : (cFin C₁).card = 1 := (mem_filter.mp hC₁).2
      have h2_card : (cFin C₂).card = 1 := (mem_filter.mp hC₂).2
      obtain ⟨b₁, hb₁⟩ := card_eq_one.mp h1_card
      obtain ⟨b₂, hb₂⟩ := card_eq_one.mp h2_card
      have hb₁C : b₁ ∈ cFin C₁ := hb₁ ▸ mem_singleton_self _
      have hb₂C : b₂ ∈ cFin C₂ := hb₂ ▸ mem_singleton_self _
      have hb₁H : b₁ ∈ H := hcFin_sub C₁ hb₁C
      have hb₂H : b₂ ∈ H := hcFin_sub C₂ hb₂C
      have hb12_ne : b₁ ≠ b₂ := fun h => disjoint_left.mp (hcFin_disj C₁ C₂ hne) hb₁C (h ▸ hb₂C)
      -- Every vertex of b₁ has deg_H = 5 (since b₁ meets all 12 other triples)
      have hb₁_deg5 (v : Point) (hv : v ∈ b₁) : (H.filter fun a => v ∈ a).card = 5 := by
        have hmeet : ∀ a ∈ H.erase b₁, (b₁ ∩ a).Nonempty := by
          intro a ha
          let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
          have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          have hCne : C₁ ≠ G.connectedComponentMk A := fun h => by
            rw [← h, hb₁, mem_singleton] at haC; exact (mem_erase.mp ha).1 haC
          exact hcFin_meet C₁ _ hCne b₁ hb₁C a haC
        have hcnt := block_inter_deg_eq hlin hb₁H
        rw [filter_true_of_mem hmeet, card_erase_of_mem hb₁H, hH13] at hcnt
        by_contra hne5
        have hlt : (H.filter fun a => v ∈ a).card - 1 ≤ 3 := by have := hdeg v; omega
        have hsum_le : ∑ w ∈ b₁, ((H.filter fun a => w ∈ a).card - 1) ≤ 11 := by
          rw [← sum_erase_add _ _ hv]
          have hrest : ∑ w ∈ b₁.erase v, ((H.filter fun a => w ∈ a).card - 1) ≤ 8 := by
            calc _ ≤ ∑ _w ∈ b₁.erase v, 4 := sum_le_sum fun w _ => by have := hdeg w; omega
              _ = 8 := by rw [sum_const, card_erase_of_mem hv, h3 b₁ hb₁H]; decide
          omega
        omega
      -- Pick u ∈ b₁ \ b₂: u has 4 triples in H \ {b₁}, all ≠ b₂, each meeting b₂ \ {x} (size 2)!
      have hb12_inter : (b₁ ∩ b₂).card = 1 := by
        have h1 : 1 ≤ (b₁ ∩ b₂).card := card_pos.mpr (hcFin_meet C₁ C₂ hne b₁ hb₁C b₂ hb₂C)
        have hle := hlin b₁ hb₁H b₂ hb₂H hb12_ne; omega
      have hdiff_pos : 0 < (b₁ \ b₂).card := by
        have := card_sdiff_add_card_inter b₁ b₂; rw [h3 b₁ hb₁H, hb12_inter] at this; omega
      obtain ⟨u, hu⟩ := card_pos.mp hdiff_pos
      obtain ⟨hub₁, hunotb₂⟩ := mem_sdiff.mp hu
      let Su := (H.filter fun a => u ∈ a).erase b₁
      have hSu4 : Su.card = 4 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁H, hub₁⟩), hb₁_deg5 u hub₁]
      -- Every a ∈ Su is ≠ b₂ (since u ∉ b₂) and meets b₂ at a point of b₂ \ b₁ (size 2)!
      have hpick : ∀ a ∈ Su, ∃ w ∈ b₂ \ b₁, w ∈ a := by
        intro a ha
        obtain ⟨hab₁, haF⟩ := mem_erase.mp ha
        obtain ⟨haH, hua⟩ := mem_filter.mp haF
        have hab₂ : a ≠ b₂ := fun h => hunotb₂ (h ▸ hua)
        let A : ↑H := ⟨a, haH⟩
        have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have hCne : C₂ ≠ G.connectedComponentMk A := fun h => by
          rw [← h, hb₂, mem_singleton] at haC; exact hab₂ haC
        obtain ⟨w, hw⟩ := hcFin_meet C₂ _ hCne b₂ hb₂C a haC
        obtain ⟨hwb₂, hwa⟩ := mem_inter.mp hw
        have hwnotb₁ : w ∉ b₁ := fun hwb₁ => by
          have hwu : w ≠ u := fun h => hunotb₂ (h ▸ hwb₂)
          exact hab₁ (pair_eq_block hlin hwu haH hb₁H hwa hua hwb₁ hub₁)
        exact ⟨w, mem_sdiff.mpr ⟨hwb₂, hwnotb₁⟩, hwa⟩
      choose g hg using hpick
      let fn : Su → ↑(b₂ \ b₁) := fun a => ⟨g a.1 a.2, (hg a.1 a.2).1⟩
      have hinj : Function.Injective fn := by
        intro a1 a2 heq; apply Subtype.ext
        have hge : g a1.1 a1.2 = g a2.1 a2.2 := congrArg Subtype.val heq
        have hne_u : g a1.1 a1.2 ≠ u := fun h => hunotb₂ (h ▸ (mem_sdiff.mp (hg a1.1 a1.2).1).1)
        exact pair_eq_block hlin hne_u (mem_filter.mp (mem_erase.mp a1.2).2).1
          (mem_filter.mp (mem_erase.mp a2.2).2).1
          (hg a1.1 a1.2).2 (mem_filter.mp (mem_erase.mp a1.2).2).2
          (hge ▸ (hg a2.1 a2.2).2) (mem_filter.mp (mem_erase.mp a2.2).2).2
      have hle := Fintype.card_le_of_injective fn hinj
      have hb2_diff : (b₂ \ b₁).card = 2 := by
        have := card_sdiff_add_card_inter b₂ b₁; rw [inter_comm, hb12_inter, h3 b₂ hb₂H] at this; omega
      simp only [Fintype.card_coe, hSu4, hb2_diff] at hle; omega
    -- Now singles.card <= 1, and every non-singleton odd comp has size >= 5!
    -- Since oddComps.card >= 3 and H.card = 13:
    -- singles.card = 1 and oddComps \ singles has 2 comps C₁, C₂ with sizes 5 and 7 (sum 12)!
    let nonSing := oddComps \ singles
    have hns_card : nonSing.card + singles.card = oddComps.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsum_odd : ∑ C ∈ oddComps, (cFin C).card ≤ 13 := by
      calc ∑ C ∈ oddComps, (cFin C).card ≤ ∑ C : Comp, (cFin C).card :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ = 13 := by simpa only [hcFin_card, hH13] using hcard_split
    have hns_ge5 : ∀ C ∈ nonSing, 5 ≤ (cFin C).card := fun C hC =>
      hnon_ge5 C (mem_sdiff.mp hC).1 (fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩))
    have hns_sum : 5 * nonSing.card ≤ ∑ C ∈ nonSing, (cFin C).card := by
      calc 5 * nonSing.card = ∑ _C ∈ nonSing, 5 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hns_ge5
    have hns_le13 : ∑ C ∈ nonSing, (cFin C).card ≤ 13 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _).trans hsum_odd
    have hsing1 : singles.card = 1 := by omega
    have hns2 : nonSing.card = 2 := by omega
    obtain ⟨Cs, hCs⟩ := card_eq_one.mp hsing1
    obtain ⟨C₁, C₂, hC12, hns_eq⟩ := card_eq_two.mp hns2
    have hCs_mem : Cs ∈ singles := hCs ▸ mem_singleton_self _
    have hC1_mem : C₁ ∈ nonSing := hns_eq ▸ mem_insert_self _ _
    have hC2_mem : C₂ ∈ nonSing := hns_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hCs_ne_C1 : Cs ≠ C₁ := fun h => (mem_sdiff.mp hC1_mem).2 (h ▸ hCs_mem)
    have hCs_ne_C2 : Cs ≠ C₂ := fun h => (mem_sdiff.mp hC2_mem).2 (h ▸ hCs_mem)
    obtain ⟨b, hb⟩ := card_eq_one.mp (mem_filter.mp hCs_mem).2
    have hbC : b ∈ cFin Cs := hb ▸ mem_singleton_self _
    have hbH : b ∈ H := hcFin_sub Cs hbC
    have hsum12 : (cFin C₁).card + (cFin C₂).card ≤ 12 := by
      have hsub3 : ({Cs, C₁, C₂} : Finset Comp) ⊆ oddComps := by
        intro C hC; simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact (mem_filter.mp hCs_mem).1
        · exact (mem_sdiff.mp hC1_mem).1
        · exact (mem_sdiff.mp hC2_mem).1
      have hs3 := (sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => Nat.zero_le _).trans hsum_odd
      rw [sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at hs3
      omega
    have hC1_ge5 := hns_ge5 C₁ hC1_mem
    have hC2_ge5 := hns_ge5 C₂ hC2_mem
    -- Wait: C₁ and C₂ are both odd and >= 5 and sum <= 12, so could be (5, 5) or (5, 7) or (7, 5)!
    -- Wait: if (5, 5), then 1 + 5 + 5 = 11, leaving an EVEN component of size 2 — impossible since houtside gives 13 - 2 = 11 <= 9!
    have hno_even : (cFin C₁).card + (cFin C₂).card = 12 := by
      by_contra hlt
      have hex : ∃ Ce : Comp, Ce ∉ ({Cs, C₁, C₂} : Finset Comp) := by
        by_contra! hall
        have hun : (univ : Finset Comp) = {Cs, C₁, C₂} := by ext C; simp [hall C]
        have htot : ∑ C : Comp, (cFin C).card = 13 := by simpa only [hcFin_card, hH13] using hcard_split
        rw [hun, sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at htot
        omega
      obtain ⟨Ce, hCe⟩ := hex
      have hCe_pos : 1 ≤ (cFin Ce).card := by
        rw [hcFin_card]; exact Fintype.card_pos_iff.mpr Ce.nonempty_supp.coe_sort
      have hCe_even : Even (cFin Ce).card := by
        by_contra hne
        have hodd : Ce ∈ oddComps := mem_filter.mpr ⟨mem_univ _, Nat.not_even_iff_odd.mp hne⟩
        have : oddComps = {Cs, C₁, C₂} := by
          ext C; simp only [mem_insert, mem_singleton]
          constructor
          · intro hC
            by_cases hsC : C ∈ singles
            · left; exact mem_singleton.mp (hCs ▸ hsC)
            · right
              have hmem : C ∈ nonSing := mem_sdiff.mpr ⟨hC, hsC⟩
              rw [hns_eq] at hmem; simpa [mem_insert, mem_singleton] using hmem
          · rintro (rfl | rfl | rfl)
            · exact (mem_filter.mp hCs_mem).1
            · exact (mem_sdiff.mp hC1_mem).1
            · exact (mem_sdiff.mp hC2_mem).1
        rw [this] at hodd; exact hCe hodd
      have hCe_ge2 : 2 ≤ (cFin Ce).card := by obtain ⟨k, hk⟩ := hCe_even; omega
      have hCe_out := houtside Ce (by omega)
      have hsub4 : ({Ce, Cs, C₁, C₂} : Finset Comp) ⊆ univ := subset_univ _
      have hs4 : ∑ C ∈ ({Ce, Cs, C₁, C₂} : Finset Comp), (cFin C).card ≤ 13 := by
        calc _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum_of_subset_of_nonneg hsub4 fun _ _ _ => Nat.zero_le _
          _ = 13 := by simpa only [hcFin_card, hH13] using hcard_split
      rw [sum_insert hCe, sum_insert (by simp [hCs_ne_C1, hCs_ne_C2]), sum_pair hC12, (mem_filter.mp hCs_mem).2] at hs4
      omega
    -- Now one of C₁, C₂ has size 7 and the other has size 5!
    -- Show: for ANY pair of non-singleton comps (A, B) with A != B, Cs != A, Cs != B: |B| <= 6!
    have hle6 (A B : Comp) (hAB : A ≠ B) (hCsA : Cs ≠ A) (hCsB : Cs ≠ B) (hAgt : 1 < (cFin A).card) :
        (cFin B).card ≤ 6 := by
      obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := two_disjoint_of_comp_gt_one A hAgt
      have hsubB : cFin B ⊆ b.biUnion (fun v => (cFin B).filter fun t => v ∈ t) := by
        intro t ht
        obtain ⟨v, hv⟩ := hcFin_meet Cs B hCsB b hbC t ht
        exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨ht, (mem_inter.mp hv).2⟩⟩
      have hdeg2 (v : Point) (hv : v ∈ b) : ((cFin B).filter fun t => v ∈ t).card ≤ 2 := by
        have hex_miss : ∃ a ∈ cFin A, v ∉ a := by
          by_cases hv1 : v ∈ a₁
          · exact ⟨a₂, ha₂, disjoint_left.mp ha12 hv1⟩
          · exact ⟨a₁, ha₁, hv1⟩
        obtain ⟨a, haA, hva⟩ := hex_miss
        have hab_inter : 1 ≤ (a ∩ b).card := card_pos.mpr (by rw [inter_comm]; exact hcFin_meet Cs A hCsA b hbC a haA)
        have ha_sdiff : (a \ b).card ≤ 2 := by
          have := card_sdiff_add_card_inter a b; rw [h3 a (hcFin_sub A haA)] at this; omega
        let S := (cFin B).filter fun t => v ∈ t
        have hpick : ∀ t ∈ S, ∃ w ∈ a \ b, w ∈ t := by
          intro t ht
          obtain ⟨htB, hvt⟩ := mem_filter.mp ht
          obtain ⟨w, hw⟩ := hcFin_meet A B hAB a haA t htB
          obtain ⟨hwa, hwt⟩ := mem_inter.mp hw
          have hwnotb : w ∉ b := fun hwb => by
            have hwv : w ≠ v := fun h => hva (h ▸ hwa)
            have ht_eq := pair_eq_block hlin hwv (hcFin_sub B htB) hbH hwt hvt hwb hv
            exact disjoint_left.mp (hcFin_disj Cs B hCsB) hbC (ht_eq ▸ htB)
          exact ⟨w, mem_sdiff.mpr ⟨hwa, hwnotb⟩, hwt⟩
        choose g hg using hpick
        let fn : S → ↑(a \ b) := fun t => ⟨g t.1 t.2, (hg t.1 t.2).1⟩
        have hinj : Function.Injective fn := by
          intro t1 t2 heq; apply Subtype.ext
          have hge : g t1.1 t1.2 = g t2.1 t2.2 := congrArg Subtype.val heq
          have hwv : g t1.1 t1.2 ≠ v := fun h => hva (h ▸ (mem_sdiff.mp (hg t1.1 t1.2).1).1)
          exact pair_eq_block hlin hwv (hcFin_sub B (mem_filter.mp t1.2).1) (hcFin_sub B (mem_filter.mp t2.2).1)
            (hg t1.1 t1.2).2 (mem_filter.mp t1.2).2 (hge ▸ (hg t2.1 t2.2).2) (mem_filter.mp t2.2).2
        have hle := Fintype.card_le_of_injective fn hinj
        simp only [Fintype.card_coe] at hle
        exact hle.trans ha_sdiff
      calc (cFin B).card ≤ (b.biUnion fun v => (cFin B).filter fun t => v ∈ t).card := card_le_card hsubB
        _ ≤ ∑ v ∈ b, ((cFin B).filter fun t => v ∈ t).card := card_biUnion_le
        _ ≤ ∑ _v ∈ b, 2 := sum_le_sum hdeg2
        _ = 6 := by simp [h3 b hbH]
    have h1 := hle6 C₁ C₂ hC12 hCs_ne_C1 hCs_ne_C2 (by omega)
    have h2 := hle6 C₂ C₁ hC12.symm hCs_ne_C2 hCs_ne_C1 (by omega)
    obtain ⟨k1, hk1⟩ := (mem_filter.mp (mem_sdiff.mp hC1_mem).1).2
    omega
  -- Case 3: H.card = 14!
  have hH14eq : H.card = 14 := by omega
  have hodd2ge : 2 ≤ oddComps.card := by omega
  have hall_ge5 (C : Comp) : 5 ≤ (cFin C).card := by
    have hpos : 1 ≤ (cFin C).card := by rw [hcFin_card]; exact Fintype.card_pos_iff.mpr C.nonempty_supp.coe_sort
    have hne1 : (cFin C).card ≠ 1 := fun h1 => by have := hsingle C h1 5 hdeg; omega
    have hout := houtside C (by omega)
    omega
  have hcomp_le2 : Fintype.card Comp ≤ 2 := by
    have hsum : ∑ C : Comp, (cFin C).card = 14 := by simpa only [hcFin_card, hH14eq] using hcard_split
    have hge : 5 * Fintype.card Comp ≤ 14 := by
      calc 5 * Fintype.card Comp = ∑ _C : Comp, 5 := by simp [mul_comm]
        _ ≤ ∑ C : Comp, (cFin C).card := sum_le_sum fun C _ => hall_ge5 C
        _ = 14 := hsum
    omega
  have hodd2 : oddComps.card = 2 := by
    have := card_le_card (subset_univ oddComps); rw [card_univ] at this; omega
  obtain ⟨C₁, C₂, hC12, hodd_eq⟩ := card_eq_two.mp hodd2
  have huniv_eq : (univ : Finset Comp) = {C₁, C₂} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, card_pair hC12]; omega)).symm
  have hsum14 : (cFin C₁).card + (cFin C₂).card = 14 := by
    have hsum : ∑ C : Comp, (cFin C).card = 14 := by simpa only [hcFin_card, hH14eq] using hcard_split
    rw [huniv_eq, sum_pair hC12] at hsum; exact hsum
  have hC1_mem : C₁ ∈ oddComps := hodd_eq ▸ mem_insert_self _ _
  have hC1_gt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C₁).image Subtype.val).card := by
    change 1 < (cFin C₁).card; have := hall_ge5 C₁; omega
  have hC2_gt : 1 < ((univ.filter fun x : ↑H => (disjGraph H).connectedComponentMk x = C₂).image Subtype.val).card := by
    change 1 < (cFin C₂).card; have := hall_ge5 C₂; omega
  exact two_non_singleton_comps_14 hH14eq h3 hlin (hcFin_sub C₁) (hcFin_sub C₂)
    (hcFin_disj C₁ C₂ hC12) (hall_ge5 C₁) (hall_ge5 C₂) hsum14 (mem_filter.mp hC1_mem).2
    (hcFin_meet C₁ C₂ hC12)
    (two_disjoint_of_comp_gt_one C₁ hC1_gt)
    (two_disjoint_of_comp_gt_one C₂ hC2_gt)

private lemma seven_coloring_or_ag23 {T : Space}
    (hT14 : T.card ≤ 14) (h3 : ∀ a ∈ T, a.card = 3) (hlin : Linear T) :
    (∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9) ∨
    ∃ c3 : ↑T → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (T.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  by_cases hag : ∃ H ⊆ T, H.card = 12 ∧ (H.biUnion id).card ≤ 9
  · exact Or.inl hag
  · push Not at hag
    exact Or.inr (paired_coloring_of_no_violator T 7 (by omega) fun H hH =>
      no_tutte_violator_14_of_no_ag23 hT14 h3 hlin
        (fun K hKT hK12 h9 => absurd h9 (not_le.mpr (hag K hKT hK12))) H hH)



open E19NineStar in
theorem paired7_of_le14 {T : Space} (hT : Packing T) (hT14 : T.card ≤ 14)
    {x : Point} (huniq : ∀ y, d T y = 1 → y = x) :
    ∃ c3 : ↑T → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 7, (T.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  rcases seven_coloring_or_ag23 hT14 (Packing.size hT) (Packing.linear hT) with
    ⟨H, hHT, hH12, hW9⟩ | hc
  · exfalso
    let W := H.biUnion id
    have hW_le9 : W.card ≤ 9 := hW9
    have hout_ge3 : 3 ≤ (univ \ W).card := by
      rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin]; omega
    let HighOut := (univ \ W).filter fun v : Point => 2 ≤ d T v
    have hHighOut_ge2 : 2 ≤ HighOut.card := by
      let LowOut := (univ \ W).filter fun v : Point => d T v ≤ 1
      have hLow_le1 : LowOut.card ≤ 1 := by
        refine card_le_one.mpr fun u hu v hv => ?_
        have hu1 : d T u = 1 := le_antisymm (mem_filter.mp hu).2 (Packing.full hT u)
        have hv1 : d T v = 1 := le_antisymm (mem_filter.mp hv).2 (Packing.full hT v)
        exact (huniq u hu1).trans (huniq v hv1).symm
      have hpart : HighOut ∪ LowOut = univ \ W := by
        ext v; simp only [HighOut, LowOut, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hd : 2 ≤ d T v; exact Or.inl ⟨h, hd⟩; exact Or.inr ⟨h, by omega⟩
      have hdisj_hl : Disjoint HighOut LowOut := disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsum := card_union_of_disjoint hdisj_hl
      rw [hpart] at hsum; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < HighOut.card)
    have huW : u ∉ W := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hvW : v ∉ W := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hsub_u : T.filter (fun a => u ∈ a) ⊆ T \ H := fun a ha =>
      mem_sdiff.mpr ⟨(mem_filter.mp ha).1, fun haH => huW (mem_biUnion.mpr ⟨a, haH, (mem_filter.mp ha).2⟩)⟩
    have hsub_v : T.filter (fun a => v ∈ a) ⊆ T \ H := fun a ha =>
      mem_sdiff.mpr ⟨(mem_filter.mp ha).1, fun haH => hvW (mem_biUnion.mpr ⟨a, haH, (mem_filter.mp ha).2⟩)⟩
    have hTH_le2 : (T \ H).card ≤ 2 := by rw [card_sdiff_of_subset hHT, hH12]; omega
    have hTH_eq2 : (T \ H).card = 2 := le_antisymm hTH_le2 ((mem_filter.mp hu).2.trans (card_le_card hsub_u))
    have heq_u : T.filter (fun a => u ∈ a) = T \ H :=
      eq_of_subset_of_card_le hsub_u (by rw [hTH_eq2]; exact (mem_filter.mp hu).2)
    have heq_v : T.filter (fun a => v ∈ a) = T \ H :=
      eq_of_subset_of_card_le hsub_v (by rw [hTH_eq2]; exact (mem_filter.mp hv).2)
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < (T \ H).card)
    have hu1 : u ∈ t1 := (Finset.mem_filter.mp (show t1 ∈ T.filter (fun a => u ∈ a) by rw [heq_u]; exact ht1)).2
    have hu2 : u ∈ t2 := (Finset.mem_filter.mp (show t2 ∈ T.filter (fun a => u ∈ a) by rw [heq_u]; exact ht2)).2
    have hv1 : v ∈ t1 := (Finset.mem_filter.mp (show t1 ∈ T.filter (fun a => v ∈ a) by rw [heq_v]; exact ht1)).2
    have hv2 : v ∈ t2 := (Finset.mem_filter.mp (show t2 ∈ T.filter (fun a => v ∈ a) by rw [heq_v]; exact ht2)).2
    have hsub2 : ({u, v} : Block) ⊆ t1 ∩ t2 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hu1, hu2⟩
      · exact mem_inter.mpr ⟨hv1, hv2⟩
    have h2 := card_le_card hsub2; rw [card_pair huv] at h2
    have h1 := Packing.linear hT t1 (mem_sdiff.mp ht1).1 t2 (mem_sdiff.mp ht2).1 ht12
    omega
  · exact hc

end E19M14Color

namespace E19M14Core

open E19NineStar E19K7Core E19M15Balanced

/-- A color class of size `≤ 2` covering a 5-element set `X` has a triple `A ⊆ X`
and a disjoint triple `B` with `B ∩ X = X \ A` (size 2). -/
lemma cover5_split {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (_hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {X : Blk} (hX : X.card = 5) {i : Col7} (hcov : X ⊆ covV c i) :
    ∃ A B : Blk, A ∈ colClass c i ∧ B ∈ colClass c i ∧ A ≠ B ∧
      A ⊆ X ∧ X \ A ⊆ B := by
  have hsub : X ⊆ (colClass c i).biUnion fun t => t ∩ X := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hcov hv)
    exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hvt, hv⟩⟩
  have hcard_le : 5 ≤ ∑ t ∈ colClass c i, (t ∩ X).card := by
    rw [← hX]
    exact (card_le_card hsub).trans card_biUnion_le
  have hle3 : ∀ t ∈ colClass c i, (t ∩ X).card ≤ 3 := fun t ht =>
    (card_le_card inter_subset_left).trans (Packing.size hT t (mem_colClass.mp ht).1).le
  have h2 : (colClass c i).card = 2 := by
    have hle := hpair i
    have hge : 2 ≤ (colClass c i).card := by
      by_contra hlt; push Not at hlt
      have hs : ∑ t ∈ colClass c i, (t ∩ X).card ≤ 3 * (colClass c i).card := by
        calc ∑ t ∈ colClass c i, (t ∩ X).card ≤ ∑ _t ∈ colClass c i, 3 := sum_le_sum hle3
          _ = 3 * (colClass c i).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  obtain ⟨t1, t2, hne, hEq⟩ := card_eq_two.mp h2
  have ht1 : t1 ∈ colClass c i := by rw [hEq]; simp
  have ht2 : t2 ∈ colClass c i := by rw [hEq]; simp
  rw [hEq, sum_pair hne] at hcard_le
  have h1le := hle3 t1 ht1
  have h2le := hle3 t2 ht2
  have hcover_pair : ∀ v ∈ X, v ∈ t1 ∨ v ∈ t2 := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hcov hv)
    rw [hEq] at ht
    rcases mem_insert.mp ht with rfl | ht'
    · exact Or.inl hvt
    · exact Or.inr ((mem_singleton.mp ht') ▸ hvt)
  by_cases h1 : (t1 ∩ X).card = 3
  · refine ⟨t1, t2, ht1, ht2, hne, ?_, ?_⟩
    · have hcard_t1 : t1.card = 3 := Packing.size hT t1 (mem_colClass.mp ht1).1
      have heq : t1 ∩ X = t1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq ▸ inter_subset_right
    · intro v hv
      obtain ⟨hvX, hv1⟩ := mem_sdiff.mp hv
      exact (hcover_pair v hvX).resolve_left hv1
  · have h2eq : (t2 ∩ X).card = 3 := by omega
    refine ⟨t2, t1, ht2, ht1, hne.symm, ?_, ?_⟩
    · have hcard_t2 : t2.card = 3 := Packing.size hT t2 (mem_colClass.mp ht2).1
      have heq : t2 ∩ X = t2 := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq ▸ inter_subset_right
    · intro v hv
      obtain ⟨hvX, hv2⟩ := mem_sdiff.mp hv
      exact (hcover_pair v hvX).resolve_right hv2

/-- At most one color class of size `≤ 2` can cover a 5-element set `X`. -/
lemma at_most_one_cover_5 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {X : Blk} (hX : X.card = 5) {i1 i2 : Col7} (hne : i1 ≠ i2)
    (h1 : X ⊆ covV c i1) (h2 : X ⊆ covV c i2) : False := by
  obtain ⟨A1, B1, hA1, hB1, _, hA1X, hB1sub⟩ := cover5_split hT hc hpair hX h1
  obtain ⟨A2, _, hA2, _, _, hA2X, _⟩ := cover5_split hT hc hpair hX h2
  have hA1T := (mem_colClass.mp hA1).1
  have hB1T := (mem_colClass.mp hB1).1
  have hA2T := (mem_colClass.mp hA2).1
  have hA12_ne : A1 ≠ A2 := fun h => hne ((mem_colClass.mp hA1).2.symm.trans (by subst h; exact (mem_colClass.mp hA2).2))
  have hB1A2_ne : B1 ≠ A2 := fun h => hne ((mem_colClass.mp hB1).2.symm.trans (by subst h; exact (mem_colClass.mp hA2).2))
  have hA1_3 := Packing.size hT A1 hA1T
  have hA2_3 := Packing.size hT A2 hA2T
  have hint_le1 := Packing.linear hT A1 hA1T A2 hA2T hA12_ne
  have hunion_le5 : (A1 ∪ A2).card ≤ 5 := hX ▸ card_le_card (union_subset hA1X hA2X)
  have hcard_u := card_union_add_card_inter A1 A2
  have hunion_eq : A1 ∪ A2 = X := eq_of_subset_of_card_le (union_subset hA1X hA2X) (by omega)
  have hXA1_sub_A2 : X \ A1 ⊆ A2 := fun v hv => by
    obtain ⟨hvX, hv1⟩ := mem_sdiff.mp hv
    rw [← hunion_eq] at hvX
    exact (mem_union.mp hvX).resolve_left hv1
  have hXA1_sub_inter : X \ A1 ⊆ B1 ∩ A2 := fun v hv => mem_inter.mpr ⟨hB1sub hv, hXA1_sub_A2 hv⟩
  have hcard2 : 2 ≤ (B1 ∩ A2).card := by
    have h := card_le_card hXA1_sub_inter
    rw [card_sdiff_of_subset hA1X, hX, hA1_3] at h
    exact h
  have hlin2 := Packing.linear hT B1 hB1T A2 hA2T hB1A2_ne
  omega

/-- If one color covers a 6-element set `X`, every other color intersects `X` in `≤ 4` vertices. -/
lemma no_eq6_and_ge5 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {X : Blk} (_hX : X.card = 6) {i1 i2 : Col7} (hne : i1 ≠ i2)
    (h1 : X ⊆ covV c i1) : (X ∩ covV c i2).card ≤ 4 := by
  by_contra hgt; push Not at hgt
  obtain ⟨Y, hYsub, hY5⟩ := exists_subset_card_eq (by omega : 5 ≤ (X ∩ covV c i2).card)
  exact at_most_one_cover_5 hT hc hpair hY5 hne
    ((hYsub.trans inter_subset_left).trans h1)
    (hYsub.trans inter_subset_right)

/-- Pair-counting cost bound for any `S ⊆ Fin 7` and vertex set `X`:
`2 * |S| * |X| ≤ 3 * ∑_{i ∈ S} |colClass c i| + |X|.choose 2 + 2 * ∑_{i ∈ S} |X \ covV c i|`. -/
lemma sum_miss_cost_bound {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (S : Finset Col7) (X : Blk) :
    2 * S.card * X.card ≤
      3 * (∑ i ∈ S, (colClass c i).card) + X.card.choose 2 +
        2 * (∑ i ∈ S, (X \ covV c i).card) := by
  have htri_ineq : ∀ n : ℕ, n ≤ 3 → 2 * n ≤ n.choose 2 + 3 := fun n hn => by
    interval_cases n <;> decide
  have hcol_ineq : ∀ i : Col7,
      2 * (X ∩ covV c i).card ≤
        (∑ t ∈ colClass c i, (t ∩ X).card.choose 2) + 3 * (colClass c i).card := fun i => by
    have hsub : X ∩ covV c i ⊆ (colClass c i).biUnion fun t => t ∩ X := by
      intro v hv
      obtain ⟨hvX, hvc⟩ := mem_inter.mp hv
      obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hvc
      exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hvt, hvX⟩⟩
    have hbi : (X ∩ covV c i).card ≤ ∑ t ∈ colClass c i, (t ∩ X).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hsum2 : ∑ t ∈ colClass c i, 2 * (t ∩ X).card ≤
        ∑ t ∈ colClass c i, ((t ∩ X).card.choose 2 + 3) :=
      sum_le_sum fun t ht =>
        htri_ineq _ ((card_le_card inter_subset_left).trans (Packing.size hT t (mem_colClass.mp ht).1).le)
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 3] at hsum2
    omega
  have hsum_inter : ∑ i ∈ S, 2 * (X ∩ covV c i).card ≤
      (∑ i ∈ S, ∑ t ∈ colClass c i, (t ∩ X).card.choose 2) +
        3 * (∑ i ∈ S, (colClass c i).card) := by
    calc ∑ i ∈ S, 2 * (X ∩ covV c i).card
        ≤ ∑ i ∈ S, ((∑ t ∈ colClass c i, (t ∩ X).card.choose 2) + 3 * (colClass c i).card) :=
          sum_le_sum fun i _ => hcol_ineq i
      _ = (∑ i ∈ S, ∑ t ∈ colClass c i, (t ∩ X).card.choose 2) +
          3 * (∑ i ∈ S, (colClass c i).card) := by
          rw [sum_add_distrib, mul_sum]
  have hcost_le : (∑ i ∈ S, ∑ t ∈ colClass c i, (t ∩ X).card.choose 2) ≤ X.card.choose 2 := by
    have hdisj : (S : Set Col7).PairwiseDisjoint (fun i => colClass c i) := by
      intro i _ j _ hij
      change Disjoint (colClass c i) (colClass c j)
      rw [disjoint_left]
      intro t ht1 ht2
      exact hij ((mem_colClass.mp ht1).2.symm.trans (mem_colClass.mp ht2).2)
    have hsubT : S.biUnion (fun i => colClass c i) ⊆ T := fun t ht => by
      obtain ⟨i, _, hti⟩ := mem_biUnion.mp ht
      exact (mem_colClass.mp hti).1
    rw [← sum_biUnion hdisj]
    calc ∑ t ∈ S.biUnion (fun i => colClass c i), (t ∩ X).card.choose 2
        ≤ ∑ t ∈ T, (t ∩ X).card.choose 2 :=
          sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => Nat.zero_le _
      _ ≤ X.card.choose 2 := E19H4R1Analytic.sum_choose_two_inter_le (Packing.linear hT) X
  have hsplit : ∑ i ∈ S, 2 * (X ∩ covV c i).card + 2 * (∑ i ∈ S, (X \ covV c i).card) =
      2 * S.card * X.card := by
    rw [mul_sum, ← sum_add_distrib]
    calc ∑ i ∈ S, (2 * (X ∩ covV c i).card + 2 * (X \ covV c i).card)
        = ∑ _i ∈ S, 2 * X.card := sum_congr rfl fun i _ => by
          have := card_sdiff_add_card_inter X (covV c i); omega
      _ = 2 * S.card * X.card := by rw [sum_const, smul_eq_mul]; ring
  omega

/-- Helper: `∑ i ∈ S, (colClass c i).card ≤ 2 * S.card` under `PairedSeven`. -/
lemma sum_colClass_le_two_mul {T : Spc} {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2) (S : Finset Col7) :
    ∑ i ∈ S, (colClass c i).card ≤ 2 * S.card := by
  calc ∑ i ∈ S, (colClass c i).card ≤ ∑ _i ∈ S, 2 := sum_le_sum fun i _ => hpair i
    _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Helper: adding a star centered at `w ∉ U` increases `|(U ∩ usedV N i)|` by at most `1`
for `i ∈ K` and `0` otherwise. -/
lemma card_inter_usedV_addStar_le (N : Col7 → Spc) {w : Pt} {U : Blk} (hwU : w ∉ U)
    (K : Finset Col7) (f : Col7 → Pt) (i : Col7) :
    (U ∩ usedV (addStar N w K f) i).card ≤
      (U ∩ usedV N i).card + if i ∈ K then 1 else 0 := by
  rw [usedV_addStar]
  split_ifs with hi
  · have hsub : U ∩ insert w (insert (f i) (usedV N i)) ⊆ insert (f i) (U ∩ usedV N i) := by
      intro v hv
      obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvu with rfl | hvu'
      · exact absurd hvU hwU
      · rcases mem_insert.mp hvu' with rfl | hvu''
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvU, hvu''⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · exact le_rfl

lemma sum_inter_usedV_addStar_le (N : Col7 → Spc) {w : Pt} {U : Blk} (hwU : w ∉ U)
    (K : Finset Col7) (f : Col7 → Pt) (F : Finset Col7) :
    ∑ i ∈ F, (U ∩ usedV (addStar N w K f) i).card ≤
      (∑ i ∈ F, (U ∩ usedV N i).card) + K.card := by
  calc ∑ i ∈ F, (U ∩ usedV (addStar N w K f) i).card
      ≤ ∑ i ∈ F, ((U ∩ usedV N i).card + if i ∈ K then 1 else 0) :=
        sum_le_sum fun i _ => card_inter_usedV_addStar_le N hwU K f i
    _ = (∑ i ∈ F, (U ∩ usedV N i).card) + (F.filter fun i : Col7 => i ∈ K).card := by
        rw [sum_add_distrib, sum_boole, Nat.cast_id]
    _ ≤ (∑ i ∈ F, (U ∩ usedV N i).card) + K.card := by
        have hle : (F.filter fun i : Col7 => i ∈ K).card ≤ K.card :=
          card_le_card fun i hi => (mem_filter.mp hi).2
        omega

lemma not_mem_usedEdges_of_not_in_usedV {N : Col7 → Spc} {u v : Pt}
    (h : ∀ j : Col7, u ∉ usedV N j) : ({u, v} : Blk) ∉ usedEdges N :=
  E19M15Balanced.not_mem_usedEdges_of_not_usedV fun j hj =>
    h j (mem_biUnion.mpr ⟨{u, v}, hj, by simp⟩)

lemma card_inter_usedV_addEdge_le_zero (N : Col7 → Spc) (j : Col7) {a b : Pt} {U : Blk}
    (haU : a ∉ U) (hbU : b ∉ U) (i : Col7) :
    U ∩ usedV (addEdge N j a b) i = U ∩ usedV N i := by
  rw [usedV_addEdge]
  split_ifs with h
  · ext v; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hvU, rfl | rfl | hv⟩
      · exact absurd hvU haU
      · exact absurd hvU hbU
      · exact ⟨hvU, hv⟩
    · rintro ⟨hvU, hv⟩; exact ⟨hvU, Or.inr (Or.inr hv)⟩
  · rfl

lemma card_inter_usedV_addEdge_le_one (N : Col7 → Spc) (j : Col7) {a b : Pt} {U : Blk}
    (haU : a ∉ U) (i : Col7) :
    (U ∩ usedV (addEdge N j a b) i).card ≤
      (U ∩ usedV N i).card + if i = j then 1 else 0 := by
  rw [usedV_addEdge]
  split_ifs with h
  · have hsub : U ∩ insert a (insert b (usedV N i)) ⊆ insert b (U ∩ usedV N i) := by
      intro v hv
      obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvu with rfl | hvu'
      · exact absurd hvU haU
      · rcases mem_insert.mp hvu' with rfl | hvu''
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvU, hvu''⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · exact le_rfl

lemma sum_inter_usedV_addEdge_le_one (N : Col7 → Spc) (j : Col7) {a b : Pt} {U : Blk}
    (haU : a ∉ U) (F : Finset Col7) :
    ∑ i ∈ F, (U ∩ usedV (addEdge N j a b) i).card ≤
      (∑ i ∈ F, (U ∩ usedV N i).card) + 1 := by
  calc ∑ i ∈ F, (U ∩ usedV (addEdge N j a b) i).card
      ≤ ∑ i ∈ F, ((U ∩ usedV N i).card + if i = j then 1 else 0) :=
        sum_le_sum fun i _ => card_inter_usedV_addEdge_le_one N j haU i
    _ = (∑ i ∈ F, (U ∩ usedV N i).card) + (F.filter fun i : Col7 => i = j).card := by
        rw [sum_add_distrib, sum_boole, Nat.cast_id]
    _ ≤ (∑ i ∈ F, (U ∩ usedV N i).card) + 1 := by
        gcongr
        exact card_le_one.mpr fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

/-- Key set-theoretic link: if `B = S.biUnion (fun i => (U \ covV c i) \ usedV N i)` and `X = U \ B`,
then for every `i ∈ S`, `X \ covV c i ⊆ U ∩ usedV N i`. -/
lemma sdiff_covV_sub_inter_usedV {T : Spc} {c : ↑T → Col7} {N : Col7 → Spc} {S : Finset Col7} {U : Blk}
    {i : Col7} (hi : i ∈ S) :
    (U \ (S.biUnion fun j => (U \ covV c j) \ usedV N j)) \ covV c i ⊆ U ∩ usedV N i := by
  intro v hv
  obtain ⟨hv1, hvnotC⟩ := mem_sdiff.mp hv
  obtain ⟨hvU, hvnotB⟩ := mem_sdiff.mp hv1
  refine mem_inter.mpr ⟨hvU, ?_⟩
  by_contra hvnotN
  exact hvnotB (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvU, hvnotC⟩, hvnotN⟩⟩)

/-- Generic Hall star extension wrapper (using `pNbr T u`). -/
lemma hall_star_of_miss {T : Spc} (hT : Packing T) {c : ↑T → Col7} {N : Col7 → Spc}
    (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk} {t : ℕ} (ht : t ≤ F.card)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N)
    (hNoBad : ∀ S ⊆ F, F.card - t < S.card →
      (S.biUnion fun i => (U \ covV c i) \ usedV N i).card < S.card - (F.card - t) → False) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = t ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + t ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  let A : Col7 → Blk := fun i => (U \ covV c i) \ usedV N i
  have hHall : ∀ S ⊆ F, S.card + t ≤ F.card + (S.biUnion A).card := fun S hSF => by
    by_contra hlt; push Not at hlt
    exact hNoBad S hSF (by omega) (by change (S.biUnion A).card < S.card - (F.card - t); omega)
  obtain ⟨K, hKF, hKt, f, hfinj, hfA⟩ := hall_defect F A t ht hHall
  have hfU : ∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i := fun i hi => by
    have hmem := hfA i hi
    obtain ⟨h1, hnotU⟩ := mem_sdiff.mp hmem
    obtain ⟨hU, hnotC⟩ := mem_sdiff.mp h1
    exact ⟨hU, mem_sdiff.mpr ⟨mem_univ _, hnotC⟩, hnotU⟩
  have hcompat : Compat7 T c (addStar N u K f) :=
    compat7_addStar hT hN hfinj
      (fun i hi => hU_sub (hfU i hi).1)
      (fun i hi => (hF_free i (hKF hi)).1)
      (fun i hi => (hfU i hi).2.1)
      (fun i hi => (hF_free i (hKF hi)).2)
      (fun i hi => (hfU i hi).2.2)
      (fun i hi => hU_new _ (hfU i hi).1)
  have hdeg_u : degN (addStar N u K f) u = degN N u + t := by
    rw [← hKt]
    exact degN_addStar_u N hfinj
      (fun i hi => (mem_filter.mp (hU_sub (hfU i hi).1)).2.1.symm)
      (fun i hi => hU_new _ (hfU i hi).1)
  exact ⟨K, f, hKF, hKt, hfU, hfinj, hcompat, hdeg_u, fun w => degN_addStar_le N u K f w⟩

lemma hall_star_5_3_1 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU5 : 5 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 1)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 1 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 1 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS3 : S.card = 3 := le_antisymm ((card_le_card hSF).trans hF3.le) (by omega)
  have hSeq : S = F := eq_of_subset_of_card_le hSF (by omega)
  have hBemp : (S.biUnion fun i => (U \ covV c i) \ usedV N i) = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨X, hXU, hX5⟩ := exists_subset_card_eq hU5
  set Z := F.filter fun i => (U ∩ usedV N i).card = 0
  have hZ_ge2 : 2 ≤ Z.card := by
    have hpos : (F \ Z).card ≤ ∑ i ∈ F \ Z, (U ∩ usedV N i).card := by
      calc (F \ Z).card = ∑ _i ∈ F \ Z, 1 := by simp
        _ ≤ ∑ i ∈ F \ Z, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
            have hnz : (U ∩ usedV N i).card ≠ 0 := fun h0 =>
              (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h0⟩)
            omega
    have hleM : ∑ i ∈ F \ Z, (U ∩ usedV N i).card ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _).trans hM
    have hsplit : (F \ Z).card + Z.card = F.card :=
      card_sdiff_add_card_eq_card (filter_subset (fun i => (U ∩ usedV N i).card = 0) F)
    omega
  obtain ⟨i1, hi1, i2, hi2, h12⟩ := one_lt_card.mp (by omega : 1 < Z.card)
  have hcov : ∀ i ∈ Z, X ⊆ covV c i := fun i hi => by
    have hiS : i ∈ S := hSeq ▸ (mem_filter.mp hi).1
    have hsub := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hiS
    rw [hBemp, sdiff_empty] at hsub
    have h0 : (U ∩ usedV N i).card = 0 := (mem_filter.mp hi).2
    have hemp : U \ covV c i = ∅ := card_eq_zero.mp (Nat.le_zero.mp ((card_le_card hsub).trans h0.le))
    intro v hv
    by_contra hnc
    have : v ∈ U \ covV c i := mem_sdiff.mpr ⟨hXU hv, hnc⟩
    rw [hemp] at this; exact notMem_empty _ this
  exact at_most_one_cover_5 hT hc hpair hX5 h12 (hcov i1 hi1) (hcov i2 hi2)

lemma hall_star_6_3_1 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU6 : 6 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 1 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 1 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hS3 : S.card = 3 := le_antisymm ((card_le_card hSF).trans hF3.le) (by omega)
  have hSeq : S = F := eq_of_subset_of_card_le hSF (by omega)
  have hBemp : (S.biUnion fun i => (U \ covV c i) \ usedV N i) = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨X, hXU, hX6⟩ := exists_subset_card_eq hU6
  have hmiss_le : ∀ i ∈ F, (X \ covV c i).card ≤ (U ∩ usedV N i).card := fun i hi => by
    have hsub := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) (hSeq ▸ hi)
    rw [hBemp, sdiff_empty] at hsub
    exact card_le_card ((sdiff_subset_sdiff hXU Subset.rfl).trans hsub)
  have hZ_ne : (F.filter fun i => (U ∩ usedV N i).card = 0).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hge3 : 3 ≤ ∑ i ∈ F, (U ∩ usedV N i).card := by
      calc 3 = ∑ _i ∈ F, 1 := by rw [sum_const, smul_eq_mul, hF3]
        _ ≤ ∑ i ∈ F, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
            by_contra hlt
            have h0 : (U ∩ usedV N i).card = 0 := by omega
            have : i ∈ F.filter fun i => (U ∩ usedV N i).card = 0 := mem_filter.mpr ⟨hi, h0⟩
            rw [hemp] at this; exact notMem_empty _ this
    omega
  obtain ⟨i1, hi1f⟩ := hZ_ne
  obtain ⟨hi1F, hi10⟩ := mem_filter.mp hi1f
  have hi1_cov : X ⊆ covV c i1 := by
    have h0 : (X \ covV c i1).card = 0 := Nat.le_zero.mp ((hmiss_le i1 hi1F).trans hi10.le)
    intro v hv; by_contra hnc
    have : v ∈ X \ covV c i1 := mem_sdiff.mpr ⟨hv, hnc⟩
    rw [card_eq_zero.mp h0] at this; exact notMem_empty _ this
  have hge4 : 4 ≤ ∑ i ∈ F.erase i1, (U ∩ usedV N i).card := by
    calc 4 = ∑ _i ∈ F.erase i1, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi1F, hF3]
      _ ≤ ∑ i ∈ F.erase i1, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
          have hne : i1 ≠ i := (mem_erase.mp hi).1.symm
          have hle4 := no_eq6_and_ge5 hT hc hpair hX6 hne hi1_cov
          have hsp := card_sdiff_add_card_inter X (covV c i)
          have hml := hmiss_le i (mem_of_mem_erase hi)
          omega
  have hle2 := (sum_le_sum_of_subset_of_nonneg (erase_subset i1 F) fun _ _ _ => Nat.zero_le _).trans hM
  omega

lemma hall_star_6_4_2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF4 : F.card = 4) (hU6 : 6 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 2 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 2 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle4 : S.card ≤ 4 := (card_le_card hSF).trans hF4.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  by_cases hS3 : S.card = 3
  · have hBemp : B = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨X, hXU, hX6⟩ := exists_subset_card_eq hU6
    have hmiss_le : ∀ i ∈ S, (X \ covV c i).card ≤ (U ∩ usedV N i).card := fun i hi => by
      have hsub := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi
      rw [show (S.biUnion fun j => (U \ covV c j) \ usedV N j) = ∅ from hBemp, sdiff_empty] at hsub
      exact card_le_card ((sdiff_subset_sdiff hXU Subset.rfl).trans hsub)
    have hZ_ne : (S.filter fun i => (U ∩ usedV N i).card = 0).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hge3 : 3 ≤ ∑ i ∈ S, (U ∩ usedV N i).card := by
        calc 3 = ∑ _i ∈ S, 1 := by rw [sum_const, smul_eq_mul, hS3]
          _ ≤ ∑ i ∈ S, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
              by_contra hlt
              have h0 : (U ∩ usedV N i).card = 0 := by omega
              have : i ∈ S.filter fun i => (U ∩ usedV N i).card = 0 := mem_filter.mpr ⟨hi, h0⟩
              rw [hemp] at this; exact notMem_empty _ this
      omega
    obtain ⟨i1, hi1f⟩ := hZ_ne
    obtain ⟨hi1S, hi10⟩ := mem_filter.mp hi1f
    have hi1_cov : X ⊆ covV c i1 := by
      have h0 : (X \ covV c i1).card = 0 := Nat.le_zero.mp ((hmiss_le i1 hi1S).trans hi10.le)
      intro v hv; by_contra hnc
      have : v ∈ X \ covV c i1 := mem_sdiff.mpr ⟨hv, hnc⟩
      rw [card_eq_zero.mp h0] at this; exact notMem_empty _ this
    have hge4 : 4 ≤ ∑ i ∈ S.erase i1, (U ∩ usedV N i).card := by
      calc 4 = ∑ _i ∈ S.erase i1, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi1S, hS3]
        _ ≤ ∑ i ∈ S.erase i1, (U ∩ usedV N i).card := sum_le_sum fun i hi => by
            have hle4 := no_eq6_and_ge5 hT hc hpair hX6 (mem_erase.mp hi).1.symm hi1_cov
            have hsp := card_sdiff_add_card_inter X (covV c i)
            have hml := hmiss_le i (mem_of_mem_erase hi)
            omega
    have hle2 := (sum_le_sum_of_subset_of_nonneg (erase_subset i1 S) fun _ _ _ => Nat.zero_le _).trans hSM
    omega
  · have hS4 : S.card = 4 := by omega
    have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
    have hcost := sum_miss_cost_bound hT (c := c) S X
    have hsc := sum_colClass_le_two_mul hpair S
    have hsm : ∑ i ∈ S, (X \ covV c i).card ≤ 2 := by
      calc ∑ i ∈ S, (X \ covV c i).card
          ≤ ∑ i ∈ S, (U ∩ usedV N i).card := sum_le_sum fun i hi =>
            card_le_card ((sdiff_subset_sdiff hXsub Subset.rfl).trans
              (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))
        _ ≤ 2 := hSM
    rw [hS4, hX5] at hcost
    rw [hS4] at hsc
    have hch5 : Nat.choose 5 2 = 10 := by decide
    rw [hch5] at hcost
    omega

lemma hall_star_7_5_3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU7 : 7 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 2)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 3 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 3 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle5 : S.card ≤ 5 := (card_le_card hSF).trans hF5.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 2 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    have hge3 : 3 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
      calc 3 = ∑ _i ∈ S, 1 := by rw [sum_const, smul_eq_mul, hS3]
        _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
            have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
            have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
              (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
            omega
    have := hsm_le (U \ B) Subset.rfl; omega
  · by_cases hS4 : S.card = 4
    · have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS4, hX6] at hcost; rw [hS4] at hsc
      have hch6 : Nat.choose 6 2 = 15 := by decide
      rw [hch6] at hcost; omega
    · have hS5 : S.card = 5 := by omega
      have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS5, hX5] at hcost; rw [hS5] at hsc
      have hch5 : Nat.choose 5 2 = 10 := by decide
      rw [hch5] at hcost; omega

lemma hall_star_8_5_3 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF5 : F.card = 5) (hU8 : 8 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 5)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 3 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 3 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle5 : S.card ≤ 5 := (card_le_card hSF).trans hF5.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 5 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB8 : 8 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    have hge6 : 6 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
      calc 6 = ∑ _i ∈ S, 2 := by rw [sum_const, smul_eq_mul, hS3]
        _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
            have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
            have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
              (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
            omega
    have := hsm_le (U \ B) Subset.rfl; omega
  · by_cases hS4 : S.card = 4
    · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS4, hX7] at hcost; rw [hS4] at hsc
      have hch7 : Nat.choose 7 2 = 21 := by decide
      rw [hch7] at hcost; omega
    · have hS5 : S.card = 5 := by omega
      have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
      have hcost := sum_miss_cost_bound hT (c := c) S X
      have hsc := sum_colClass_le_two_mul hpair S
      have hsm := hsm_le X hXsub
      rw [hS5, hX6] at hcost; rw [hS5] at hsc
      have hch6 : Nat.choose 6 2 = 15 := by decide
      rw [hch6] at hcost; omega

lemma hall_star_9_6_4 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF6 : F.card = 6) (hU9 : 9 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 6)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 4 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 4 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle6 : S.card ≤ 6 := (card_le_card hSF).trans hF6.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 6 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 6 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB9 : 9 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    have hge9 : 9 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
      calc 9 = ∑ _i ∈ S, 3 := by rw [sum_const, smul_eq_mul, hS3]
        _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
            have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
            have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
              (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
            omega
    have := hsm_le (U \ B) Subset.rfl; omega
  · by_cases hS4 : S.card = 4
    · have hUB8 : 8 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
      have hge8 : 8 ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := by
        calc 8 = ∑ _i ∈ S, 2 := by rw [sum_const, smul_eq_mul, hS4]
          _ ≤ ∑ i ∈ S, ((U \ B) \ covV c i).card := sum_le_sum fun i _ => by
              have hsp := card_sdiff_add_card_inter (U \ B) (covV c i)
              have hc6 : ((U \ B) ∩ covV c i).card ≤ 6 :=
                (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
              omega
      have := hsm_le (U \ B) Subset.rfl; omega
    · by_cases hS5 : S.card = 5
      · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
        obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
        have hcost := sum_miss_cost_bound hT (c := c) S X
        have hsc := sum_colClass_le_two_mul hpair S
        have hsm := hsm_le X hXsub
        rw [hS5, hX7] at hcost; rw [hS5] at hsc
        have hch7 : Nat.choose 7 2 = 21 := by decide
        rw [hch7] at hcost; omega
      · have hS6 : S.card = 6 := by omega
        have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
        obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
        have hcost := sum_miss_cost_bound hT (c := c) S X
        have hsc := sum_colClass_le_two_mul hpair S
        have hsm := hsm_le X hXsub
        rw [hS6, hX6] at hcost; rw [hS6] at hsc
        have hch6 : Nat.choose 6 2 = 15 := by decide
        rw [hch6] at hcost; omega

/-- `hall_star_7_4_2`: pick 2 edges from 4 free colors into `|U| ≥ 7` with `M ≤ 4`. -/
lemma hall_star_7_4_2 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF4 : F.card = 4) (hU7 : 7 ≤ U.card)
    (hM : ∑ i ∈ F, (U ∩ usedV N i).card ≤ 4)
    (hF_free : ∀ i ∈ F, u ∈ uncV c i ∧ u ∉ usedV N i)
    (hU_sub : U ⊆ pNbr T u)
    (hU_new : ∀ v ∈ U, ({u, v} : Blk) ∉ usedEdges N) :
    ∃ (K : Finset Col7) (f : Col7 → Pt),
      K ⊆ F ∧ K.card = 2 ∧
      (∀ i ∈ K, f i ∈ U ∧ f i ∈ uncV c i ∧ f i ∉ usedV N i) ∧
      Set.InjOn f (K : Set Col7) ∧
      Compat7 T c (addStar N u K f) ∧
      degN (addStar N u K f) u = degN N u + 2 ∧
      (∀ w, degN N w ≤ degN (addStar N u K f) w) := by
  refine hall_star_of_miss hT hN (by omega) hF_free hU_sub hU_new fun S hSF hSgt hBlt => ?_
  have hSle4 : S.card ≤ 4 := (card_le_card hSF).trans hF4.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hSM : ∑ i ∈ S, (U ∩ usedV N i).card ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hSF fun _ _ _ => Nat.zero_le _).trans hM
  have hsm_le : ∀ X ⊆ U \ B, ∑ i ∈ S, (X \ covV c i).card ≤ 4 := fun X hX =>
    (sum_le_sum fun i hi =>
      card_le_card ((sdiff_subset_sdiff hX Subset.rfl).trans
        (sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi))).trans hSM
  by_cases hS3 : S.card = 3
  · have hUB7 : 7 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX7⟩ := exists_subset_card_eq hUB7
    have hsm := hsm_le X hXsub
    -- Every i in S has |(X \ covV c i)| >= 1, and at most one i in S has = 1 (else |covV i cap covV j| >= 5, violating card_uncV_union2_ge8)!
    have hge1 : ∀ i ∈ S, 1 ≤ (X \ covV c i).card := fun i _ => by
      have hsp := card_sdiff_add_card_inter X (covV c i)
      have hc6 : (X ∩ covV c i).card ≤ 6 :=
        (card_le_card inter_subset_right).trans ((card_covV_le hT c i).trans (by have := hpair i; omega))
      omega
    have hnot_two_eq1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ ((X \ covV c i).card = 1 ∧ (X \ covV c j).card = 1) := by
      intro i _ j _ hij ⟨hi1, hj1⟩
      have hsp_i := card_sdiff_add_card_inter X (covV c i)
      have hsp_j := card_sdiff_add_card_inter X (covV c j)
      have hci6 : (X ∩ covV c i).card = 6 := by omega
      have hcj6 : (X ∩ covV c j).card = 6 := by omega
      have hu := card_union_add_card_inter (X ∩ covV c i) (X ∩ covV c j)
      have hule7 : ((X ∩ covV c i) ∪ (X ∩ covV c j)).card ≤ 7 :=
        (card_le_card (union_subset inter_subset_left inter_subset_left)).trans hX7.le
      have hint5 : 5 ≤ (covV c i ∩ covV c j).card := by
        have hsub : (X ∩ covV c i) ∩ (X ∩ covV c j) ⊆ covV c i ∩ covV c j := fun v hv =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp (mem_inter.mp hv).2).2⟩
        have := card_le_card hsub; omega
      have hunc8 := card_uncV_union2_ge8 hT hij (hpair i) (hpair j)
      have hdisj : Disjoint (uncV c i ∪ uncV c j) (covV c i ∩ covV c j) :=
        disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          have h1 := (mem_inter.mp hv).1; have h2 := (mem_inter.mp hv).2
          rcases mem_union.mp h1 with hni | hnj
          · exact (mem_sdiff.mp hni).2 (mem_inter.mp h2).1
          · exact (mem_sdiff.mp hnj).2 (mem_inter.mp h2).2)
      have hle12 : (uncV c i ∪ uncV c j).card + (covV c i ∩ covV c j).card ≤ 12 := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
      omega
    obtain ⟨i1, i2, i3, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
    have hi1S : i1 ∈ S := by rw [hSeq]; simp
    have hi2S : i2 ∈ S := by rw [hSeq]; simp
    have hi3S : i3 ∈ S := by rw [hSeq]; simp
    have hsum_eq : ∑ i ∈ S, (X \ covV c i).card = (X \ covV c i1).card + (X \ covV c i2).card + (X \ covV c i3).card := by
      rw [hSeq, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
    have g1 := hge1 i1 hi1S; have g2 := hge1 i2 hi2S; have g3 := hge1 i3 hi3S
    have n12 := hnot_two_eq1 i1 hi1S i2 hi2S h12
    have n13 := hnot_two_eq1 i1 hi1S i3 hi3S h13
    have n23 := hnot_two_eq1 i2 hi2S i3 hi3S h23
    omega
  · have hS4 : S.card = 4 := by omega
    have hUB6 : 6 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hUB6
    have hcost := sum_miss_cost_bound hT (c := c) S X
    have hsc := sum_colClass_le_two_mul hpair S
    have hsm := hsm_le X hXsub
    rw [hS4, hX6] at hcost; rw [hS4] at hsc
    have hch6 : Nat.choose 6 2 = 15 := by decide
    rw [hch6] at hcost; omega

/-- Helper: `v ∉ pNbr T u` if `u` and `v` share a triple in `T`. -/
lemma not_mem_pNbr_of_triple {T : Spc} {u v : Pt} {t : Blk} (ht : t ∈ T) (hu : u ∈ t) (hv : v ∈ t) :
    v ∉ pNbr T u := fun h => (mem_filter.mp h).2.2 t ht ⟨hu, hv⟩

end E19M14Core


namespace E19M14Shared

open E19NineStar E19K7Core E19M15Balanced E19M14Core

lemma inter_card_ge_of_univ7 {A B : Finset Col7} :
    A.card + B.card ≤ 7 + (A ∩ B).card := by
  have hu := card_union_add_card_inter A B
  have hle : (A ∪ B).card ≤ 7 := (card_le_univ _).trans (by decide)
  omega

lemma pair_ne_of_not_eq {p q r s : Pt} (hpq : p ≠ q)
    (h : ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r))) : ({p, q} : Blk) ≠ {r, s} := by
  intro heq
  have hp : p ∈ ({r, s} : Blk) := heq ▸ by simp
  have hq : q ∈ ({r, s} : Blk) := heq ▸ by simp
  rcases mem_insert.mp hp with rfl | hp'
  · rcases mem_insert.mp hq with h' | hq'
    · exact hpq h'.symm
    · exact h (Or.inl ⟨rfl, mem_singleton.mp hq'⟩)
  · have hps : p = s := mem_singleton.mp hp'
    rcases mem_insert.mp hq with rfl | hq'
    · exact h (Or.inr ⟨hps, rfl⟩)
    · exact hpq (hps.trans (mem_singleton.mp hq').symm)

lemma pair_ne_left_eq {p q s : Pt} (hpq : p ≠ q) (hqs : q ≠ s) (hps : p ≠ s) : ({p, q} : Blk) ≠ {p, s} :=
  pair_ne_of_not_eq hpq (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hqs h; exact hps h)

lemma pair_ne_right_eq {p q r : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p, q} : Blk) ≠ {r, q} :=
  pair_ne_of_not_eq hpq (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpr h; exact hqr h)

lemma not_mem_usedV_addEdge {N : Col7 → Spc} {j i : Col7} {a b v : Pt}
    (h1 : i = j → v ≠ a ∧ v ≠ b) (h2 : v ∉ usedV N i) :
    v ∉ usedV (addEdge N j a b) i := by
  rw [usedV_addEdge]
  split_ifs with hij
  · simp only [mem_insert, not_or]
    exact ⟨(h1 hij).1, (h1 hij).2, h2⟩
  · exact h2

lemma usedV_addEdge_sub {N : Col7 → Spc} {j : Col7} {a b : Pt} {W : Blk}
    (ha : a ∈ W) (hb : b ∈ W) (hN : ∀ i, usedV N i ⊆ W) (i : Col7) :
    usedV (addEdge N j a b) i ⊆ W := by
  intro v hv; rw [usedV_addEdge] at hv
  split_ifs at hv
  · simp only [mem_insert] at hv
    rcases hv with rfl | rfl | hvN
    · exact ha
    · exact hb
    · exact hN i hvN
  · exact hN i hv

lemma not_mem_usedEdges_addEdge {N : Col7 → Spc} {j : Col7} {a b u v : Pt}
    (hne : ({u, v} : Blk) ≠ {a, b}) (hN : ({u, v} : Blk) ∉ usedEdges N) :
    ({u, v} : Blk) ∉ usedEdges (addEdge N j a b) := by
  rw [usedEdges_addEdge, mem_insert, not_or]; exact ⟨hne, hN⟩

lemma not_mem_usedEdges_addEdge_of_not_mem {N : Col7 → Spc} {j : Col7} {a b u v : Pt}
    (hv : v ≠ a ∧ v ≠ b) (hN : ({u, v} : Blk) ∉ usedEdges N) :
    ({u, v} : Blk) ∉ usedEdges (addEdge N j a b) := by
  refine not_mem_usedEdges_addEdge (fun heq => ?_) hN
  have : v ∈ ({a, b} : Blk) := heq ▸ by simp
  rcases mem_insert.mp this with h | h; exact hv.1 h; exact hv.2 (mem_singleton.mp h)

lemma not_mem_usedEdges_addEdge_of_left_not_mem {N : Col7 → Spc} {j : Col7} {a b u v : Pt}
    (hu : u ≠ a ∧ u ≠ b) (hN : ({u, v} : Blk) ∉ usedEdges N) :
    ({u, v} : Blk) ∉ usedEdges (addEdge N j a b) := by
  refine not_mem_usedEdges_addEdge (fun heq => ?_) hN
  have : u ∈ ({a, b} : Blk) := heq ▸ by simp
  rcases mem_insert.mp this with h | h; exact hu.1 h; exact hu.2 (mem_singleton.mp h)

lemma degN_empty_zero (v : Pt) : degN (fun _ : Col7 => (∅ : Spc)) v = 0 := by
  simp [degN, usedEdges_empty, d]

lemma degN_addEdge_ge (N : Col7 → Spc) (j : Col7) (a b w : Pt) :
    degN N w ≤ degN (addEdge N j a b) w := by
  simp only [degN, d, usedEdges_addEdge]
  exact card_le_card (filter_subset_filter _ (subset_insert _ _))

lemma not_mem_usedV_empty (i : Col7) (v : Pt) : v ∉ usedV (fun _ : Col7 => (∅ : Spc)) i := by
  rw [usedV_empty]; simp

lemma not_mem_usedEdges_empty (e : Blk) : e ∉ usedEdges (fun _ : Col7 => (∅ : Spc)) := by
  rw [usedEdges_empty]; simp

lemma usedV_empty_sub (W : Blk) (i : Col7) : usedV (fun _ : Col7 => (∅ : Spc)) i ⊆ W := by
  rw [usedV_empty]; exact empty_subset _

/-- Helper: number of vertices in S0 not in pNbr T u is at most 2 * d T u - |A|. -/
lemma card_pNbr_inter_ge {T : Spc} (hT : Packing T) {u : Pt} {S0 A : Blk}
    (hdisj : Disjoint S0 A) (huS0 : u ∉ S0) (huA : u ∉ A)
    (hA_miss : ∀ w ∈ A, w ∉ pNbr T u) :
    S0.card + A.card ≤ (pNbr T u ∩ S0).card + 2 * d T u := by
  have hsub : (S0 \ pNbr T u) ∪ A ⊆ (univ.erase u) \ pNbr T u := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => huS0 (h ▸ (mem_sdiff.mp h1).1), mem_univ _⟩, (mem_sdiff.mp h1).2⟩
    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => huA (h ▸ h2), mem_univ _⟩, hA_miss w h2⟩
  have hdisj' : Disjoint (S0 \ pNbr T u) A := disjoint_of_subset_left sdiff_subset hdisj
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj'] at hle
  have hpn : pNbr T u ⊆ univ.erase u := fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.1, mem_univ _⟩
  rw [card_sdiff_of_subset hpn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
  have hcard := card_pNbr hT u
  have hsp := card_sdiff_add_card_inter S0 (pNbr T u)
  rw [inter_comm] at hsp
  omega
end E19M14Shared


namespace E19M14H3
open E19NineStar E19K7Core E19M15Balanced E19M14Core E19M14Shared
/-- Exact ordered-pair double-counting inequality on `W = insert x R` and `S = univ \ W`. -/
lemma double_count_W_R {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1) :
    let R := univ.filter fun y => y ≠ x ∧ d T y = 2
    let r2 := (R.filter fun y => y ∈ pNbr T x).card
    let uncR := (R.offDiag.filter fun p => p.2 ∈ pNbr T p.1).card
    (R.card + 1) * R.card + 6 * T.card ≤
      (2 * r2 + uncR) + (11 - R.card) * (10 - R.card) + 4 + 8 * R.card := by
  intro R r2 uncR
  let W := insert x R
  let S := univ \ W
  have hxR : x ∉ R := fun h => (mem_filter.mp h).2.1 rfl
  have hW_card : W.card = R.card + 1 := card_insert_of_notMem hxR
  have hS_card : S.card = 11 - R.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW_card]; omega
  -- Helper: pairwise disjointness of `(t ∩ A).offDiag` over `t ∈ T` by Packing.linear!
  have hdisj_off : ∀ A : Blk, (T : Set Blk).PairwiseDisjoint (fun t => (t ∩ A).offDiag) := fun A t1 ht1 t2 ht2 hne => by
    rw [Function.onFun, disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ huv
    have h1 := mem_offDiag.mp (mem_inter.mp huv).1
    have h2 := mem_offDiag.mp (mem_inter.mp huv).2
    have hsub : ({u, v} : Blk) ⊆ t1 ∩ t2 := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp h1.1).1, (mem_inter.mp h2.1).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h1.2.1).1, (mem_inter.mp h2.2.1).1⟩
    have h2c := card_le_card hsub; rw [card_pair h1.2.2] at h2c
    have h1c := Packing.linear hT t1 ht1 t2 ht2 hne
    omega
  -- Per-triple algebraic identity: (t ∩ W).offDiag.card + 6 = (t ∩ S).offDiag.card + 4 * (t ∩ W).card
  have hper : ∀ t ∈ T, (t ∩ W).offDiag.card + 6 = (t ∩ S).offDiag.card + 4 * (t ∩ W).card := fun t ht => by
    have ht3 := Packing.size hT t ht
    have hsp : (t ∩ W).card + (t ∩ S).card = 3 := by
      have hd : Disjoint (t ∩ W) (t ∩ S) := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
        (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hv).2).2).2 (mem_inter.mp (mem_inter.mp hv).1).2)
      rw [← card_union_of_disjoint hd]
      have heq : (t ∩ W) ∪ (t ∩ S) = t := by
        ext v; simp only [S, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases hv : v ∈ W <;> simp [hv]
      rw [heq, ht3]
    rw [offDiag_card, offDiag_card]
    set a := (t ∩ W).card; set b := (t ∩ S).card
    have hb : b = 3 - a := by omega
    have ha3 : a ≤ 3 := by omega
    rw [hb]; interval_cases a <;> decide
  -- Sum over t in T
  have hsum_id : (∑ t ∈ T, (t ∩ W).offDiag.card) + 6 * T.card =
      (∑ t ∈ T, (t ∩ S).offDiag.card) + 4 * (∑ t ∈ T, (t ∩ W).card) := by
    have h1 := sum_congr rfl hper
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1
    omega
  -- Bound ∑ (t ∩ S).offDiag.card ≤ S.offDiag.card = (11 - R.card) * (10 - R.card)
  have hS_bound : ∑ t ∈ T, (t ∩ S).offDiag.card ≤ (11 - R.card) * (10 - R.card) := by
    rw [← card_biUnion (hdisj_off S)]
    have hsub : T.biUnion (fun t => (t ∩ S).offDiag) ⊆ S.offDiag := fun p hp => by
      obtain ⟨t, _, hpt⟩ := mem_biUnion.mp hp
      have h := mem_offDiag.mp hpt
      exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
    have hle := card_le_card hsub
    rw [offDiag_card, hS_card] at hle
    have h11 : R.card ≤ 11 := by
      have : R.card ≤ (univ : Blk).card := card_le_card (subset_univ _)
      rw [card_univ, Fintype.card_fin] at this
      have : R.card + 1 ≤ 12 := by rw [← hW_card]; exact (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
      omega
    have heq : (11 - R.card) * (11 - R.card) - (11 - R.card) = (11 - R.card) * (10 - R.card) := by
      cases h : 11 - R.card with
      | zero => simp
      | succ k =>
        have hk : 10 - R.card = k := by omega
        rw [hk, Nat.mul_succ, Nat.add_sub_cancel]
    omega
  -- Exact value ∑ (t ∩ W).card = 1 + 2 * R.card
  have hW_deg : ∑ t ∈ T, (t ∩ W).card = 1 + 2 * R.card := by
    have hdc : ∑ t ∈ T, (t ∩ W).card = ∑ v ∈ W, d T v := by
      simp only [d, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    rw [hdc, sum_insert hxR, hx]
    have hRsum : ∑ v ∈ R, d T v = 2 * R.card := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2.2, sum_const, smul_eq_mul, mul_comm]
    omega
  -- Exact partition of W.offDiag = CovW ∪ UncW
  let CovW := T.biUnion fun t => (t ∩ W).offDiag
  let UncW := W.offDiag.filter fun p => p.2 ∈ pNbr T p.1
  have hCov_card : CovW.card = ∑ t ∈ T, (t ∩ W).offDiag.card := card_biUnion (hdisj_off W)
  have hW_part : CovW.card + UncW.card = (R.card + 1) * R.card := by
    have hdisj : Disjoint CovW UncW := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨t, htT, hpt⟩ := mem_biUnion.mp (mem_inter.mp hp).1
      have h1 := mem_offDiag.mp hpt
      have h2 := (mem_filter.mp (mem_inter.mp hp).2).2
      exact (mem_filter.mp h2).2.2 t htT ⟨(mem_inter.mp h1.1).1, (mem_inter.mp h1.2.1).1⟩)
    have hunion : CovW ∪ UncW = W.offDiag := by
      ext ⟨u, v⟩; simp only [CovW, UncW, mem_union, mem_biUnion, mem_filter, mem_offDiag, mem_inter]
      constructor
      · rintro (⟨t, _, ⟨_, hu⟩, ⟨_, hv⟩, huv⟩ | ⟨⟨hu, hv, huv⟩, _⟩)
        · exact ⟨hu, hv, huv⟩
        · exact ⟨hu, hv, huv⟩
      · rintro ⟨hu, hv, huv⟩
        by_cases hcov : ∃ t ∈ T, u ∈ t ∧ v ∈ t
        · obtain ⟨t, htT, hut, hvt⟩ := hcov
          exact Or.inl ⟨t, htT, ⟨hut, hu⟩, ⟨hvt, hv⟩, huv⟩
        · push Not at hcov
          exact Or.inr ⟨⟨hu, hv, huv⟩, mem_univ _, huv.symm, fun t ht ⟨h1, h2⟩ => hcov t ht h1 h2⟩
    rw [← card_union_of_disjoint hdisj, hunion, offDiag_card, hW_card, Nat.succ_mul, Nat.add_sub_cancel, mul_comm]
  -- UncW.card = 2 * r2 + uncR
  have hUncW_card : UncW.card = 2 * r2 + uncR := by
    let R2 := R.filter fun y => y ∈ pNbr T x
    let LeftX := R2.image fun y => (x, y)
    let RightX := R2.image fun y => (y, x)
    let MidR := R.offDiag.filter fun p => p.2 ∈ pNbr T p.1
    have hL : LeftX.card = r2 := card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
    have hR : RightX.card = r2 := card_image_of_injective _ fun a b h => (Prod.mk.inj h).1
    have hdisj_LR : Disjoint LeftX RightX := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨y1, hy1, h1⟩ := mem_image.mp (mem_inter.mp hp).1
      obtain ⟨y2, _, h2⟩ := mem_image.mp (mem_inter.mp hp).2
      have hxy : y1 = x := (Prod.mk.inj (h1.trans h2.symm)).2
      exact hxR (hxy ▸ (mem_filter.mp hy1).1))
    have hdisj_LM : Disjoint (LeftX ∪ RightX) MidR := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
      have hm := mem_offDiag.mp (mem_filter.mp (mem_inter.mp hp).2).1
      rcases mem_union.mp (mem_inter.mp hp).1 with h1 | h2
      · obtain ⟨y, _, rfl⟩ := mem_image.mp h1; exact hxR hm.1
      · obtain ⟨y, _, rfl⟩ := mem_image.mp h2; exact hxR hm.2.1)
    have heq : UncW = (LeftX ∪ RightX) ∪ MidR := by
      ext ⟨u, v⟩
      constructor
      · intro h
        obtain ⟨hoff, hvp⟩ := mem_filter.mp h
        obtain ⟨huW, hvW, huv⟩ := mem_offDiag.mp hoff
        dsimp only at huW hvW huv hvp
        rcases mem_insert.mp huW with hu | huR <;> rcases mem_insert.mp hvW with hv | hvR
        · exact absurd (hu.trans hv.symm) huv
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨v, mem_filter.mpr ⟨hvR, hu ▸ hvp⟩, by rw [hu]⟩))))
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨u, mem_filter.mpr ⟨huR, pNbr_symm (hv ▸ hvp)⟩, by rw [hv]⟩))))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨huR, hvR, huv⟩, hvp⟩))
      · intro h
        rcases mem_union.mp h with hLR | hM
        · rcases mem_union.mp hLR with hL' | hR'
          · obtain ⟨y, hy2, heq'⟩ := mem_image.mp hL'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
            obtain ⟨hyR, hyp⟩ := mem_filter.mp hy2
            exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_self _ _, mem_insert_of_mem hyR, (mem_filter.mp hyR).2.1.symm⟩, hyp⟩
          · obtain ⟨y, hy2, heq'⟩ := mem_image.mp hR'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
            obtain ⟨hyR, hyp⟩ := mem_filter.mp hy2
            exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem hyR, mem_insert_self _ _, (mem_filter.mp hyR).2.1⟩, pNbr_symm hyp⟩
        · obtain ⟨hoff, hvp⟩ := mem_filter.mp hM
          obtain ⟨huR, hvR, huv⟩ := mem_offDiag.mp hoff
          exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem huR, mem_insert_of_mem hvR, huv⟩, hvp⟩
    rw [heq, card_union_of_disjoint hdisj_LM, card_union_of_disjoint hdisj_LR, hL, hR]
    change r2 + r2 + uncR = 2 * r2 + uncR; omega
  omega

/-- Every PairedSeven coloring at |T| = 13 has a unique singleton color c0 with colClass c c0 = {t0},
and every other color has size 2. -/
lemma exists_singleton_at_13 {T : Spc} (h13 : T.card = 13)
    {c : ↑T → Col7} (hpair : ∀ i : Col7, (colClass c i).card ≤ 2) :
    ∃ (c0 : Col7) (t0 : Blk), t0 ∈ T ∧ colClass c c0 = {t0} ∧
      ∀ j : Col7, j ≠ c0 → (colClass c j).card = 2 := by
  have hsum : ∑ i : Col7, (colClass c i).card = 13 := by
    have hpart : T = univ.biUnion (colClass c) := by
      ext t; simp only [mem_biUnion, mem_univ, true_and, mem_colClass]
      exact ⟨fun ht => ⟨c ⟨t, ht⟩, ht, rfl⟩, fun ⟨_, ht, _⟩ => ht⟩
    have hdisj : ((univ : Finset Col7) : Set Col7).PairwiseDisjoint (colClass c) := fun i _ j _ hij => by
      rw [Function.onFun, disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨_, hc1⟩ := mem_colClass.mp (mem_inter.mp ht).1
      obtain ⟨_, hc2⟩ := mem_colClass.mp (mem_inter.mp ht).2
      exact hij (hc1.symm.trans hc2)
    rw [← card_biUnion hdisj, ← hpart, h13]
  have hex : ∃ c0 : Col7, (colClass c c0).card < 2 := by
    by_contra hall; push Not at hall
    have h14 : 14 ≤ ∑ i : Col7, (colClass c i).card := by
      calc 14 = ∑ _i : Col7, 2 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
        _ ≤ ∑ i : Col7, (colClass c i).card := sum_le_sum fun i _ => hall i
    omega
  obtain ⟨c0, hc0lt⟩ := hex
  have hrest_le : ∑ i ∈ (univ : Finset Col7).erase c0, (colClass c i).card ≤ 12 := by
    calc ∑ i ∈ (univ : Finset Col7).erase c0, (colClass c i).card
        ≤ ∑ _i ∈ (univ : Finset Col7).erase c0, 2 := sum_le_sum fun i _ => hpair i
      _ = 12 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hsp := add_sum_erase (univ : Finset Col7) (fun i => (colClass c i).card) (mem_univ c0)
  have hc0_1 : (colClass c c0).card = 1 := by omega
  have hrest_12 : ∑ i ∈ (univ : Finset Col7).erase c0, (colClass c i).card = 12 := by omega
  obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hc0_1
  have ht0T : t0 ∈ T := (mem_colClass.mp (show t0 ∈ colClass c c0 by rw [ht0_eq]; simp)).1
  refine ⟨c0, t0, ht0T, ht0_eq, fun j hj => ?_⟩
  have hsp2 := add_sum_erase ((univ : Finset Col7).erase c0) (fun i => (colClass c i).card) (mem_erase.mpr ⟨hj, mem_univ _⟩)
  have hrest2 : ∑ i ∈ ((univ : Finset Col7).erase c0).erase j, (colClass c i).card ≤ 10 := by
    calc ∑ i ∈ ((univ : Finset Col7).erase c0).erase j, (colClass c i).card
        ≤ ∑ _i ∈ ((univ : Finset Col7).erase c0).erase j, 2 := sum_le_sum fun i _ => hpair i
      _ = 10 := by
          rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hj, mem_univ _⟩),
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have := hpair j; omega

/-- Singleton swap at |T| = 13: given singleton `colClass c c0 = {t0}` and any `A ∈ T` disjoint from `t0`,
moving `A` into `c0` yields a PairedSeven coloring `c'` whose singleton is the color-partner `B` of `A`! -/
lemma singleton_swap {T : Spc} (hT : Packing T) (h13 : T.card = 13)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {c0 : Col7} {t0 : Blk} (hc0_eq : colClass c c0 = {t0})
    (hother2 : ∀ j : Col7, j ≠ c0 → (colClass c j).card = 2)
    {A : Blk} (hAT : A ∈ T) (hdisj : Disjoint A t0) :
    ∃ (c' : ↑T → Col7) (j0 : Col7) (B : Blk),
      (∀ X Y : ↑T, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c' X ≠ c' Y) ∧
      (∀ i : Col7, (colClass c' i).card ≤ 2) ∧
      B ∈ colClass c (c ⟨A, hAT⟩) ∧ B ≠ A ∧
      colClass c' j0 = {B} ∧ ∀ j : Col7, j ≠ j0 → (colClass c' j).card = 2 := by
  let j0 : Col7 := c ⟨A, hAT⟩
  have hAt0 : A ≠ t0 := fun h => by
    have h3 := Packing.size hT A hAT
    have hemp : A = ∅ := disjoint_self.mp (h ▸ hdisj)
    rw [hemp, card_empty] at h3; omega
  have hj0_ne : j0 ≠ c0 := fun h => hAt0 (mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨hAT, h⟩))
  have hA_j0 : A ∈ colClass c j0 := mem_colClass.mpr ⟨hAT, rfl⟩
  have her1 : ((colClass c j0).erase A).card = 1 := by rw [card_erase_of_mem hA_j0, hother2 j0 hj0_ne]
  obtain ⟨B, hBeq⟩ := card_eq_one.mp her1
  have hB_in : B ∈ (colClass c j0).erase A := by rw [hBeq]; simp
  have hBA : B ≠ A := (mem_erase.mp hB_in).1
  have hB_j0 : B ∈ colClass c j0 := mem_of_mem_erase hB_in
  let c' : ↑T → Col7 := fun X => if X.1 = A then c0 else c X
  have hc' : ∀ X Y : ↑T, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c' X ≠ c' Y := by
    intro X Y hXY hmeet
    dsimp only [c']
    split_ifs with hX hY hY2
    · exact absurd (Subtype.ext (hX.trans hY.symm)) hXY
    · intro hcy
      have hYt0 : Y.1 = t0 := mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨Y.2, hcy.symm⟩)
      obtain ⟨w, hw⟩ := hmeet
      exact disjoint_left.mp hdisj (hX ▸ (mem_inter.mp hw).1) (hYt0 ▸ (mem_inter.mp hw).2)
    · intro hcx
      have hXt0 : X.1 = t0 := mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨X.2, hcx⟩)
      obtain ⟨w, hw⟩ := hmeet
      exact disjoint_left.mp hdisj (hY2 ▸ (mem_inter.mp hw).2) (hXt0 ▸ (mem_inter.mp hw).1)
    · exact hc X Y hXY hmeet
  have hcl_c0 : colClass c' c0 = {A, t0} := by
    ext t; simp only [mem_colClass, mem_insert, mem_singleton, c']
    constructor
    · rintro ⟨htT, hct⟩
      split_ifs at hct with htA
      · exact Or.inl htA
      · exact Or.inr (mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨htT, hct⟩))
    · rintro (rfl | ht)
      · exact ⟨hAT, by simp⟩
      · rw [ht]
        obtain ⟨ht0T, hct0⟩ := mem_colClass.mp (show t0 ∈ colClass c c0 by rw [hc0_eq]; simp)
        exact ⟨ht0T, by rw [if_neg hAt0.symm]; exact hct0⟩
  have hcl_j0 : colClass c' j0 = {B} := by
    ext t; simp only [mem_colClass, mem_singleton, c']
    constructor
    · rintro ⟨htT, hct⟩
      split_ifs at hct with htA
      · exact absurd hct.symm hj0_ne
      · exact mem_singleton.mp (hBeq ▸ mem_erase.mpr ⟨htA, mem_colClass.mpr ⟨htT, hct⟩⟩)
    · rintro rfl
      obtain ⟨hBT, hcB⟩ := mem_colClass.mp hB_j0
      exact ⟨hBT, by rw [if_neg hBA]; exact hcB⟩
  have hcl_other : ∀ j : Col7, j ≠ c0 → j ≠ j0 → colClass c' j = colClass c j := fun j hjc hjj => by
    ext t; simp only [mem_colClass, c']
    constructor
    · rintro ⟨htT, hct⟩
      split_ifs at hct with htA
      · exact absurd hct.symm hjc
      · exact ⟨htT, hct⟩
    · rintro ⟨htT, hct⟩
      have htA : t ≠ A := fun h => hjj (by subst h; exact hct.symm)
      exact ⟨htT, by rw [if_neg htA]; exact hct⟩
  have hpair' : ∀ i : Col7, (colClass c' i).card ≤ 2 := fun i => by
    by_cases hi0 : i = c0
    · rw [hi0, hcl_c0, card_pair hAt0]
    · by_cases hij : i = j0
      · rw [hij, hcl_j0, card_singleton]; omega
      · rw [hcl_other i hi0 hij]; exact hpair i
  refine ⟨c', j0, B, hc', hpair', hB_j0, hBA, hcl_j0, fun j hj => ?_⟩
  by_cases hj0 : j = c0
  · rw [hj0, hcl_c0, card_pair hAt0]
  · rw [hcl_other j hj0 hj]; exact hother2 j hj0

/-- Lower bound on triples in T disjoint from t0: |{A ∈ T | Disjoint A t0}| ≥ T.card - 1 - ∑ v ∈ t0, (d T v - 1). -/
lemma card_disj_ge {T : Spc} (hT : Packing T) {t0 : Blk} (ht0 : t0 ∈ T) :
    T.card ≤ (T.filter fun A => Disjoint A t0).card + 1 + ∑ v ∈ t0, (d T v - 1) := by
  let Meet := (T.erase t0).filter fun A => ¬ Disjoint A t0
  have hsub : Meet ⊆ t0.biUnion fun v => (T.filter fun A => v ∈ A).erase t0 := fun A hA => by
    obtain ⟨hAer, hnd⟩ := mem_filter.mp hA
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvA, hvt0⟩ := hnd
    exact mem_biUnion.mpr ⟨v, hvt0, mem_erase.mpr ⟨(mem_erase.mp hAer).1, mem_filter.mpr ⟨mem_of_mem_erase hAer, hvA⟩⟩⟩
  have hMeet_le : Meet.card ≤ ∑ v ∈ t0, (d T v - 1) := by
    calc Meet.card ≤ (t0.biUnion fun v => (T.filter fun A => v ∈ A).erase t0).card := card_le_card hsub
      _ ≤ ∑ v ∈ t0, ((T.filter fun A => v ∈ A).erase t0).card := card_biUnion_le
      _ = ∑ v ∈ t0, (d T v - 1) := sum_congr rfl fun v hv => card_erase_of_mem (mem_filter.mpr ⟨ht0, hv⟩)
  have hpart : (T.erase t0).card = (T.filter fun A => Disjoint A t0).card + Meet.card := by
    have hd : Disjoint (T.filter fun A => Disjoint A t0) Meet := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun A hA =>
      (mem_filter.mp (mem_inter.mp hA).2).2 (mem_filter.mp (mem_inter.mp hA).1).2)
    have hu : (T.filter fun A => Disjoint A t0) ∪ Meet = T.erase t0 := by
      ext A; simp only [Meet, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hAT, hdisj⟩ | ⟨⟨hAne, hAT⟩, _⟩)
        · refine ⟨fun h => ?_, hAT⟩
          have h3 := Packing.size hT t0 ht0
          have hemp : t0 = ∅ := disjoint_self.mp (h ▸ hdisj)
          rw [hemp, card_empty] at h3; omega
        · exact ⟨hAne, hAT⟩
      · rintro ⟨hAne, hAT⟩
        by_cases h : Disjoint A t0
        · exact Or.inl ⟨hAT, h⟩
        · exact Or.inr ⟨⟨hAne, hAT⟩, h⟩
    rw [← hu, card_union_of_disjoint hd]
  rw [card_erase_of_mem ht0] at hpart
  have hTpos : 1 ≤ T.card := card_pos.mpr ⟨t0, ht0⟩
  omega

/-- Generic 1-swap avoidance lemma at |T| = 13: given a bad set `Bad ⊆ T` and singleton `t0 ∈ T`,
if `t0 ∈ Bad` and `(Bad.erase t0).card < (T.filter fun A => Disjoint A t0).card`,
then 1 swap yields a PairedSeven coloring whose singleton `B ∉ Bad`! -/
lemma singleton_swap_avoid {T : Spc} (hT : Packing T) (h13 : T.card = 13)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {c0 : Col7} {t0 : Blk} (hc0_eq : colClass c c0 = {t0})
    (hother2 : ∀ j : Col7, j ≠ c0 → (colClass c j).card = 2)
    {Bad : Spc} (hlt : (Bad.erase t0).card < (T.filter fun A => Disjoint A t0).card) :
    ∃ (c' : ↑T → Col7) (j0 : Col7) (B : Blk),
      (∀ X Y : ↑T, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c' X ≠ c' Y) ∧
      (∀ i : Col7, (colClass c' i).card ≤ 2) ∧
      B ∈ T ∧ B ∉ Bad ∧ colClass c' j0 = {B} ∧ ∀ j : Col7, j ≠ j0 → (colClass c' j).card = 2 := by
  let D := T.filter fun A => Disjoint A t0
  -- Map each A in D to its color-partner partner(A) in T \ {t0}
  have hhas_p : ∀ (A : Blk) (hA : A ∈ D), ∃ B ∈ T, B ∈ colClass c (c ⟨A, (mem_filter.mp hA).1⟩) ∧ B ≠ A ∧ B ≠ t0 := fun A hA => by
    have hAT := (mem_filter.mp hA).1
    have hdisj := (mem_filter.mp hA).2
    have hAt0 : A ≠ t0 := fun h => by
      have h3 := Packing.size hT A hAT; have hemp : A = ∅ := disjoint_self.mp (h ▸ hdisj); rw [hemp, card_empty] at h3; omega
    have hjne : c ⟨A, hAT⟩ ≠ c0 := fun h => hAt0 (mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨hAT, h⟩))
    have hA_j : A ∈ colClass c (c ⟨A, hAT⟩) := mem_colClass.mpr ⟨hAT, rfl⟩
    have her1 : ((colClass c (c ⟨A, hAT⟩)).erase A).card = 1 := by rw [card_erase_of_mem hA_j, hother2 _ hjne]
    obtain ⟨B, hBeq⟩ := card_eq_one.mp her1
    have hB_in : B ∈ (colClass c (c ⟨A, hAT⟩)).erase A := by rw [hBeq]; simp
    have hB_j : B ∈ colClass c (c ⟨A, hAT⟩) := mem_of_mem_erase hB_in
    obtain ⟨hBT, hcB⟩ := mem_colClass.mp hB_j
    have hBt0 : B ≠ t0 := fun h => hjne (by
      have : t0 ∈ colClass c c0 := by rw [hc0_eq]; simp
      obtain ⟨_, hct0⟩ := mem_colClass.mp this
      exact hcB.symm.trans (by subst h; exact hct0))
    exact ⟨B, hBT, hB_j, (mem_erase.mp hB_in).1, hBt0⟩
  choose partner hpartner using hhas_p
  have hinj : ∀ (A1 : Blk) (h1 : A1 ∈ D) (A2 : Blk) (h2 : A2 ∈ D), partner A1 h1 = partner A2 h2 → A1 = A2 := by
    intro A1 h1 A2 h2 heq
    have hB1 := (hpartner A1 h1).2.1
    have hB2 := (hpartner A2 h2).2.1
    obtain ⟨hB1T, hcB1⟩ := mem_colClass.mp hB1
    obtain ⟨hB2T, hcB2⟩ := mem_colClass.mp (heq ▸ hB2)
    have hcol_eq : c ⟨A1, (mem_filter.mp h1).1⟩ = c ⟨A2, (mem_filter.mp h2).1⟩ := hcB1.symm.trans hcB2
    have hA1_in : A1 ∈ colClass c (c ⟨A1, (mem_filter.mp h1).1⟩) := mem_colClass.mpr ⟨(mem_filter.mp h1).1, rfl⟩
    have hA2_in : A2 ∈ colClass c (c ⟨A1, (mem_filter.mp h1).1⟩) := mem_colClass.mpr ⟨(mem_filter.mp h2).1, hcol_eq.symm⟩
    have hAt0 : A1 ≠ t0 := fun h => by
      have h3 := Packing.size hT A1 (mem_filter.mp h1).1
      have hemp : A1 = ∅ := disjoint_self.mp (h ▸ (mem_filter.mp h1).2); rw [hemp, card_empty] at h3; omega
    have hjne : c ⟨A1, (mem_filter.mp h1).1⟩ ≠ c0 := fun h => hAt0 (mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨(mem_filter.mp h1).1, h⟩))
    have hcl_card : (colClass c (c ⟨A1, (mem_filter.mp h1).1⟩)).card = 2 := hother2 _ hjne
    have hpair_eq : colClass c (c ⟨A1, (mem_filter.mp h1).1⟩) = {partner A1 h1, A1} :=
      (eq_of_subset_of_card_le (fun t ht => by simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact hB1; exact hA1_in)
        (by rw [card_pair (hpartner A1 h1).2.2.1, hcl_card])).symm
    rcases mem_insert.mp (hpair_eq ▸ hA2_in) with h | h
    · exact absurd (heq.symm.trans h.symm) (hpartner A2 h2).2.2.1
    · exact (mem_singleton.mp h).symm
  -- Image of D under partner has size D.card > (Bad.erase t0).card, so some A in D has partner(A) not in Bad.erase t0!
  let Img := D.attach.image fun A => partner A.1 A.2
  have hImg_card : Img.card = D.card := by
    rw [card_image_of_injective _ (fun a b h => Subtype.ext (hinj a.1 a.2 b.1 b.2 h)), card_attach]
  have hnot_sub : ¬ Img ⊆ Bad.erase t0 := fun hsub => by
    have := card_le_card hsub; change (Bad.erase t0).card < D.card at hlt; omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨B0, hB0_img, hB0_notBad⟩ := hnot_sub
  obtain ⟨⟨A, hAD⟩, _, rfl⟩ := mem_image.mp hB0_img
  obtain ⟨c', j0, B, hc', hpair', hB_j0, hBA, hcl_j0, hoth'⟩ :=
    singleton_swap hT h13 hc hpair hc0_eq hother2 (mem_filter.mp hAD).1 (mem_filter.mp hAD).2
  have hB_eq : B = partner A hAD := by
    have hAT := (mem_filter.mp hAD).1
    have hAt0 : A ≠ t0 := fun h => by
      have h3 := Packing.size hT A hAT; have hemp : A = ∅ := disjoint_self.mp (h ▸ (mem_filter.mp hAD).2); rw [hemp, card_empty] at h3; omega
    have hjne : c ⟨A, hAT⟩ ≠ c0 := fun h => hAt0 (mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨hAT, h⟩))
    have hA_j : A ∈ colClass c (c ⟨A, hAT⟩) := mem_colClass.mpr ⟨hAT, rfl⟩
    have her1 : ((colClass c (c ⟨A, hAT⟩)).erase A).card = 1 := by rw [card_erase_of_mem hA_j, hother2 _ hjne]
    exact card_le_one.mp her1.le B (mem_erase.mpr ⟨hBA, hB_j0⟩) (partner A hAD) (mem_erase.mpr ⟨(hpartner A hAD).2.2.1, (hpartner A hAD).2.1⟩)
  have hBnBad : B ∉ Bad := fun h => hB0_notBad (mem_erase.mpr ⟨(hpartner A hAD).2.2.2, hB_eq ▸ h⟩)
  exact ⟨c', j0, B, hc', hpair', hB_eq ▸ (hpartner A hAD).1, hBnBad, hcl_j0, hoth'⟩

/-- Helper: given singleton `colClass c j0 = {B}` with `B.card = 3`, and `S0 = uncV c j0 \ W`,
any `v` satisfies `(pNbr T v).card <= (pNbr T v ∩ S0).card + 3 + ((W \ B) ∩ pNbr T v).card`. -/
lemma card_pNbr_inter_S0_ge {T : Spc} {c : ↑T → Col7} {j0 : Col7} {B W : Blk}
    (hB3 : B.card = 3) (hcl : colClass c j0 = {B}) (v : Pt) :
    (pNbr T v).card ≤ (pNbr T v ∩ (uncV c j0 \ W)).card + 3 + ((W \ B) ∩ pNbr T v).card := by
  have hcov_eq : covV c j0 = B := by rw [covV, hcl, singleton_biUnion, id]
  have hsub : pNbr T v \ (uncV c j0 \ W) ⊆ B ∪ ((W \ B) ∩ pNbr T v) := fun u hu => by
    obtain ⟨hup, hun⟩ := mem_sdiff.mp hu
    by_cases huB : u ∈ B
    · exact mem_union.mpr (Or.inl huB)
    · refine mem_union.mpr (Or.inr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_, huB⟩, hup⟩))
      by_contra huW
      exact hun (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcov_eq ▸ huB⟩, huW⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hsp := card_sdiff_add_card_inter (pNbr T v) (uncV c j0 \ W)
  omega

/-- Helper: if `colClass c j0 = {B}` and `u ∉ B`, then `u ∈ uncV c j0`. -/
lemma mem_uncV_of_singleton {T : Spc} {c : ↑T → Col7} {j0 : Col7} {B : Blk}
    (hcl : colClass c j0 = {B}) {u : Pt} (hu : u ∉ B) : u ∈ uncV c j0 :=
  mem_uncV.mpr fun A hA => by
    have : A.1 = B := mem_singleton.mp (hcl ▸ mem_colClass.mpr ⟨A.2, hA⟩)
    exact this ▸ hu

/-- Helper: if `colClass c j0 = {B}` and `u ∈ B`, then `j0 ∉ freeC c u`. -/
lemma not_mem_freeC_of_singleton {T : Spc} {c : ↑T → Col7} {j0 : Col7} {B : Blk}
    (hcl : colClass c j0 = {B}) {u : Pt} (hu : u ∈ B) : j0 ∉ freeC c u := fun h => by
  have hunc := (mem_filter.mp h).2
  have hBT : B ∈ T := (mem_colClass.mp (show B ∈ colClass c j0 by rw [hcl]; simp)).1
  have hcB : c ⟨B, hBT⟩ = j0 := (mem_colClass.mp (show B ∈ colClass c j0 by rw [hcl]; simp)).2
  exact mem_uncV.mp hunc ⟨B, hBT⟩ hcB hu

/-- Subcase 1 of (1, 2): `K_3` on `R = {y1, z1, z2}` (`z1, z2 ∈ pNbr T x`, `z1, z2 ∈ pNbr T y1`, `z2 ∈ pNbr T z1`). -/
lemma solve_13_12_sub1 {T : Spc} (hT : Packing T) {x y1 z1 z2 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, z1, z2})
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hz12 : z1 ≠ z2)
    (hy1x_np : y1 ∉ pNbr T x) (hz1x : z1 ∈ pNbr T x) (hz2x : z2 ∈ pNbr T x)
    (hz1y1 : z1 ∈ pNbr T y1) (hz2y1 : z2 ∈ pNbr T y1) (hz2z1 : z2 ∈ pNbr T z1)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2) :
    SaturatedRecovery T := by
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz1_m : z1 ≠ x ∧ d T z1 = 2 := (mem_filter.mp (show z1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz2_m : z2 ≠ x ∧ d T z2 = 2 := (mem_filter.mp (show z2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hFz1 : (freeC c z1).card = 5 := by have := card_freeC hc z1; omega
  have hFz2 : (freeC c z2).card = 5 := by have := card_freeC hc z2; omega
  have hc_1z1 : 3 ≤ (freeC c y1 ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c z1); omega
  have hc_1z2 : 3 ≤ (freeC c y1 ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c z2); omega
  have hc_z12 : 3 ≤ (freeC c z1 ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c z1) (B := freeC c z2); omega
  have hc_xz1 : 4 ≤ (freeC c x ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z1); omega
  have hc_xz2 : 4 ≤ (freeC c x ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z2); omega
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (freeC c y1 ∩ freeC c z1).card)
  obtain ⟨c2, hc2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c y1 ∩ freeC c z2) (a := c1); omega : 0 < ((freeC c y1 ∩ freeC c z2).erase c1).card)
  have hc21 : c2 ≠ c1 := (mem_erase.mp hc2).1; have hc2_in := mem_of_mem_erase hc2
  obtain ⟨c5, hc5⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c z1 ∩ freeC c z2) {c1, c2}
    have hi : ((freeC c z1 ∩ freeC c z2) ∩ {c1, c2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c z1 ∩ freeC c z2) \ {c1, c2}).card)
  have hc5_in := (mem_sdiff.mp hc5).1
  have hc51 : c5 ≠ c1 := fun h => (mem_sdiff.mp hc5).2 (by simp [h])
  have hc52 : c5 ≠ c2 := fun h => (mem_sdiff.mp hc5).2 (by simp [h])
  obtain ⟨c3, hc3⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z1) {c1, c5}
    have hi : ((freeC c x ∩ freeC c z1) ∩ {c1, c5}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c z1) \ {c1, c5}).card)
  have hc3_in := (mem_sdiff.mp hc3).1
  have hc31 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
  have hc35 : c3 ≠ c5 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
  obtain ⟨c4, hc4⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {c2, c3, c5}
    have h3 : ({c2, c3, c5} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have hi : ((freeC c x ∩ freeC c z2) ∩ {c2, c3, c5}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
    omega : 0 < ((freeC c x ∩ freeC c z2) \ {c2, c3, c5}).card)
  have hc4_in := (mem_sdiff.mp hc4).1
  have hc42 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  have hc43 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  have hc45 : c4 ≠ c5 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  let N0 : Col7 → Spc := fun _ => ∅
  have he1 : ({y1, z1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
  let N1 := addEdge N0 c1 y1 z1
  have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hy1z1 hz1y1
    (mem_filter.mp (mem_inter.mp hc1).1).2 (mem_filter.mp (mem_inter.mp hc1).2).2
    (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
  have he2 : ({y1, z2} : Blk) ∉ usedEdges N1 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hy1z2 hz12.symm hy1z1) (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 c2 y1 z2
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hy1z2 hz2y1
    (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hc21) (not_mem_usedV_empty _ _))
    (not_mem_usedV_addEdge (fun h => absurd h hc21) (not_mem_usedV_empty _ _)) he2
  have he3 : ({z1, z2} : Blk) ∉ usedEdges N2 :=
    not_mem_usedEdges_addEdge (pair_ne_right_eq hz12 hy1z1.symm hy1z2.symm)
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hy1z2.symm, hz12.symm⟩ (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 c5 z1 z2
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hz12 hz2z1
    (mem_filter.mp (mem_inter.mp hc5_in).1).2 (mem_filter.mp (mem_inter.mp hc5_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hc52) (not_mem_usedV_addEdge (fun h => absurd h hc51) (not_mem_usedV_empty _ _)))
    (not_mem_usedV_addEdge (fun h => absurd h hc52) (not_mem_usedV_addEdge (fun h => absurd h hc51) (not_mem_usedV_empty _ _))) he3
  have he4 : ({x, z1} : Blk) ∉ usedEdges N3 :=
    not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (not_mem_usedEdges_empty _)))
  let N4 := addEdge N3 c3 x z1
  have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hz1_m.1.symm hz1x
    (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hc35)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz2_m.1.symm⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hc31) (not_mem_usedV_empty _ _))))
    (not_mem_usedV_addEdge (fun h => absurd h hc35)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1z1.symm, hz12⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hc31) (not_mem_usedV_empty _ _)))) he4
  have he5 : ({x, z2} : Blk) ∉ usedEdges N4 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (not_mem_usedEdges_empty _))))
  let N5 := addEdge N4 c4 x z2
  have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hz2_m.1.symm hz2x
    (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hc43)
      (not_mem_usedV_addEdge (fun h => absurd h hc45)
        (not_mem_usedV_addEdge (fun h => absurd h hc42)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (not_mem_usedV_empty _ _)))))
    (not_mem_usedV_addEdge (fun h => absurd h hc43)
      (not_mem_usedV_addEdge (fun h => absurd h hc45)
        (not_mem_usedV_addEdge (fun h => absurd h hc42)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (not_mem_usedV_empty _ _))))) he5
  have hnot5 : ∀ v, v ≠ x → v ≠ y1 → v ≠ z1 → v ≠ z2 → ∀ i, v ∉ usedV N5 i := fun v hvx hv1 hvz1 hvz2 i =>
    not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (not_mem_usedV_empty _ _)))))
  have hnot5e : ∀ u v, v ≠ x → v ≠ y1 → v ≠ z1 → v ≠ z2 → ({u, v} : Blk) ∉ usedEdges N5 := fun u v hvx hv1 hvz1 hvz2 =>
    not_mem_usedEdges_addEdge_of_not_mem ⟨hvx, hvz2⟩
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hvx, hvz1⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hvz1, hvz2⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨hv1, hvz2⟩
            (not_mem_usedEdges_addEdge_of_not_mem ⟨hv1, hvz1⟩ (not_mem_usedEdges_empty _)))))
  have hx1_np : x ∉ pNbr T y1 := fun h => hy1x_np (pNbr_symm h)
  -- Step 1: y1 via hall_star_5_3_1 (M = 0)
  let Fy1' := (freeC c y1) \ {c1, c2}
  have hFy1' : Fy1'.card = 3 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hc1).1; exact (mem_inter.mp hc2_in).1),
      card_pair hc21.symm, hFy1]
  let Uy1' := (pNbr T y1) \ {z1, z2}
  have hUy1' : 5 ≤ Uy1'.card := by
    have := card_pNbr hT y1
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1y1; exact hz2y1),
      card_pair hz12]; omega
  have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N5 i).card ≤ 1 := by
    have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N5 i).card = 0 := fun i _ => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
      have hvp := (mem_sdiff.mp hvU).1
      exact hnot5 v (fun h => hx1_np (h ▸ hvp)) (mem_filter.mp hvp).2.1
        (fun h => (mem_sdiff.mp hvU).2 (by simp [h])) (fun h => (mem_sdiff.mp hvU).2 (by simp [h])) i hvu)
    rw [sum_congr rfl h0, sum_const_zero]; omega
  obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN6, hd6_1, hd6_le⟩ :=
    hall_star_5_3_1 hT hc hpair hN5 hFy1' hUy1' hMy1
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hi2 : i ≠ c2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1z1, hy1z2⟩)
              (not_mem_usedV_addEdge (fun h => absurd h hi2)
                (not_mem_usedV_addEdge (fun h => absurd h hi1) (not_mem_usedV_empty _ _)))))⟩)
      sdiff_subset
      (fun v hv => by
        have hvp := (mem_sdiff.mp hv).1
        exact hnot5e y1 v (fun h => hx1_np (h ▸ hvp)) (mem_filter.mp hvp).2.1
          (fun h => (mem_sdiff.mp hv).2 (by simp [h])) (fun h => (mem_sdiff.mp hv).2 (by simp [h])))
  let N6 := addStar N5 y1 Ky1 fy1
  change Compat7 T c N6 at hN6; change degN N6 y1 = degN N5 y1 + 1 at hd6_1; change ∀ w, degN N5 w ≤ degN N6 w at hd6_le
  -- Step 2: x via hall_star_6_4_2 (|U| = 7 >= 6, M <= 1 <= 2)
  let Fx' := (freeC c x) \ {c3, c4}
  have hFx' : Fx'.card = 4 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
      card_pair hc43.symm, hFx]
  let Ux' := (pNbr T x) \ {z1, z2}
  have hUx' : 6 ≤ Ux'.card := by
    have := card_pNbr hT x
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1x; exact hz2x),
      card_pair hz12]; omega
  have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N6 i).card ≤ 2 := by
    calc ∑ i ∈ Fx', (Ux' ∩ usedV N6 i).card
        ≤ ∑ i ∈ Fx', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i _ => by
          have hsub : Ux' ∩ usedV N6 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
            obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
            have hvp := (mem_sdiff.mp hvU).1
            have hvx : v ≠ x := (mem_filter.mp hvp).2.1
            have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
            have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
            · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h5; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h5 (hnot5 v hvx hv1 hvz1 hvz2 i)
            · exact absurd hvu (hnot5 v hvx hv1 hvz1 hvz2 i)
          exact (card_le_card hsub).trans (by split_ifs <;> simp)
      _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
      _ ≤ 2 := by omega
  obtain ⟨Kx, fx, _, _, _, _, hN7, hd7x, hd7_le⟩ :=
    hall_star_6_4_2 hT hc hpair hN6 hFx' hUx' hMx
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hnot5x : x ∉ usedV N5 i :=
          not_mem_usedV_addEdge (fun h => absurd h hi4)
            (not_mem_usedV_addEdge (fun h => absurd h hi3)
              (not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1.symm, hz2_m.1.symm⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz2_m.1.symm⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (not_mem_usedV_empty _ _)))))
        rw [usedV_addStar]; split_ifs with hiK
        · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ (mem_sdiff.mp (hfy1U i hiK).1).1), hnot5x⟩
        · exact hnot5x⟩)
      sdiff_subset
      (fun v hv he => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N5 y1 Ky1 fy1 j at hj
        have hvp := (mem_sdiff.mp hv).1
        have hvx : v ≠ x := (mem_filter.mp hvp).2.1
        have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
        have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
        have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
        rw [addStar] at hj; split_ifs at hj with hjK
        · rcases mem_insert.mp hj with heq | h5
          · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ (mem_sdiff.mp (hfy1U j hjK).1).1)
          · exact hnot5e x v hvx hv1 hvz1 hvz2 (mem_biUnion.mpr ⟨j, mem_univ _, h5⟩)
        · exact hnot5e x v hvx hv1 hvz1 hvz2 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
  let N7 := addStar N6 x Kx fx
  change Compat7 T c N7 at hN7; change degN N7 x = degN N6 x + 2 at hd7x; change ∀ w, degN N6 w ≤ degN N7 w at hd7_le
  have hi1 : degN N1 y1 = degN N0 y1 + 1 ∧ degN N1 z1 = degN N0 z1 + 1 := degN_addEdge_inc N0 c1 he1
  have hi2 : degN N2 y1 = degN N1 y1 + 1 ∧ degN N2 z2 = degN N1 z2 + 1 := degN_addEdge_inc N1 c2 he2
  have hi3 : degN N3 z1 = degN N2 z1 + 1 ∧ degN N3 z2 = degN N2 z2 + 1 := degN_addEdge_inc N2 c5 he3
  have hi4 : degN N4 x = degN N3 x + 1 ∧ degN N4 z1 = degN N3 z1 + 1 := degN_addEdge_inc N3 c3 he4
  have hi5 : degN N5 x = degN N4 x + 1 ∧ degN N5 z2 = degN N4 z2 + 1 := degN_addEdge_inc N4 c4 he5
  have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧ degN N4 v ≤ degN N5 v := fun v =>
    ⟨degN_addEdge_ge N1 c2 y1 z2 v, degN_addEdge_ge N2 c5 z1 z2 v, degN_addEdge_ge N3 c3 x z1 v, degN_addEdge_ge N4 c4 x z2 v⟩
  refine recovery_of_compat7 hT hx huniq hc hN7 (by have := hle x; have := hd6_le x; omega) fun y hyd => ?_
  have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
  have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
  simp only [mem_insert, mem_singleton] at hyR
  rcases hyR with hy | hy | hy <;> rw [hy]
  · have := hle y1; have := hd7_le y1; omega
  · have := hle z1; have := hd6_le z1; have := hd7_le z1; omega
  · have := hle z2; have := hd6_le z2; have := hd7_le z2; omega

/-- Helper for Subcase 2 (`z1, z2 ∈ pNbr T y1, z2 ∉ pNbr T z1`) when singleton `B` satisfies `(B ∩ W).card ≤ 1` and `x ∉ B`. -/
lemma solve_13_12_sub2_of_sing {T : Spc} (hT : Packing T) {x y1 z1 z2 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, z1, z2})
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hz12 : z1 ≠ z2)
    (hy1x_np : y1 ∉ pNbr T x) (hz1x : z1 ∈ pNbr T x) (hz2x : z2 ∈ pNbr T x)
    (hz1y1 : z1 ∈ pNbr T y1) (hz2y1 : z2 ∈ pNbr T y1) (hz2z1_np : z2 ∉ pNbr T z1)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {j0 : Col7} {B : Blk} (hBT : B ∈ T) (hcl : colClass c j0 = {B})
    (hxnB : x ∉ B) (hBW1 : (B ∩ {x, y1, z1, z2}).card ≤ 1) :
    SaturatedRecovery T := by
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz1_m : z1 ≠ x ∧ d T z1 = 2 := (mem_filter.mp (show z1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz2_m : z2 ≠ x ∧ d T z2 = 2 := (mem_filter.mp (show z2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hFz1 : (freeC c z1).card = 5 := by have := card_freeC hc z1; omega
  have hFz2 : (freeC c z2).card = 5 := by have := card_freeC hc z2; omega
  have hB3 : B.card = 3 := Packing.size hT B hBT
  let W : Blk := {x, y1, z1, z2}
  have hBW1' : (B ∩ W).card ≤ 1 := hBW1
  let S0 : Blk := uncV c j0 \ W
  have hS0_ne : ∀ s ∈ S0, s ≠ x ∧ s ≠ y1 ∧ s ≠ z1 ∧ s ≠ z2 := fun s hs => by
    have h := (mem_sdiff.mp hs).2; simp only [W, mem_insert, mem_singleton] at h; push Not at h; exact h
  have hc_1z1 : 3 ≤ (freeC c y1 ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c z1); omega
  have hc_1z2 : 3 ≤ (freeC c y1 ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c z2); omega
  have hc_xz1 : 4 ≤ (freeC c x ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z1); omega
  have hc_xz2 : 4 ≤ (freeC c x ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z2); omega
  have hx1_np : x ∉ pNbr T y1 := fun h => hy1x_np (pNbr_symm h)
  have hz1z2_np : z1 ∉ pNbr T z2 := fun h => hz2z1_np (pNbr_symm h)
  have hj0_fx : j0 ∈ freeC c x := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hxnB⟩
  -- Helper when one of z1, z2 is in B (WLOG a ∈ B, b ∉ B)!
  have solve_zB : ∀ {a b : Pt}, (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, a, b} →
      y1 ≠ a → y1 ≠ b → a ≠ b → a ∈ pNbr T x → b ∈ pNbr T x → a ∈ pNbr T y1 → b ∈ pNbr T y1 → b ∉ pNbr T a →
      a ∈ B → y1 ∉ B → b ∉ B → SaturatedRecovery T := by
    intro a b hRab hy1a hy1b hab hax hbx hay1 hby1 hba_np haB hy1nB hbnB
    have ha_m : a ≠ x ∧ d T a = 2 := (mem_filter.mp (show a ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hRab]; simp)).2
    have hb_m : b ≠ x ∧ d T b = 2 := (mem_filter.mp (show b ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hRab]; simp)).2
    have hFa : (freeC c a).card = 5 := by have := card_freeC hc a; omega
    have hFb : (freeC c b).card = 5 := by have := card_freeC hc b; omega
    have hc_1a : 3 ≤ (freeC c y1 ∩ freeC c a).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c a); omega
    have hc_1b : 3 ≤ (freeC c y1 ∩ freeC c b).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c b); omega
    have hc_xa : 4 ≤ (freeC c x ∩ freeC c a).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c a); omega
    have hc_xb : 4 ≤ (freeC c x ∩ freeC c b).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c b); omega
    have hj0_na : j0 ∉ freeC c a := not_mem_freeC_of_singleton hcl haB
    have hj0_fy1 : j0 ∈ freeC c y1 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hy1nB⟩
    have hj0_fb : j0 ∈ freeC c b := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hbnB⟩
    have hab_np : a ∉ pNbr T b := fun h => hba_np (pNbr_symm h)
    let W' : Blk := {x, y1, a, b}
    let S0' : Blk := uncV c j0 \ W'
    have hS0'_ne : ∀ s ∈ S0', s ≠ x ∧ s ≠ y1 ∧ s ≠ a ∧ s ≠ b := fun s hs => by
      have h := (mem_sdiff.mp hs).2; simp only [W', mem_insert, mem_singleton] at h; push Not at h; exact h
    have hb_S0 : 2 ≤ (pNbr T b ∩ S0').card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W') b
      have h2 := card_pNbr hT b
      have h3 : ((W' \ B) ∩ pNbr T b).card ≤ 2 := by
        have hsub : (W' \ B) ∩ pNbr T b ⊆ {x, y1} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
          simp only [W', mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hup hab_np
          · exact absurd rfl (mem_filter.mp hup).2.1
        exact (card_le_card hsub).trans card_le_two
      change (pNbr T b).card ≤ (pNbr T b ∩ S0').card + 3 + ((W' \ B) ∩ pNbr T b).card at h1; omega
    have hy1_S0 : 3 ≤ (pNbr T y1 ∩ S0').card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W') y1
      have h2 := card_pNbr hT y1
      have h3 : ((W' \ B) ∩ pNbr T y1).card ≤ 1 := by
        have hsub : (W' \ B) ∩ pNbr T y1 ⊆ {b} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunB := (mem_sdiff.mp (mem_inter.mp hu).1).2
          have hup := (mem_inter.mp hu).2; simp only [W', mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl
          · exact absurd hup hx1_np
          · exact absurd rfl (mem_filter.mp hup).2.1
          · exact absurd haB hunB
          · simp
        exact (card_le_card hsub).trans (by simp)
      change (pNbr T y1).card ≤ (pNbr T y1 ∩ S0').card + 3 + ((W' \ B) ∩ pNbr T y1).card at h1; omega
    have hx_S0 : 5 ≤ (pNbr T x ∩ S0').card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W') x
      have h2 := card_pNbr hT x
      have h3 : ((W' \ B) ∩ pNbr T x).card ≤ 1 := by
        have hsub : (W' \ B) ∩ pNbr T x ⊆ {b} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunB := (mem_sdiff.mp (mem_inter.mp hu).1).2
          have hup := (mem_inter.mp hu).2; simp only [W', mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl
          · exact absurd rfl (mem_filter.mp hup).2.1
          · exact absurd hup hy1x_np
          · exact absurd haB hunB
          · simp
        exact (card_le_card hsub).trans (by simp)
      change (pNbr T x).card ≤ (pNbr T x ∩ S0').card + 3 + ((W' \ B) ∩ pNbr T x).card at h1; omega
    obtain ⟨sb, hsb⟩ := card_pos.mp (by omega : 0 < (pNbr T b ∩ S0').card)
    obtain ⟨s1, hs1⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T y1 ∩ S0') (a := sb); omega : 0 < ((pNbr T y1 ∩ S0').erase sb).card)
    have hs1b : s1 ≠ sb := (mem_erase.mp hs1).1; have hs1_in := mem_of_mem_erase hs1
    obtain ⟨sx, hsx⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0') {sb, s1}
      have hi : ((pNbr T x ∩ S0') ∩ {sb, s1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((pNbr T x ∩ S0') \ {sb, s1}).card)
    have hsx_in := (mem_sdiff.mp hsx).1
    have hsxb : sx ≠ sb := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
    have hsx1 : sx ≠ s1 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
    have hsb_ne := hS0'_ne sb (mem_inter.mp hsb).2
    have hs1_ne := hS0'_ne s1 (mem_inter.mp hs1_in).2
    have hsx_ne := hS0'_ne sx (mem_inter.mp hsx_in).2
    -- Colors c1 ({y1,a}), c2 ({y1,b}), c3 ({x,a}), c4 ({x,b}) avoiding j0
    obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (freeC c y1 ∩ freeC c a).card)
    have hc1_0 : c1 ≠ j0 := fun h => hj0_na (h ▸ (mem_inter.mp hc1).2)
    obtain ⟨c2, hc2⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c y1 ∩ freeC c b) {j0, c1}
      have hi : ((freeC c y1 ∩ freeC c b) ∩ {j0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((freeC c y1 ∩ freeC c b) \ {j0, c1}).card)
    have hc2_in := (mem_sdiff.mp hc2).1
    have hc2_0 : c2 ≠ j0 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
    have hc2_1 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
    obtain ⟨c3, hc3⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c x ∩ freeC c a) (a := c1); omega : 0 < ((freeC c x ∩ freeC c a).erase c1).card)
    have hc3_1 : c3 ≠ c1 := (mem_erase.mp hc3).1; have hc3_in := mem_of_mem_erase hc3
    have hc3_0 : c3 ≠ j0 := fun h => hj0_na (h ▸ (mem_inter.mp hc3_in).2)
    obtain ⟨c4, hc4⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b) {j0, c2, c3}
      have h3 : ({j0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hi : ((freeC c x ∩ freeC c b) ∩ {j0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
      omega : 0 < ((freeC c x ∩ freeC c b) \ {j0, c2, c3}).card)
    have hc4_in := (mem_sdiff.mp hc4).1
    have hc4_0 : c4 ≠ j0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    -- Build N7: 3 j0-edges + 4 W-edges!
    let N0 : Col7 → Spc := fun _ => ∅
    have he1 : ({b, sb} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
    let N1 := addEdge N0 j0 b sb
    have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hsb_ne.2.2.2.symm (mem_inter.mp hsb).1
      (mem_uncV_of_singleton hcl hbnB) (mem_sdiff.mp (mem_inter.mp hsb).2).1 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
    have he2 : ({y1, s1} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hs1_ne.2.2.2, hs1b⟩ (not_mem_usedEdges_empty _)
    let N2 := addEdge N1 j0 y1 s1
    have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hs1_ne.2.1.symm (mem_inter.mp hs1_in).1
      (mem_uncV_of_singleton hcl hy1nB) (mem_sdiff.mp (mem_inter.mp hs1_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hy1b, hsb_ne.2.1.symm⟩) (not_mem_usedV_empty _ _))
      (not_mem_usedV_addEdge (fun _ => ⟨hs1_ne.2.2.2, hs1b⟩) (not_mem_usedV_empty _ _)) he2
    have he3 : ({x, sx} : Blk) ∉ usedEdges N2 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.1, hsx1⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsxb⟩ (not_mem_usedEdges_empty _))
    let N3 := addEdge N2 j0 x sx
    have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hsx_ne.1.symm (mem_inter.mp hsx_in).1
      (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hs1_ne.1.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hb_m.1.symm, hsb_ne.1.symm⟩) (not_mem_usedV_empty _ _)))
      (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.1, hsx1⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsxb⟩) (not_mem_usedV_empty _ _))) he3
    have hN3_ne0 : ∀ i : Col7, i ≠ j0 → usedV N3 i = ∅ := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
    have hnot_N3_W : ∀ u v : Pt, u ∈ W' → v ∈ W' → ({u, v} : Blk) ∉ usedEdges N3 := fun u v hu hv =>
      not_mem_usedEdges_addEdge (fun h => by
        have : sx ∈ ({u, v} : Blk) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hu
        · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hv)
        (not_mem_usedEdges_addEdge (fun h => by
          have : s1 ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hs1_in).2).2 hu
          · exact (mem_sdiff.mp (mem_inter.mp hs1_in).2).2 hv)
          (not_mem_usedEdges_addEdge (fun h => by
            have : sb ∈ ({u, v} : Blk) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
            · exact (mem_sdiff.mp (mem_inter.mp hsb).2).2 hu
            · exact (mem_sdiff.mp (mem_inter.mp hsb).2).2 hv) (not_mem_usedEdges_empty _)))
    have he4 : ({y1, a} : Blk) ∉ usedEdges N3 := hnot_N3_W y1 a (by simp [W']) (by simp [W'])
    let N4 := addEdge N3 c1 y1 a
    have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hy1a hay1
      (mem_filter.mp (mem_inter.mp hc1).1).2 (mem_filter.mp (mem_inter.mp hc1).2).2
      (by rw [hN3_ne0 c1 hc1_0]; simp) (by rw [hN3_ne0 c1 hc1_0]; simp) he4
    have he5 : ({y1, b} : Blk) ∉ usedEdges N4 :=
      not_mem_usedEdges_addEdge (pair_ne_left_eq hy1b hab.symm hy1a) (hnot_N3_W y1 b (by simp [W']) (by simp [W']))
    let N5 := addEdge N4 c2 y1 b
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hy1b hby1
      (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN3_ne0 c2 hc2_0]; simp))
      (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN3_ne0 c2 hc2_0]; simp)) he5
    have he6 : ({x, a} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hb_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, ha_m.1.symm⟩ (hnot_N3_W x a (by simp [W']) (by simp [W'])))
    let N6 := addEdge N5 c3 x a
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 ha_m.1.symm hax
      (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hb_m.1.symm⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN3_ne0 c3 hc3_0]; simp)))
      (not_mem_usedV_addEdge (fun _ => ⟨hy1a.symm, hab⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN3_ne0 c3 hc3_0]; simp))) he6
    have he7 : ({x, b} : Blk) ∉ usedEdges N6 :=
      not_mem_usedEdges_addEdge (pair_ne_left_eq hb_m.1.symm hab.symm ha_m.1.symm)
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hb_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, ha_m.1.symm⟩ (hnot_N3_W x b (by simp [W']) (by simp [W']))))
    let N7 := addEdge N6 c4 x b
    have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hb_m.1.symm hbx
      (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
        (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, ha_m.1.symm⟩) (by rw [hN3_ne0 c4 hc4_0]; simp))))
      (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
        (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1b.symm, hab.symm⟩) (by rw [hN3_ne0 c4 hc4_0]; simp)))) he7
    -- Step 1: finish a via hall_star_5_3_1 (M = 0)
    let Fa' := (freeC c a) \ {c1, c3}
    have hFa' : Fa'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hc1).2; exact (mem_inter.mp hc3_in).2),
        card_pair hc3_1.symm, hFa]
    let Ua' := (pNbr T a) \ {x, y1}
    have hUa' : 5 ≤ Ua'.card := by
      have := card_pNbr hT a
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hax; exact pNbr_symm hay1),
        card_pair hy1_m.1.symm]; omega
    have hMa0 : ∑ i ∈ Fa', (Ua' ∩ usedV N7 i).card ≤ 1 := by
      have h0 : ∀ i ∈ Fa', (Ua' ∩ usedV N7 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
        have hi0 : i ≠ j0 := fun h => hj0_na (h ▸ (mem_sdiff.mp hi).1)
        have hvp := (mem_sdiff.mp hvU).1
        have hvx : v ≠ x := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
        have hv1 : v ≠ y1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
        have hva : v ≠ a := (mem_filter.mp hvp).2.1
        have hvb : v ≠ b := fun h => hba_np (h ▸ hvp)
        exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvb⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hvx, hva⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvb⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hv1, hva⟩) (by rw [hN3_ne0 i hi0]; simp)))) hvu)
      rw [sum_congr rfl h0, sum_const_zero]; omega
    obtain ⟨Ka, fa, _, hKa1, hfaU, _, hN8, hd8a, hd8_le⟩ :=
      hall_star_5_3_1 hT hc hpair hN7 hFa' hUa' hMa0
        (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
          have hi0 : i ≠ j0 := fun h => hj0_na (h ▸ (mem_sdiff.mp hi).1)
          have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          exact not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, hab⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hi3)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1a.symm, hab⟩)
                (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN3_ne0 i hi0]; simp))))⟩)
        sdiff_subset
        (fun v hv => by
          have hvp := (mem_sdiff.mp hv).1
          have hva : v ≠ a := (mem_filter.mp hvp).2.1
          have hvx : v ≠ x := fun h => (mem_sdiff.mp hv).2 (by simp [h])
          have hv1 : v ≠ y1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
          exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hab⟩
            (not_mem_usedEdges_addEdge (fun h => hvx (by
                have : x ∈ ({a, v} : Blk) := h ▸ by simp
                simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm ha_m.1; exact h'.symm))
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1a.symm, hab⟩
                (not_mem_usedEdges_addEdge (fun h => hv1 (by
                    have : y1 ∈ ({a, v} : Blk) := h ▸ by simp
                    simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm hy1a.symm; exact h'.symm))
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hsx_ne.2.2.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1a.symm, hs1_ne.2.2.1.symm⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab, hsb_ne.2.2.1.symm⟩ (not_mem_usedEdges_empty _))))))))
    let N8 := addStar N7 a Ka fa
    change Compat7 T c N8 at hN8; change degN N8 a = degN N7 a + 1 at hd8a; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
    -- Step 2: finish x via hall_star_6_3_1 (M <= 1)
    let Fx' := (freeC c x) \ {j0, c3, c4}
    have hFx' : Fx'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
        card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
    let Ux' := (pNbr T x) \ {a, b, sx}
    have hUx' : 6 ≤ Ux'.card := by
      have := card_pNbr hT x
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hax; exact hbx; exact (mem_inter.mp hsx_in).1),
        card_insert_of_notMem (by simp [hab, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
    have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card ≤ 2 := by
      calc ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card
          ≤ ∑ i ∈ Fx', (if i ∈ Ka then 1 else 0) := sum_le_sum fun i hi => by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hsub : Ux' ∩ usedV N8 i ⊆ if i ∈ Ka then {fa i} else ∅ := fun v hv => by
              obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
              have hvp := (mem_sdiff.mp hvU).1
              have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
              have hva : v ≠ a := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
              have hvb : v ≠ b := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
              have hnot7 : v ∉ usedV N7 i :=
                not_mem_usedV_addEdge (fun h => absurd h hi4)
                  (not_mem_usedV_addEdge (fun h => absurd h hi3)
                    (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvb⟩)
                      (not_mem_usedV_addEdge (fun _ => ⟨hv1, hva⟩) (by rw [hN3_ne0 i hi0]; simp))))
              rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
              · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h7; exact absurd rfl hva; exact mem_singleton.mpr rfl; exact absurd h7 hnot7
              · exact absurd hvu hnot7
            exact (card_le_card hsub).trans (by split_ifs <;> simp)
        _ ≤ Ka.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
        _ ≤ 2 := by omega
    obtain ⟨Kx, fx, _, _, _, _, hN9, hd9x, hd9_le⟩ :=
      hall_star_6_3_1 hT hc hpair hN8 hFx' hUx' hMx
        (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hnot7x : x ∉ usedV N7 i :=
            not_mem_usedV_addEdge (fun h => absurd h hi4)
              (not_mem_usedV_addEdge (fun h => absurd h hi3)
                (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hb_m.1.symm⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, ha_m.1.symm⟩) (by rw [hN3_ne0 i hi0]; simp))))
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨ha_m.1.symm, fun h => (mem_sdiff.mp (hfaU i hiK).1).2 (by simp [h]), hnot7x⟩
          · exact hnot7x⟩)
        sdiff_subset
        (fun v hv he => by
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N7 a Ka fa j at hj
          have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
          have hvn : v ≠ a ∧ v ≠ b ∧ v ≠ sx := by
            have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
          have hnot7 : ({x, v} : Blk) ∉ usedEdges N7 :=
            not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hb_m.1.symm)
              (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 ha_m.1.symm)
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hb_m.1.symm⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, ha_m.1.symm⟩
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hs1_ne.1.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb_m.1.symm, hsb_ne.1.symm⟩ (not_mem_usedEdges_empty _)))))))
          rw [addStar] at hj; split_ifs at hj with hjK
          · rcases mem_insert.mp hj with heq | h7
            · have : x ∈ ({a, fa j} : Blk) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact ha_m.1 h.symm; exact (mem_sdiff.mp (hfaU j hjK).1).2 (by simp [h])
            · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
          · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
    let N9 := addStar N8 x Kx fx
    change Compat7 T c N9 at hN9; change degN N9 x = degN N8 x + 1 at hd9x; change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
    have hi1 : degN N1 b = degN N0 b + 1 ∧ degN N1 sb = degN N0 sb + 1 := degN_addEdge_inc N0 j0 he1
    have hi2 : degN N2 y1 = degN N1 y1 + 1 ∧ degN N2 s1 = degN N1 s1 + 1 := degN_addEdge_inc N1 j0 he2
    have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 sx = degN N2 sx + 1 := degN_addEdge_inc N2 j0 he3
    have hi4 : degN N4 y1 = degN N3 y1 + 1 ∧ degN N4 a = degN N3 a + 1 := degN_addEdge_inc N3 c1 he4
    have hi5 : degN N5 y1 = degN N4 y1 + 1 ∧ degN N5 b = degN N4 b + 1 := degN_addEdge_inc N4 c2 he5
    have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 a = degN N5 a + 1 := degN_addEdge_inc N5 c3 he6
    have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 b = degN N6 b + 1 := degN_addEdge_inc N6 c4 he7
    have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
        degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v := fun v =>
      ⟨degN_addEdge_ge N1 j0 y1 s1 v, degN_addEdge_ge N2 j0 x sx v, degN_addEdge_ge N3 c1 y1 a v,
       degN_addEdge_ge N4 c2 y1 b v, degN_addEdge_ge N5 c3 x a v, degN_addEdge_ge N6 c4 x b v⟩
    refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hle x; have := hd8_le x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({y1, a, b} : Blk) := hRab ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · have := hle y1; have := hd8_le y1; have := hd9_le y1; omega
    · have := hle a; have := hd9_le a; omega
    · have := hle b; have := hd8_le b; have := hd9_le b; omega
  -- Split on y1 ∈ B, z1 ∈ B, z2 ∈ B, or B ∩ W = ∅
  by_cases hy1B : y1 ∈ B
  · have hz1nB : z1 ∉ B := fun h => by
      have hsub : ({y1, z1} : Blk) ⊆ B ∩ W := fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hy1B, by simp [W]⟩; exact mem_inter.mpr ⟨h, by simp [W]⟩
      have := card_le_card hsub; rw [card_pair hy1z1] at this; omega
    have hz2nB : z2 ∉ B := fun h => by
      have hsub : ({y1, z2} : Blk) ⊆ B ∩ W := fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hy1B, by simp [W]⟩; exact mem_inter.mpr ⟨h, by simp [W]⟩
      have := card_le_card hsub; rw [card_pair hy1z2] at this; omega
    have hj0_ny1 : j0 ∉ freeC c y1 := not_mem_freeC_of_singleton hcl hy1B
    have hz1_S0 : 2 ≤ (pNbr T z1 ∩ S0).card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z1; have h2 := card_pNbr hT z1
      have h3 : ((W \ B) ∩ pNbr T z1).card ≤ 1 := by
        have hsub : (W \ B) ∩ pNbr T z1 ⊆ {x} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunB := (mem_sdiff.mp (mem_inter.mp hu).1).2
          have hup := (mem_inter.mp hu).2; simp only [W, mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl; simp; exact absurd hy1B hunB; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hz2z1_np
        exact (card_le_card hsub).trans (by simp)
      change (pNbr T z1).card ≤ (pNbr T z1 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z1).card at h1; omega
    have hz2_S0 : 2 ≤ (pNbr T z2 ∩ S0).card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z2; have h2 := card_pNbr hT z2
      have h3 : ((W \ B) ∩ pNbr T z2).card ≤ 1 := by
        have hsub : (W \ B) ∩ pNbr T z2 ⊆ {x} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunB := (mem_sdiff.mp (mem_inter.mp hu).1).2
          have hup := (mem_inter.mp hu).2; simp only [W, mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl; simp; exact absurd hy1B hunB; exact absurd hup hz1z2_np; exact absurd rfl (mem_filter.mp hup).2.1
        exact (card_le_card hsub).trans (by simp)
      change (pNbr T z2).card ≤ (pNbr T z2 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z2).card at h1; omega
    have hx_S0 : 4 ≤ (pNbr T x ∩ S0).card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) x; have h2 := card_pNbr hT x
      have h3 : ((W \ B) ∩ pNbr T x).card ≤ 2 := by
        have hsub : (W \ B) ∩ pNbr T x ⊆ {z1, z2} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
          simp only [W, mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hy1x_np; simp; simp
        exact (card_le_card hsub).trans card_le_two
      change (pNbr T x).card ≤ (pNbr T x ∩ S0).card + 3 + ((W \ B) ∩ pNbr T x).card at h1; omega
    obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T z1 ∩ S0).card)
    obtain ⟨s2, hs2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T z2 ∩ S0) (a := s1); omega : 0 < ((pNbr T z2 ∩ S0).erase s1).card)
    have hs21 : s2 ≠ s1 := (mem_erase.mp hs2).1; have hs2_in := mem_of_mem_erase hs2
    obtain ⟨sx, hsx⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s1, s2}
      have hi : ((pNbr T x ∩ S0) ∩ {s1, s2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((pNbr T x ∩ S0) \ {s1, s2}).card)
    have hsx_in := (mem_sdiff.mp hsx).1
    have hsx1 : sx ≠ s1 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
    have hsx2 : sx ≠ s2 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
    have hs1_ne := hS0_ne s1 (mem_inter.mp hs1).2
    have hs2_ne := hS0_ne s2 (mem_inter.mp hs2_in).2
    have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
    obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (freeC c y1 ∩ freeC c z1).card)
    have hc1_0 : c1 ≠ j0 := fun h => hj0_ny1 (h ▸ (mem_inter.mp hc1).1)
    obtain ⟨c2, hc2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c y1 ∩ freeC c z2) (a := c1); omega : 0 < ((freeC c y1 ∩ freeC c z2).erase c1).card)
    have hc2_1 : c2 ≠ c1 := (mem_erase.mp hc2).1; have hc2_in := mem_of_mem_erase hc2
    have hc2_0 : c2 ≠ j0 := fun h => hj0_ny1 (h ▸ (mem_inter.mp hc2_in).1)
    obtain ⟨c3, hc3⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z1) {j0, c1}
      have hi : ((freeC c x ∩ freeC c z1) ∩ {j0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((freeC c x ∩ freeC c z1) \ {j0, c1}).card)
    have hc3_in := (mem_sdiff.mp hc3).1
    have hc3_0 : c3 ≠ j0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
    have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
    obtain ⟨c4, hc4⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {j0, c2, c3}
      have h3 : ({j0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hi : ((freeC c x ∩ freeC c z2) ∩ {j0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
      omega : 0 < ((freeC c x ∩ freeC c z2) \ {j0, c2, c3}).card)
    have hc4_in := (mem_sdiff.mp hc4).1
    have hc4_0 : c4 ≠ j0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    let N0 : Col7 → Spc := fun _ => ∅
    have he1 : ({z1, s1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
    let N1 := addEdge N0 j0 z1 s1
    have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hs1_ne.2.2.1.symm (mem_inter.mp hs1).1
      (mem_uncV_of_singleton hcl hz1nB) (mem_sdiff.mp (mem_inter.mp hs1).2).1 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
    have he2 : ({z2, s2} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hs2_ne.2.2.1, hs21⟩ (not_mem_usedEdges_empty _)
    let N2 := addEdge N1 j0 z2 s2
    have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hs2_ne.2.2.2.symm (mem_inter.mp hs2_in).1
      (mem_uncV_of_singleton hcl hz2nB) (mem_sdiff.mp (mem_inter.mp hs2_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hz12.symm, hs1_ne.2.2.2.symm⟩) (not_mem_usedV_empty _ _))
      (not_mem_usedV_addEdge (fun _ => ⟨hs2_ne.2.2.1, hs21⟩) (not_mem_usedV_empty _ _)) he2
    have he3 : ({x, sx} : Blk) ∉ usedEdges N2 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsx2⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.1, hsx1⟩ (not_mem_usedEdges_empty _))
    let N3 := addEdge N2 j0 x sx
    have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hsx_ne.1.symm (mem_inter.mp hsx_in).1
      (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1.symm, hs2_ne.1.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1.symm, hs1_ne.1.symm⟩) (not_mem_usedV_empty _ _)))
      (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsx2⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.1, hsx1⟩) (not_mem_usedV_empty _ _))) he3
    have hN3_ne0 : ∀ i : Col7, i ≠ j0 → usedV N3 i = ∅ := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
    have hnot_N3_W : ∀ u v : Pt, u ∈ W → v ∈ W → ({u, v} : Blk) ∉ usedEdges N3 := fun u v hu hv =>
      not_mem_usedEdges_addEdge (fun h => by
        have : sx ∈ ({u, v} : Blk) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hu
        · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hv)
        (not_mem_usedEdges_addEdge (fun h => by
          have : s2 ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hs2_in).2).2 hu
          · exact (mem_sdiff.mp (mem_inter.mp hs2_in).2).2 hv)
          (not_mem_usedEdges_addEdge (fun h => by
            have : s1 ∈ ({u, v} : Blk) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
            · exact (mem_sdiff.mp (mem_inter.mp hs1).2).2 hu
            · exact (mem_sdiff.mp (mem_inter.mp hs1).2).2 hv) (not_mem_usedEdges_empty _)))
    have he4 : ({y1, z1} : Blk) ∉ usedEdges N3 := hnot_N3_W y1 z1 (by simp [W]) (by simp [W])
    let N4 := addEdge N3 c1 y1 z1
    have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hy1z1 hz1y1
      (mem_filter.mp (mem_inter.mp hc1).1).2 (mem_filter.mp (mem_inter.mp hc1).2).2
      (by rw [hN3_ne0 c1 hc1_0]; simp) (by rw [hN3_ne0 c1 hc1_0]; simp) he4
    have he5 : ({y1, z2} : Blk) ∉ usedEdges N4 :=
      not_mem_usedEdges_addEdge (pair_ne_left_eq hy1z2 hz12.symm hy1z1) (hnot_N3_W y1 z2 (by simp [W]) (by simp [W]))
    let N5 := addEdge N4 c2 y1 z2
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hy1z2 hz2y1
      (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN3_ne0 c2 hc2_0]; simp))
      (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN3_ne0 c2 hc2_0]; simp)) he5
    have he6 : ({x, z1} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N3_W x z1 (by simp [W]) (by simp [W])))
    let N6 := addEdge N5 c3 x z1
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hz1_m.1.symm hz1x
      (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz2_m.1.symm⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN3_ne0 c3 hc3_0]; simp)))
      (not_mem_usedV_addEdge (fun _ => ⟨hy1z1.symm, hz12⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN3_ne0 c3 hc3_0]; simp))) he6
    have he7 : ({x, z2} : Blk) ∉ usedEdges N6 :=
      not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N3_W x z2 (by simp [W]) (by simp [W]))))
    let N7 := addEdge N6 c4 x z2
    have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hz2_m.1.symm hz2x
      (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
        (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN3_ne0 c4 hc4_0]; simp))))
      (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
        (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN3_ne0 c4 hc4_0]; simp)))) he7
    -- Step 1: finish y1 via hall_star_5_3_1 (M = 0)
    let Fy1' := (freeC c y1) \ {c1, c2}
    have hFy1' : Fy1'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hc1).1; exact (mem_inter.mp hc2_in).1),
        card_pair hc2_1.symm, hFy1]
    let Uy1' := (pNbr T y1) \ {z1, z2}
    have hUy1' : 5 ≤ Uy1'.card := by
      have := card_pNbr hT y1
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1y1; exact hz2y1),
        card_pair hz12]; omega
    have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N7 i).card ≤ 1 := by
      have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N7 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
        have hi0 : i ≠ j0 := fun h => hj0_ny1 (h ▸ (mem_sdiff.mp hi).1)
        have hvp := (mem_sdiff.mp hvU).1
        have hvx : v ≠ x := fun h => hx1_np (h ▸ hvp)
        have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
        have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
        have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
        exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz2⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN3_ne0 i hi0]; simp)))) hvu)
      rw [sum_congr rfl h0, sum_const_zero]; omega
    obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN8, hd8_1, hd8_le⟩ :=
      hall_star_5_3_1 hT hc hpair hN7 hFy1' hUy1' hMy1
        (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
          have hi0 : i ≠ j0 := fun h => hj0_ny1 (h ▸ (mem_sdiff.mp hi).1)
          have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi2 : i ≠ c2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
              (not_mem_usedV_addEdge (fun h => absurd h hi2)
                (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN3_ne0 i hi0]; simp))))⟩)
        sdiff_subset
        (fun v hv => by
          have hvp := (mem_sdiff.mp hv).1; have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
          have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
          have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
          exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z2⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z1⟩
              (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz2 hy1z2)
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz1 hy1z1)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2, hs2_ne.2.1.symm⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z1, hs1_ne.2.1.symm⟩ (not_mem_usedEdges_empty _))))))))
    let N8 := addStar N7 y1 Ky1 fy1
    change Compat7 T c N8 at hN8; change degN N8 y1 = degN N7 y1 + 1 at hd8_1; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
    -- Step 2: finish x via hall_star_6_3_1 (M <= 1)
    let Fx' := (freeC c x) \ {j0, c3, c4}
    have hFx' : Fx'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
        card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
    let Ux' := (pNbr T x) \ {z1, z2, sx}
    have hUx' : 6 ≤ Ux'.card := by
      have := card_pNbr hT x
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hz1x; exact hz2x; exact (mem_inter.mp hsx_in).1),
        card_insert_of_notMem (by simp [hz12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
    have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card ≤ 2 := by
      calc ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card
          ≤ ∑ i ∈ Fx', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i hi => by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hsub : Ux' ∩ usedV N8 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
              obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
              have hvp := (mem_sdiff.mp hvU).1
              have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
              have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
              have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
              have hnot7 : v ∉ usedV N7 i :=
                not_mem_usedV_addEdge (fun h => absurd h hi4)
                  (not_mem_usedV_addEdge (fun h => absurd h hi3)
                    (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz2⟩)
                      (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN3_ne0 i hi0]; simp))))
              rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
              · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h7; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h7 hnot7
              · exact absurd hvu hnot7
            exact (card_le_card hsub).trans (by split_ifs <;> simp)
        _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
        _ ≤ 2 := by omega
    obtain ⟨Kx, fx, _, _, _, _, hN9, hd9x, hd9_le⟩ :=
      hall_star_6_3_1 hT hc hpair hN8 hFx' hUx' hMx
        (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hnot7x : x ∉ usedV N7 i :=
            not_mem_usedV_addEdge (fun h => absurd h hi4)
              (not_mem_usedV_addEdge (fun h => absurd h hi3)
                (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz2_m.1.symm⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN3_ne0 i hi0]; simp))))
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ (mem_sdiff.mp (hfy1U i hiK).1).1), hnot7x⟩
          · exact hnot7x⟩)
        sdiff_subset
        (fun v hv he => by
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N7 y1 Ky1 fy1 j at hj
          have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
          have hvn : v ≠ z1 ∧ v ≠ z2 ∧ v ≠ sx := by
            have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
          have hnot7 : ({x, v} : Blk) ∉ usedEdges N7 :=
            not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hz2_m.1.symm)
              (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hz1_m.1.symm)
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _)))))))
          rw [addStar] at hj; split_ifs at hj with hjK
          · rcases mem_insert.mp hj with heq | h7
            · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ (mem_sdiff.mp (hfy1U j hjK).1).1)
            · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
          · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
    let N9 := addStar N8 x Kx fx
    change Compat7 T c N9 at hN9; change degN N9 x = degN N8 x + 1 at hd9x; change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
    have hi1 : degN N1 z1 = degN N0 z1 + 1 ∧ degN N1 s1 = degN N0 s1 + 1 := degN_addEdge_inc N0 j0 he1
    have hi2 : degN N2 z2 = degN N1 z2 + 1 ∧ degN N2 s2 = degN N1 s2 + 1 := degN_addEdge_inc N1 j0 he2
    have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 sx = degN N2 sx + 1 := degN_addEdge_inc N2 j0 he3
    have hi4 : degN N4 y1 = degN N3 y1 + 1 ∧ degN N4 z1 = degN N3 z1 + 1 := degN_addEdge_inc N3 c1 he4
    have hi5 : degN N5 y1 = degN N4 y1 + 1 ∧ degN N5 z2 = degN N4 z2 + 1 := degN_addEdge_inc N4 c2 he5
    have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 z1 = degN N5 z1 + 1 := degN_addEdge_inc N5 c3 he6
    have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 z2 = degN N6 z2 + 1 := degN_addEdge_inc N6 c4 he7
    have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
        degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v := fun v =>
      ⟨degN_addEdge_ge N1 j0 z2 s2 v, degN_addEdge_ge N2 j0 x sx v, degN_addEdge_ge N3 c1 y1 z1 v,
       degN_addEdge_ge N4 c2 y1 z2 v, degN_addEdge_ge N5 c3 x z1 v, degN_addEdge_ge N6 c4 x z2 v⟩
    refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hle x; have := hd8_le x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · have := hle y1; have := hd9_le y1; omega
    · have := hle z1; have := hd8_le z1; have := hd9_le z1; omega
    · have := hle z2; have := hd8_le z2; have := hd9_le z2; omega
  · by_cases hz1B : z1 ∈ B
    · have hz2nB : z2 ∉ B := fun h => by
        have hsub : ({z1, z2} : Blk) ⊆ B ∩ W := fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hz1B, by simp [W]⟩; exact mem_inter.mpr ⟨h, by simp [W]⟩
        have := card_le_card hsub; rw [card_pair hz12] at this; omega
      exact solve_zB hReq hy1z1 hy1z2 hz12 hz1x hz2x hz1y1 hz2y1 hz2z1_np hz1B hy1B hz2nB
    · by_cases hz2B : z2 ∈ B
      · exact solve_zB (by rw [hReq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          hy1z2 hy1z1 hz12.symm hz2x hz1x hz2y1 hz1y1 hz1z2_np hz2B hy1B hz1B
      · -- B cap W = empty! Put {y1, z1}, {z2, s2}, {x, sx} in j0!
        have hj0_fy1 : j0 ∈ freeC c y1 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hy1B⟩
        have hj0_fz1 : j0 ∈ freeC c z1 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hz1B⟩
        have hz2_S0 : 2 ≤ (pNbr T z2 ∩ S0).card := by
          have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z2; have h2 := card_pNbr hT z2
          have h3 : ((W \ B) ∩ pNbr T z2).card ≤ 2 := by
            have hsub : (W \ B) ∩ pNbr T z2 ⊆ {x, y1} := fun u hu => by
              have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
              simp only [W, mem_insert, mem_singleton] at huW
              rcases huW with rfl | rfl | rfl | rfl; simp; simp; exact absurd hup hz1z2_np; exact absurd rfl (mem_filter.mp hup).2.1
            exact (card_le_card hsub).trans card_le_two
          change (pNbr T z2).card ≤ (pNbr T z2 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z2).card at h1; omega
        have hx_S0 : 4 ≤ (pNbr T x ∩ S0).card := by
          have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) x; have h2 := card_pNbr hT x
          have h3 : ((W \ B) ∩ pNbr T x).card ≤ 2 := by
            have hsub : (W \ B) ∩ pNbr T x ⊆ {z1, z2} := fun u hu => by
              have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
              simp only [W, mem_insert, mem_singleton] at huW
              rcases huW with rfl | rfl | rfl | rfl; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hy1x_np; simp; simp
            exact (card_le_card hsub).trans card_le_two
          change (pNbr T x).card ≤ (pNbr T x ∩ S0).card + 3 + ((W \ B) ∩ pNbr T x).card at h1; omega
        obtain ⟨s2, hs2⟩ := card_pos.mp (by omega : 0 < (pNbr T z2 ∩ S0).card)
        obtain ⟨sx, hsx⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T x ∩ S0) (a := s2); omega : 0 < ((pNbr T x ∩ S0).erase s2).card)
        have hsx2 : sx ≠ s2 := (mem_erase.mp hsx).1; have hsx_in := mem_of_mem_erase hsx
        have hs2_ne := hS0_ne s2 (mem_inter.mp hs2).2
        have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
        obtain ⟨c2, hc2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c y1 ∩ freeC c z2) (a := j0); omega : 0 < ((freeC c y1 ∩ freeC c z2).erase j0).card)
        have hc2_0 : c2 ≠ j0 := (mem_erase.mp hc2).1; have hc2_in := mem_of_mem_erase hc2
        obtain ⟨c3, hc3⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c x ∩ freeC c z1) (a := j0); omega : 0 < ((freeC c x ∩ freeC c z1).erase j0).card)
        have hc3_0 : c3 ≠ j0 := (mem_erase.mp hc3).1; have hc3_in := mem_of_mem_erase hc3
        obtain ⟨c4, hc4⟩ := card_pos.mp (by
          have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {j0, c2, c3}
          have h3 : ({j0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
          have hi : ((freeC c x ∩ freeC c z2) ∩ {j0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
          omega : 0 < ((freeC c x ∩ freeC c z2) \ {j0, c2, c3}).card)
        have hc4_in := (mem_sdiff.mp hc4).1
        have hc4_0 : c4 ≠ j0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
        have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
        have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
        let N0 : Col7 → Spc := fun _ => ∅
        have he1 : ({y1, z1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
        let N1 := addEdge N0 j0 y1 z1
        have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hy1z1 hz1y1
          (mem_uncV_of_singleton hcl hy1B) (mem_uncV_of_singleton hcl hz1B) (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
        have he2 : ({z2, s2} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hs2_ne.2.1, hs2_ne.2.2.1⟩ (not_mem_usedEdges_empty _)
        let N2 := addEdge N1 j0 z2 s2
        have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hs2_ne.2.2.2.symm (mem_inter.mp hs2).1
          (mem_uncV_of_singleton hcl hz2B) (mem_sdiff.mp (mem_inter.mp hs2).2).1
          (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (not_mem_usedV_empty _ _))
          (not_mem_usedV_addEdge (fun _ => ⟨hs2_ne.2.1, hs2_ne.2.2.1⟩) (not_mem_usedV_empty _ _)) he2
        have he3 : ({x, sx} : Blk) ∉ usedEdges N2 :=
          not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsx2⟩
            (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.1, hsx_ne.2.2.1⟩ (not_mem_usedEdges_empty _))
        let N3 := addEdge N2 j0 x sx
        have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hsx_ne.1.symm (mem_inter.mp hsx_in).1
          (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
          (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1.symm, hs2_ne.1.symm⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (not_mem_usedV_empty _ _)))
          (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsx2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.1, hsx_ne.2.2.1⟩) (not_mem_usedV_empty _ _))) he3
        have hN3_ne0 : ∀ i : Col7, i ≠ j0 → usedV N3 i = ∅ := fun i hi0 => by
          rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
        have he4 : ({y1, z2} : Blk) ∉ usedEdges N3 :=
          not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2, hs2_ne.2.1.symm⟩
              (not_mem_usedEdges_addEdge (pair_ne_left_eq hy1z2 hz12.symm hy1z1) (not_mem_usedEdges_empty _)))
        let N4 := addEdge N3 c2 y1 z2
        have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hy1z2 hz2y1
          (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
          (by rw [hN3_ne0 c2 hc2_0]; simp) (by rw [hN3_ne0 c2 hc2_0]; simp) he4
        have he5 : ({x, z1} : Blk) ∉ usedEdges N4 :=
          not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
            (not_mem_usedEdges_addEdge (pair_ne_left_eq hz1_m.1.symm hsx_ne.2.2.1.symm hsx_ne.1.symm)
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (not_mem_usedEdges_empty _))))
        let N5 := addEdge N4 c3 x z1
        have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hz1_m.1.symm hz1x
          (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz2_m.1.symm⟩) (by rw [hN3_ne0 c3 hc3_0]; simp))
          (not_mem_usedV_addEdge (fun _ => ⟨hy1z1.symm, hz12⟩) (by rw [hN3_ne0 c3 hc3_0]; simp)) he5
        have he6 : ({x, z2} : Blk) ∉ usedEdges N5 :=
          not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
              (not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hsx_ne.2.2.2.symm hsx_ne.1.symm)
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (not_mem_usedEdges_empty _)))))
        let N6 := addEdge N5 c4 x z2
        have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hz2_m.1.symm hz2x
          (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
          (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
            (not_mem_usedV_addEdge (fun h => absurd h hc4_2) (by rw [hN3_ne0 c4 hc4_0]; simp)))
          (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
            (not_mem_usedV_addEdge (fun h => absurd h hc4_2) (by rw [hN3_ne0 c4 hc4_0]; simp))) he6
        -- Step 1: y1 (5_3_1, M = 0)
        let Fy1' := (freeC c y1) \ {j0, c2}
        have hFy1' : Fy1'.card = 3 := by
          rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hj0_fy1; exact (mem_inter.mp hc2_in).1),
            card_pair hc2_0.symm, hFy1]
        let Uy1' := (pNbr T y1) \ {z1, z2}
        have hUy1' : 5 ≤ Uy1'.card := by
          have := card_pNbr hT y1
          rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1y1; exact hz2y1),
            card_pair hz12]; omega
        have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N6 i).card ≤ 1 := by
          have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N6 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
            obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hvp := (mem_sdiff.mp hvU).1
            have hvx : v ≠ x := fun h => hx1_np (h ▸ hvp)
            have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
            have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz2⟩)
                  (by rw [hN3_ne0 i hi0]; simp))) hvu)
          rw [sum_congr rfl h0, sum_const_zero]; omega
        obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN7, hd7_1, hd7_le⟩ :=
          hall_star_5_3_1 hT hc hpair hN6 hFy1' hUy1' hMy1
            (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
              have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi2 : i ≠ c2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
                  (not_mem_usedV_addEdge (fun h => absurd h hi2) (by rw [hN3_ne0 i hi0]; simp)))⟩)
            sdiff_subset
            (fun v hv => by
              have hvp := (mem_sdiff.mp hv).1; have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
              have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
              have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
              exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z2⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z1⟩
                  (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz2 hy1z2)
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2, hs2_ne.2.1.symm⟩
                        (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz1 hy1z1) (not_mem_usedEdges_empty _)))))))
        let N7 := addStar N6 y1 Ky1 fy1
        change Compat7 T c N7 at hN7; change degN N7 y1 = degN N6 y1 + 1 at hd7_1; change ∀ w, degN N6 w ≤ degN N7 w at hd7_le
        -- Step 2: z1 (5_3_1, M <= 1)
        let Fz1' := (freeC c z1) \ {j0, c3}
        have hFz1' : Fz1'.card = 3 := by
          rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hj0_fz1; exact (mem_inter.mp hc3_in).2),
            card_pair hc3_0.symm, hFz1]
        let Uz1' := (pNbr T z1) \ {x, y1}
        have hUz1' : 5 ≤ Uz1'.card := by
          have := card_pNbr hT z1
          rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hz1x; exact pNbr_symm hz1y1),
            card_pair hy1_m.1.symm]; omega
        have hMz1 : ∑ i ∈ Fz1', (Uz1' ∩ usedV N7 i).card ≤ 1 := by
          calc ∑ i ∈ Fz1', (Uz1' ∩ usedV N7 i).card
              ≤ ∑ i ∈ Fz1', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i hi => by
                have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hsub : Uz1' ∩ usedV N7 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
                  obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                  have hvp := (mem_sdiff.mp hvU).1
                  have hvx : v ≠ x := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                  have hv1 : v ≠ y1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                  have hvz2 : v ≠ z2 := fun h => hz2z1_np (h ▸ hvp)
                  have hnot6 : v ∉ usedV N6 i :=
                    not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
                      (not_mem_usedV_addEdge (fun h => absurd h hi3)
                        (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz2⟩) (by rw [hN3_ne0 i hi0]; simp)))
                  rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
                  · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h6; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h6 hnot6
                  · exact absurd hvu hnot6
                exact (card_le_card hsub).trans (by split_ifs <;> simp)
            _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
            _ = 1 := hKy1
        obtain ⟨Kz1, fz1, _, hKz1, hfz1U, _, hN8, hd8_z1, hd8_le⟩ :=
          hall_star_5_3_1 hT hc hpair hN7 hFz1' hUz1' hMz1
            (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
              have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hnot6 : z1 ∉ usedV N6 i :=
                not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1, hz12⟩)
                  (not_mem_usedV_addEdge (fun h => absurd h hi3)
                    (not_mem_usedV_addEdge (fun _ => ⟨hy1z1.symm, hz12⟩) (by rw [hN3_ne0 i hi0]; simp)))
              rw [usedV_addStar]; split_ifs with hiK
              · simp only [mem_insert, not_or]; exact ⟨hy1z1.symm, fun h => (mem_sdiff.mp (hfy1U i hiK).1).2 (by simp [h]), hnot6⟩
              · exact hnot6⟩)
            sdiff_subset
            (fun v hv he => by
              obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({z1, v} : Blk) ∈ addStar N6 y1 Ky1 fy1 j at hj
              have hvp := (mem_sdiff.mp hv).1
              have hvx : v ≠ x := fun h => (mem_sdiff.mp hv).2 (by simp [h])
              have hv1 : v ≠ y1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
              have hnot6 : ({z1, v} : Blk) ∉ usedEdges N6 :=
                not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1, hz12⟩
                  (not_mem_usedEdges_addEdge (fun h => hvx (by
                      have : x ∈ ({z1, v} : Blk) := h ▸ by simp
                      simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm hz1_m.1; exact h'.symm))
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z1.symm, hz12⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1, hsx_ne.2.2.1.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz12, hs2_ne.2.2.1.symm⟩
                          (not_mem_usedEdges_addEdge (fun h => hv1 (by
                              have : y1 ∈ ({z1, v} : Blk) := h ▸ by simp
                              simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm hy1z1.symm; exact h'.symm))
                            (not_mem_usedEdges_empty _))))))
              rw [addStar] at hj; split_ifs at hj with hjK
              · rcases mem_insert.mp hj with heq | h6
                · have : z1 ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
                  simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1z1 h.symm; exact (mem_sdiff.mp (hfy1U j hjK).1).2 (by simp [h])
                · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h6⟩)
              · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
        let N8 := addStar N7 z1 Kz1 fz1
        change Compat7 T c N8 at hN8; change degN N8 z1 = degN N7 z1 + 1 at hd8_z1; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
        -- Step 3: x (6_3_1, M <= 2)
        let Fx' := (freeC c x) \ {j0, c3, c4}
        have hFx' : Fx'.card = 3 := by
          rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
            card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
        let Ux' := (pNbr T x) \ {z1, z2, sx}
        have hUx' : 6 ≤ Ux'.card := by
          have := card_pNbr hT x
          rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hz1x; exact hz2x; exact (mem_inter.mp hsx_in).1),
            card_insert_of_notMem (by simp [hz12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
        have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card ≤ 2 := by
          calc ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card
              ≤ ∑ i ∈ Fx', ((if i ∈ Ky1 then 1 else 0) + (if i ∈ Kz1 then 1 else 0)) := sum_le_sum fun i hi => by
                have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hsub : Ux' ∩ usedV N8 i ⊆ (if i ∈ Ky1 then {fy1 i} else ∅) ∪ (if i ∈ Kz1 then {fz1 i} else ∅) := fun v hv => by
                  obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                  have hvp := (mem_sdiff.mp hvU).1
                  have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
                  have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                  have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                  have hnot6 : v ∉ usedV N6 i :=
                    not_mem_usedV_addEdge (fun h => absurd h hi4)
                      (not_mem_usedV_addEdge (fun h => absurd h hi3)
                        (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz2⟩) (by rw [hN3_ne0 i hi0]; simp)))
                  rw [usedV_addStar] at hvu; by_cases hiZ : i ∈ Kz1
                  · rw [if_pos hiZ] at hvu; simp only [mem_insert] at hvu
                    rcases hvu with rfl | rfl | h7
                    · exact absurd rfl hvz1
                    · exact mem_union.mpr (Or.inr (by rw [if_pos hiZ]; exact mem_singleton.mpr rfl))
                    · rw [usedV_addStar] at h7; split_ifs at h7 with hiY
                      · simp only [mem_insert] at h7; rcases h7 with rfl | rfl | h6; exact absurd rfl hv1
                        exact mem_union.mpr (Or.inl (by rw [if_pos hiY]; exact mem_singleton.mpr rfl)); exact absurd h6 hnot6
                      · exact absurd h7 hnot6
                  · rw [if_neg hiZ] at hvu; rw [usedV_addStar] at hvu; split_ifs at hvu with hiY
                    · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h6; exact absurd rfl hv1
                      exact mem_union.mpr (Or.inl (by rw [if_pos hiY]; exact mem_singleton.mpr rfl)); exact absurd h6 hnot6
                    · exact absurd hvu hnot6
                exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)))
            _ = (∑ i ∈ Fx', if i ∈ Ky1 then 1 else 0) + (∑ i ∈ Fx', if i ∈ Kz1 then 1 else 0) := sum_add_distrib
            _ ≤ Ky1.card + Kz1.card := by
                rw [sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                exact Nat.add_le_add (card_le_card fun z hz => (mem_filter.mp hz).2) (card_le_card fun z hz => (mem_filter.mp hz).2)
            _ = 2 := by omega
        obtain ⟨Kx, fx, _, _, _, _, hN9, hd9x, hd9_le⟩ :=
          hall_star_6_3_1 hT hc hpair hN8 hFx' hUx' hMx
            (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
              have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hnot6x : x ∉ usedV N6 i :=
                not_mem_usedV_addEdge (fun h => absurd h hi4)
                  (not_mem_usedV_addEdge (fun h => absurd h hi3)
                    (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz2_m.1.symm⟩) (by rw [hN3_ne0 i hi0]; simp)))
              have hnot7x : x ∉ usedV N7 i := by
                rw [usedV_addStar]; split_ifs with hiY
                · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ (mem_sdiff.mp (hfy1U i hiY).1).1), hnot6x⟩
                · exact hnot6x
              rw [usedV_addStar]; split_ifs with hiZ
              · simp only [mem_insert, not_or]; exact ⟨hz1_m.1.symm, fun h => (mem_sdiff.mp (hfz1U i hiZ).1).2 (by simp [h]), hnot7x⟩
              · exact hnot7x⟩)
            sdiff_subset
            (fun v hv he => by
              obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N7 z1 Kz1 fz1 j at hj
              have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
              have hvn : v ≠ z1 ∧ v ≠ z2 ∧ v ≠ sx := by
                have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
              have hnot6 : ({x, v} : Blk) ∉ usedEdges N6 :=
                not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hz2_m.1.symm)
                  (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hz1_m.1.symm)
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz2_m.1.symm⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (not_mem_usedEdges_empty _))))))
              have hnot7 : ({x, v} : Blk) ∉ N7 j := fun h7 => by
                change ({x, v} : Blk) ∈ addStar N6 y1 Ky1 fy1 j at h7
                rw [addStar] at h7; split_ifs at h7 with hjY
                · rcases mem_insert.mp h7 with heq | h6
                  · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
                    simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ (mem_sdiff.mp (hfy1U j hjY).1).1)
                  · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h6⟩)
                · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
              rw [addStar] at hj; split_ifs at hj with hjZ
              · rcases mem_insert.mp hj with heq | h7
                · have : x ∈ ({z1, fz1 j} : Blk) := heq ▸ by simp
                  simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hz1_m.1 h.symm; exact (mem_sdiff.mp (hfz1U j hjZ).1).2 (by simp [h])
                · exact hnot7 h7
              · exact hnot7 hj)
        let N9 := addStar N8 x Kx fx
        change Compat7 T c N9 at hN9; change degN N9 x = degN N8 x + 1 at hd9x; change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
        have hi1 : degN N1 y1 = degN N0 y1 + 1 ∧ degN N1 z1 = degN N0 z1 + 1 := degN_addEdge_inc N0 j0 he1
        have hi2 : degN N2 z2 = degN N1 z2 + 1 ∧ degN N2 s2 = degN N1 s2 + 1 := degN_addEdge_inc N1 j0 he2
        have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 sx = degN N2 sx + 1 := degN_addEdge_inc N2 j0 he3
        have hi4 : degN N4 y1 = degN N3 y1 + 1 ∧ degN N4 z2 = degN N3 z2 + 1 := degN_addEdge_inc N3 c2 he4
        have hi5 : degN N5 x = degN N4 x + 1 ∧ degN N5 z1 = degN N4 z1 + 1 := degN_addEdge_inc N4 c3 he5
        have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 z2 = degN N5 z2 + 1 := degN_addEdge_inc N5 c4 he6
        have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
            degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v := fun v =>
          ⟨degN_addEdge_ge N1 j0 z2 s2 v, degN_addEdge_ge N2 j0 x sx v, degN_addEdge_ge N3 c2 y1 z2 v,
           degN_addEdge_ge N4 c3 x z1 v, degN_addEdge_ge N5 c4 x z2 v⟩
        refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hle x; have := hd7_le x; have := hd8_le x; omega) fun y hyd => ?_
        have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
        have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
        simp only [mem_insert, mem_singleton] at hyR
        rcases hyR with hy | hy | hy <;> rw [hy]
        · have := hle y1; have := hd8_le y1; have := hd9_le y1; omega
        · have := hle z1; have := hd7_le z1; have := hd9_le z1; omega
        · have := hle z2; have := hd7_le z2; have := hd8_le z2; have := hd9_le z2; omega

/-- Subcase 3 (`z1 ∈ pNbr T y1, z2 ∉ pNbr T y1, z2 ∈ pNbr T z1`) given singleton `B` with `(B ∩ W).card ≤ 1, x ∉ B`. -/
private lemma solve_13_12_sub3_of_sing {T : Spc} (hT : Packing T) {x y1 z1 z2 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, z1, z2})
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hz12 : z1 ≠ z2)
    (hy1x_np : y1 ∉ pNbr T x) (hz1x : z1 ∈ pNbr T x) (hz2x : z2 ∈ pNbr T x)
    (hz1y1 : z1 ∈ pNbr T y1) (hz2y1_np : z2 ∉ pNbr T y1) (hz2z1 : z2 ∈ pNbr T z1)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {j0 : Col7} {B : Blk} (hBT : B ∈ T) (hcl : colClass c j0 = {B})
    (hxnB : x ∉ B) (hBW1 : (B ∩ {x, y1, z1, z2}).card ≤ 1) :
    SaturatedRecovery T := by
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz1_m : z1 ≠ x ∧ d T z1 = 2 := (mem_filter.mp (show z1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz2_m : z2 ≠ x ∧ d T z2 = 2 := (mem_filter.mp (show z2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hFz1 : (freeC c z1).card = 5 := by have := card_freeC hc z1; omega
  have hFz2 : (freeC c z2).card = 5 := by have := card_freeC hc z2; omega
  have hB3 : B.card = 3 := Packing.size hT B hBT
  let W : Blk := {x, y1, z1, z2}
  have hBW1' : (B ∩ W).card ≤ 1 := hBW1
  let S0 : Blk := uncV c j0 \ W
  have hS0_ne : ∀ s ∈ S0, s ≠ x ∧ s ≠ y1 ∧ s ≠ z1 ∧ s ≠ z2 := fun s hs => by
    have h := (mem_sdiff.mp hs).2; simp only [W, mem_insert, mem_singleton] at h; push Not at h; exact h
  have hc_1z1 : 3 ≤ (freeC c y1 ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c z1); omega
  have hc_z12 : 3 ≤ (freeC c z1 ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c z1) (B := freeC c z2); omega
  have hc_xz1 : 4 ≤ (freeC c x ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z1); omega
  have hc_xz2 : 4 ≤ (freeC c x ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z2); omega
  have hx1_np : x ∉ pNbr T y1 := fun h => hy1x_np (pNbr_symm h)
  have hy1z2_np : y1 ∉ pNbr T z2 := fun h => hz2y1_np (pNbr_symm h)
  have hj0_fx : j0 ∈ freeC c x := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hxnB⟩
  -- 4 cases: y1 ∈ B, z1 ∈ B, z2 ∈ B, B ∩ W = ∅
  by_cases hy1B : y1 ∈ B
  · -- Case 3a: y1 ∈ B -> j0 ∉ freeC y1; match {z2, s2}, {x, sx} in j0; add {y1,z1}, {z1,z2}, {x,z1}, {x,z2}; y1 (6_4_2, M=0), x (6_3_1, M<=2)!
    have hz1nB : z1 ∉ B := fun h => by
      have hsub : ({y1, z1} : Blk) ⊆ B ∩ W := fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hy1B, by simp [W]⟩; exact mem_inter.mpr ⟨h, by simp [W]⟩
      have := card_le_card hsub; rw [card_pair hy1z1] at this; omega
    have hz2nB : z2 ∉ B := fun h => by
      have hsub : ({y1, z2} : Blk) ⊆ B ∩ W := fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hy1B, by simp [W]⟩; exact mem_inter.mpr ⟨h, by simp [W]⟩
      have := card_le_card hsub; rw [card_pair hy1z2] at this; omega
    have hj0_ny1 : j0 ∉ freeC c y1 := not_mem_freeC_of_singleton hcl hy1B
    have hz2_S0 : 2 ≤ (pNbr T z2 ∩ S0).card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z2; have h2 := card_pNbr hT z2
      have h3 : ((W \ B) ∩ pNbr T z2).card ≤ 2 := by
        have hsub : (W \ B) ∩ pNbr T z2 ⊆ {x, z1} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
          simp only [W, mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl; simp; exact absurd hup hy1z2_np; simp; exact absurd rfl (mem_filter.mp hup).2.1
        exact (card_le_card hsub).trans card_le_two
      change (pNbr T z2).card ≤ (pNbr T z2 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z2).card at h1; omega
    have hx_S0 : 4 ≤ (pNbr T x ∩ S0).card := by
      have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) x; have h2 := card_pNbr hT x
      have h3 : ((W \ B) ∩ pNbr T x).card ≤ 2 := by
        have hsub : (W \ B) ∩ pNbr T x ⊆ {z1, z2} := fun u hu => by
          have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
          simp only [W, mem_insert, mem_singleton] at huW
          rcases huW with rfl | rfl | rfl | rfl; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hy1x_np; simp; simp
        exact (card_le_card hsub).trans card_le_two
      change (pNbr T x).card ≤ (pNbr T x ∩ S0).card + 3 + ((W \ B) ∩ pNbr T x).card at h1; omega
    obtain ⟨s2, hs2⟩ := card_pos.mp (by omega : 0 < (pNbr T z2 ∩ S0).card)
    obtain ⟨sx, hsx⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T x ∩ S0) (a := s2); omega : 0 < ((pNbr T x ∩ S0).erase s2).card)
    have hsx2 : sx ≠ s2 := (mem_erase.mp hsx).1; have hsx_in := mem_of_mem_erase hsx
    have hs2_ne := hS0_ne s2 (mem_inter.mp hs2).2; have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
    obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (freeC c y1 ∩ freeC c z1).card)
    have hc1_0 : c1 ≠ j0 := fun h => hj0_ny1 (h ▸ (mem_inter.mp hc1).1)
    obtain ⟨c2, hc2⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c z1 ∩ freeC c z2) {j0, c1}
      have hi : ((freeC c z1 ∩ freeC c z2) ∩ {j0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((freeC c z1 ∩ freeC c z2) \ {j0, c1}).card)
    have hc2_in := (mem_sdiff.mp hc2).1
    have hc2_0 : c2 ≠ j0 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
    have hc2_1 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
    obtain ⟨c3, hc3⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z1) {j0, c1, c2}
      have h3 : ({j0, c1, c2} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hi : ((freeC c x ∩ freeC c z1) ∩ {j0, c1, c2}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
      omega : 0 < ((freeC c x ∩ freeC c z1) \ {j0, c1, c2}).card)
    have hc3_in := (mem_sdiff.mp hc3).1
    have hc3_0 : c3 ≠ j0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
    have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
    have hc3_2 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
    obtain ⟨c4, hc4⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {j0, c2, c3}
      have h3 : ({j0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hi : ((freeC c x ∩ freeC c z2) ∩ {j0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
      omega : 0 < ((freeC c x ∩ freeC c z2) \ {j0, c2, c3}).card)
    have hc4_in := (mem_sdiff.mp hc4).1
    have hc4_0 : c4 ≠ j0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
    let N0 : Col7 → Spc := fun _ => ∅
    have he1 : ({z2, s2} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
    let N1 := addEdge N0 j0 z2 s2
    have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hs2_ne.2.2.2.symm (mem_inter.mp hs2).1
      (mem_uncV_of_singleton hcl hz2nB) (mem_sdiff.mp (mem_inter.mp hs2).2).1 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
    have he2 : ({x, sx} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsx2⟩ (not_mem_usedEdges_empty _)
    let N2 := addEdge N1 j0 x sx
    have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hsx_ne.1.symm (mem_inter.mp hsx_in).1
      (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1.symm, hs2_ne.1.symm⟩) (not_mem_usedV_empty _ _))
      (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsx2⟩) (not_mem_usedV_empty _ _)) he2
    have hN2_ne0 : ∀ i : Col7, i ≠ j0 → usedV N2 i = ∅ := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
    have hnot_N2_W : ∀ u v : Pt, u ∈ W → v ∈ W → ({u, v} : Blk) ∉ usedEdges N2 := fun u v hu hv =>
      not_mem_usedEdges_addEdge (fun h => by
        have : sx ∈ ({u, v} : Blk) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hu
        · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hv)
        (not_mem_usedEdges_addEdge (fun h => by
          have : s2 ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hs2).2).2 hu
          · exact (mem_sdiff.mp (mem_inter.mp hs2).2).2 hv) (not_mem_usedEdges_empty _))
    have he3 : ({y1, z1} : Blk) ∉ usedEdges N2 := hnot_N2_W y1 z1 (by simp [W]) (by simp [W])
    let N3 := addEdge N2 c1 y1 z1
    have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hy1z1 hz1y1
      (mem_filter.mp (mem_inter.mp hc1).1).2 (mem_filter.mp (mem_inter.mp hc1).2).2
      (by rw [hN2_ne0 c1 hc1_0]; simp) (by rw [hN2_ne0 c1 hc1_0]; simp) he3
    have he4 : ({z1, z2} : Blk) ∉ usedEdges N3 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨hy1z2.symm, hz12.symm⟩ (hnot_N2_W z1 z2 (by simp [W]) (by simp [W]))
    let N4 := addEdge N3 c2 z1 z2
    have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hz12 hz2z1
      (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN2_ne0 c2 hc2_0]; simp))
      (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN2_ne0 c2 hc2_0]; simp)) he4
    have he5 : ({x, z1} : Blk) ∉ usedEdges N4 :=
      not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N2_W x z1 (by simp [W]) (by simp [W])))
    let N5 := addEdge N4 c3 x z1
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hz1_m.1.symm hz1x
      (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc3_2)
        (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN2_ne0 c3 hc3_0]; simp)))
      (not_mem_usedV_addEdge (fun h => absurd h hc3_2)
        (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN2_ne0 c3 hc3_0]; simp))) he5
    have he6 : ({x, z2} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N2_W x z2 (by simp [W]) (by simp [W]))))
    let N6 := addEdge N5 c4 x z2
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hz2_m.1.symm hz2x
      (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
      (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
        (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN2_ne0 c4 hc4_0]; simp))))
      (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
        (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN2_ne0 c4 hc4_0]; simp)))) he6
    -- Step 1: y1 via hall_star_6_4_2 (M = 0)
    let Fy1' := (freeC c y1).erase c1
    have hFy1' : Fy1'.card = 4 := by rw [card_erase_of_mem (mem_inter.mp hc1).1, hFy1]
    let Uy1' := (pNbr T y1).erase z1
    have hUy1' : 6 ≤ Uy1'.card := by have := card_pNbr hT y1; rw [card_erase_of_mem hz1y1]; omega
    have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N6 i).card ≤ 2 := by
      have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N6 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
        have hi0 : i ≠ j0 := fun h => hj0_ny1 (h ▸ mem_of_mem_erase hi)
        have hi1 : i ≠ c1 := (mem_erase.mp hi).1
        have hvp := mem_of_mem_erase hvU
        have hvx : v ≠ x := fun h => hx1_np (h ▸ hvp)
        have hvz1 : v ≠ z1 := (mem_erase.mp hvU).1
        have hvz2 : v ≠ z2 := fun h => hz2y1_np (h ▸ hvp)
        exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
              (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN2_ne0 i hi0]; simp)))) hvu)
      rw [sum_congr rfl h0, sum_const_zero]; omega
    obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN7, hd7_1, hd7_le⟩ :=
      hall_star_6_4_2 hT hc hpair hN6 hFy1' hUy1' hMy1
        (fun i hi => ⟨(mem_filter.mp (mem_of_mem_erase hi)).2, by
          have hi0 : i ≠ j0 := fun h => hj0_ny1 (h ▸ mem_of_mem_erase hi)
          have hi1 : i ≠ c1 := (mem_erase.mp hi).1
          exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1z1, hy1z2⟩)
                (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN2_ne0 i hi0]; simp))))⟩)
        (erase_subset _ _)
        (fun v hv => by
          have hvp := mem_of_mem_erase hv; have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
          have hvz1 : v ≠ z1 := (mem_erase.mp hv).1
          exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z2⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z1⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z1, hy1z2⟩
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz1 hy1z1)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2, hs2_ne.2.1.symm⟩ (not_mem_usedEdges_empty _)))))))
    let N7 := addStar N6 y1 Ky1 fy1
    change Compat7 T c N7 at hN7; change degN N7 y1 = degN N6 y1 + 2 at hd7_1; change ∀ w, degN N6 w ≤ degN N7 w at hd7_le
    -- Step 2: x via hall_star_6_3_1 (M <= 2)
    let Fx' := (freeC c x) \ {j0, c3, c4}
    have hFx' : Fx'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
        card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
    let Ux' := (pNbr T x) \ {z1, z2, sx}
    have hUx' : 6 ≤ Ux'.card := by
      have := card_pNbr hT x
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hz1x; exact hz2x; exact (mem_inter.mp hsx_in).1),
        card_insert_of_notMem (by simp [hz12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
    have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N7 i).card ≤ 2 := by
      calc ∑ i ∈ Fx', (Ux' ∩ usedV N7 i).card
          ≤ ∑ i ∈ Fx', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i hi => by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hsub : Ux' ∩ usedV N7 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
              obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
              have hvp := (mem_sdiff.mp hvU).1
              have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
              have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
              have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
              have hnot6 : v ∉ usedV N6 i :=
                not_mem_usedV_addEdge (fun h => absurd h hi4)
                  (not_mem_usedV_addEdge (fun h => absurd h hi3)
                    (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
                      (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN2_ne0 i hi0]; simp))))
              rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
              · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h6; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h6 hnot6
              · exact absurd hvu hnot6
            exact (card_le_card hsub).trans (by split_ifs <;> simp)
        _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
        _ = 2 := hKy1
    obtain ⟨Kx, fx, _, _, _, _, hN8, hd8x, hd8_le⟩ :=
      hall_star_6_3_1 hT hc hpair hN7 hFx' hUx' hMx
        (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hnot6x : x ∉ usedV N6 i :=
            not_mem_usedV_addEdge (fun h => absurd h hi4)
              (not_mem_usedV_addEdge (fun h => absurd h hi3)
                (not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1.symm, hz2_m.1.symm⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN2_ne0 i hi0]; simp))))
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ mem_of_mem_erase (hfy1U i hiK).1), hnot6x⟩
          · exact hnot6x⟩)
        sdiff_subset
        (fun v hv he => by
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N6 y1 Ky1 fy1 j at hj
          have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
          have hvn : v ≠ z1 ∧ v ≠ z2 ∧ v ≠ sx := by
            have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
          have hnot6 : ({x, v} : Blk) ∉ usedEdges N6 :=
            not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hz2_m.1.symm)
              (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hz1_m.1.symm)
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩ (not_mem_usedEdges_empty _))))))
          rw [addStar] at hj; split_ifs at hj with hjK
          · rcases mem_insert.mp hj with heq | h6
            · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ mem_of_mem_erase (hfy1U j hjK).1)
            · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h6⟩)
          · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
    let N8 := addStar N7 x Kx fx
    change Compat7 T c N8 at hN8; change degN N8 x = degN N7 x + 1 at hd8x; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
    have hi1 : degN N1 z2 = degN N0 z2 + 1 ∧ degN N1 s2 = degN N0 s2 + 1 := degN_addEdge_inc N0 j0 he1
    have hi2 : degN N2 x = degN N1 x + 1 ∧ degN N2 sx = degN N1 sx + 1 := degN_addEdge_inc N1 j0 he2
    have hi3 : degN N3 y1 = degN N2 y1 + 1 ∧ degN N3 z1 = degN N2 z1 + 1 := degN_addEdge_inc N2 c1 he3
    have hi4 : degN N4 z1 = degN N3 z1 + 1 ∧ degN N4 z2 = degN N3 z2 + 1 := degN_addEdge_inc N3 c2 he4
    have hi5 : degN N5 x = degN N4 x + 1 ∧ degN N5 z1 = degN N4 z1 + 1 := degN_addEdge_inc N4 c3 he5
    have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 z2 = degN N5 z2 + 1 := degN_addEdge_inc N5 c4 he6
    have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
        degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v := fun v =>
      ⟨degN_addEdge_ge N1 j0 x sx v, degN_addEdge_ge N2 c1 y1 z1 v, degN_addEdge_ge N3 c2 z1 z2 v,
       degN_addEdge_ge N4 c3 x z1 v, degN_addEdge_ge N5 c4 x z2 v⟩
    refine recovery_of_compat7 hT hx huniq hc hN8 (by have := hle x; have := hd7_le x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · have := hle y1; have := hd8_le y1; omega
    · have := hle z1; have := hd7_le z1; have := hd8_le z1; omega
    · have := hle z2; have := hd7_le z2; have := hd8_le z2; omega
  · by_cases hz2B : z2 ∈ B
    · -- Case 3c: z2 ∈ B -> j0 ∉ freeC z2; match {y1, s1}, {x, sx} in j0; add {y1,z1},{z1,z2},{x,z1},{x,z2}; y1 (5_3_1, M=0), z2 (5_3_1, M<=1), x (6_3_1, M<=2)!
      have hj0_nz2 : j0 ∉ freeC c z2 := not_mem_freeC_of_singleton hcl hz2B
      have hj0_fy1 : j0 ∈ freeC c y1 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hy1B⟩
      have hy1_S0 : 3 ≤ (pNbr T y1 ∩ S0).card := by
        have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) y1; have h2 := card_pNbr hT y1
        have h3 : ((W \ B) ∩ pNbr T y1).card ≤ 1 := by
          have hsub : (W \ B) ∩ pNbr T y1 ⊆ {z1} := fun u hu => by
            have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
            simp only [W, mem_insert, mem_singleton] at huW
            rcases huW with rfl | rfl | rfl | rfl; exact absurd hup hx1_np; exact absurd rfl (mem_filter.mp hup).2.1; simp; exact absurd hup hz2y1_np
          exact (card_le_card hsub).trans (by simp)
        change (pNbr T y1).card ≤ (pNbr T y1 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T y1).card at h1; omega
      have hx_S0 : 5 ≤ (pNbr T x ∩ S0).card := by
        have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) x; have h2 := card_pNbr hT x
        have h3 : ((W \ B) ∩ pNbr T x).card ≤ 1 := by
          have hsub : (W \ B) ∩ pNbr T x ⊆ {z1} := fun u hu => by
            have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunB := (mem_sdiff.mp (mem_inter.mp hu).1).2
            have hup := (mem_inter.mp hu).2; simp only [W, mem_insert, mem_singleton] at huW
            rcases huW with rfl | rfl | rfl | rfl; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hy1x_np; simp; exact absurd hz2B hunB
          exact (card_le_card hsub).trans (by simp)
        change (pNbr T x).card ≤ (pNbr T x ∩ S0).card + 3 + ((W \ B) ∩ pNbr T x).card at h1; omega
      obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T y1 ∩ S0).card)
      obtain ⟨sx, hsx⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T x ∩ S0) (a := s1); omega : 0 < ((pNbr T x ∩ S0).erase s1).card)
      have hsx1 : sx ≠ s1 := (mem_erase.mp hsx).1; have hsx_in := mem_of_mem_erase hsx
      have hs1_ne := hS0_ne s1 (mem_inter.mp hs1).2; have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c y1 ∩ freeC c z1) (a := j0); omega : 0 < ((freeC c y1 ∩ freeC c z1).erase j0).card)
      have hc1_0 : c1 ≠ j0 := (mem_erase.mp hc1).1; have hc1_in := mem_of_mem_erase hc1
      obtain ⟨c2, hc2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c z1 ∩ freeC c z2) (a := c1); omega : 0 < ((freeC c z1 ∩ freeC c z2).erase c1).card)
      have hc2_1 : c2 ≠ c1 := (mem_erase.mp hc2).1; have hc2_in := mem_of_mem_erase hc2
      have hc2_0 : c2 ≠ j0 := fun h => hj0_nz2 (h ▸ (mem_inter.mp hc2_in).2)
      obtain ⟨c3, hc3⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z1) {j0, c1, c2}
        have h3 : ({j0, c1, c2} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
        have hi : ((freeC c x ∩ freeC c z1) ∩ {j0, c1, c2}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
        omega : 0 < ((freeC c x ∩ freeC c z1) \ {j0, c1, c2}).card)
      have hc3_in := (mem_sdiff.mp hc3).1
      have hc3_0 : c3 ≠ j0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      have hc3_2 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      obtain ⟨c4, hc4⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {c2, c3}
        have hi : ((freeC c x ∩ freeC c z2) ∩ {c2, c3}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < ((freeC c x ∩ freeC c z2) \ {c2, c3}).card)
      have hc4_in := (mem_sdiff.mp hc4).1
      have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
      have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
      have hc4_0 : c4 ≠ j0 := fun h => hj0_nz2 (h ▸ (mem_inter.mp hc4_in).2)
      let N0 : Col7 → Spc := fun _ => ∅
      have he1 : ({y1, s1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
      let N1 := addEdge N0 j0 y1 s1
      have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hs1_ne.2.1.symm (mem_inter.mp hs1).1
        (mem_uncV_of_singleton hcl hy1B) (mem_sdiff.mp (mem_inter.mp hs1).2).1 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
      have he2 : ({x, sx} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.1, hsx1⟩ (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 j0 x sx
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hsx_ne.1.symm (mem_inter.mp hsx_in).1
        (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
        (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hs1_ne.1.symm⟩) (not_mem_usedV_empty _ _))
        (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.1, hsx1⟩) (not_mem_usedV_empty _ _)) he2
      have hN2_ne0 : ∀ i : Col7, i ≠ j0 → usedV N2 i = ∅ := fun i hi0 => by
        rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
      have hnot_N2_W : ∀ u v : Pt, u ∈ W → v ∈ W → ({u, v} : Blk) ∉ usedEdges N2 := fun u v hu hv =>
        not_mem_usedEdges_addEdge (fun h => by
          have : sx ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hu
          · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hv)
          (not_mem_usedEdges_addEdge (fun h => by
            have : s1 ∈ ({u, v} : Blk) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
            · exact (mem_sdiff.mp (mem_inter.mp hs1).2).2 hu
            · exact (mem_sdiff.mp (mem_inter.mp hs1).2).2 hv) (not_mem_usedEdges_empty _))
      have he3 : ({y1, z1} : Blk) ∉ usedEdges N2 := hnot_N2_W y1 z1 (by simp [W]) (by simp [W])
      let N3 := addEdge N2 c1 y1 z1
      have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hy1z1 hz1y1
        (mem_filter.mp (mem_inter.mp hc1_in).1).2 (mem_filter.mp (mem_inter.mp hc1_in).2).2
        (by rw [hN2_ne0 c1 hc1_0]; simp) (by rw [hN2_ne0 c1 hc1_0]; simp) he3
      have he4 : ({z1, z2} : Blk) ∉ usedEdges N3 :=
        not_mem_usedEdges_addEdge_of_not_mem ⟨hy1z2.symm, hz12.symm⟩ (hnot_N2_W z1 z2 (by simp [W]) (by simp [W]))
      let N4 := addEdge N3 c2 z1 z2
      have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hz12 hz2z1
        (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
        (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN2_ne0 c2 hc2_0]; simp))
        (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN2_ne0 c2 hc2_0]; simp)) he4
      have he5 : ({x, z1} : Blk) ∉ usedEdges N4 :=
        not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N2_W x z1 (by simp [W]) (by simp [W])))
      let N5 := addEdge N4 c3 x z1
      have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hz1_m.1.symm hz1x
        (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
        (not_mem_usedV_addEdge (fun h => absurd h hc3_2) (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN2_ne0 c3 hc3_0]; simp)))
        (not_mem_usedV_addEdge (fun h => absurd h hc3_2) (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN2_ne0 c3 hc3_0]; simp))) he5
      have he6 : ({x, z2} : Blk) ∉ usedEdges N5 :=
        not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N2_W x z2 (by simp [W]) (by simp [W]))))
      let N6 := addEdge N5 c4 x z2
      have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hz2_m.1.symm hz2x
        (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
        (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
          (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN2_ne0 c4 hc4_0]; simp))))
        (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
          (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN2_ne0 c4 hc4_0]; simp)))) he6
      -- Step 1: y1 (5_3_1, M = 0)
      let Fy1' := (freeC c y1) \ {j0, c1}
      have hFy1' : Fy1'.card = 3 := by
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hj0_fy1; exact (mem_inter.mp hc1_in).1),
          card_pair hc1_0.symm, hFy1]
      let Uy1' := (pNbr T y1) \ {z1, s1}
      have hUy1' : 5 ≤ Uy1'.card := by
        have := card_pNbr hT y1
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1y1; exact (mem_inter.mp hs1).1),
          card_pair hs1_ne.2.2.1.symm]; omega
      have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N6 i).card ≤ 1 := by
        have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N6 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hvp := (mem_sdiff.mp hvU).1
          have hvx : v ≠ x := fun h => hx1_np (h ▸ hvp)
          have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
          have hvz2 : v ≠ z2 := fun h => hz2y1_np (h ▸ hvp)
          exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
                (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN2_ne0 i hi0]; simp)))) hvu)
        rw [sum_congr rfl h0, sum_const_zero]; omega
      obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN7, hd7_1, hd7_le⟩ :=
        hall_star_5_3_1 hT hc hpair hN6 hFy1' hUy1' hMy1
          (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hy1z1, hy1z2⟩)
                  (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN2_ne0 i hi0]; simp))))⟩)
          sdiff_subset
          (fun v hv => by
            have hvp := (mem_sdiff.mp hv).1; have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
            have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
            have hvs1 : v ≠ s1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
            exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z2⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z1⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z1, hy1z2⟩
                  (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz1 hy1z1)
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvs1 hs1_ne.2.1.symm) (not_mem_usedEdges_empty _)))))))
      let N7 := addStar N6 y1 Ky1 fy1
      change Compat7 T c N7 at hN7; change degN N7 y1 = degN N6 y1 + 1 at hd7_1; change ∀ w, degN N6 w ≤ degN N7 w at hd7_le
      -- Step 2: z2 (5_3_1, M <= 1)
      let Fz2' := (freeC c z2) \ {c2, c4}
      have hFz2' : Fz2'.card = 3 := by
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hc2_in).2; exact (mem_inter.mp hc4_in).2),
          card_pair hc4_2.symm, hFz2]
      let Uz2' := (pNbr T z2) \ {x, z1}
      have hUz2' : 5 ≤ Uz2'.card := by
        have := card_pNbr hT z2
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hz2x; exact pNbr_symm hz2z1),
          card_pair hz1_m.1.symm]; omega
      have hMz2 : ∑ i ∈ Fz2', (Uz2' ∩ usedV N7 i).card ≤ 1 := by
        calc ∑ i ∈ Fz2', (Uz2' ∩ usedV N7 i).card
            ≤ ∑ i ∈ Fz2', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i hi => by
              have hi0 : i ≠ j0 := fun h => hj0_nz2 (h ▸ (mem_sdiff.mp hi).1)
              have hi2 : i ≠ c2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hsub : Uz2' ∩ usedV N7 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
                obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                have hvp := (mem_sdiff.mp hvU).1
                have hvx : v ≠ x := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                have hv1 : v ≠ y1 := fun h => hy1z2_np (h ▸ hvp)
                have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                have hnot6 : v ∉ usedV N6 i :=
                  not_mem_usedV_addEdge (fun h => absurd h hi4)
                    (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
                      (not_mem_usedV_addEdge (fun h => absurd h hi2)
                        (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN2_ne0 i hi0]; simp))))
                rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
                · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h6; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h6 hnot6
                · exact absurd hvu hnot6
              exact (card_le_card hsub).trans (by split_ifs <;> simp)
          _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
          _ = 1 := hKy1
      obtain ⟨Kz2, fz2, _, hKz2, hfz2U, _, hN8, hd8_z2, hd8_le⟩ :=
        hall_star_5_3_1 hT hc hpair hN7 hFz2' hUz2' hMz2
          (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
            have hi0 : i ≠ j0 := fun h => hj0_nz2 (h ▸ (mem_sdiff.mp hi).1)
            have hi2 : i ≠ c2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hnot6 : z2 ∉ usedV N6 i :=
              not_mem_usedV_addEdge (fun h => absurd h hi4)
                (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1, hz12.symm⟩)
                  (not_mem_usedV_addEdge (fun h => absurd h hi2)
                    (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN2_ne0 i hi0]; simp))))
            rw [usedV_addStar]; split_ifs with hiK
            · simp only [mem_insert, not_or]; exact ⟨hy1z2.symm, fun h => hz2y1_np (h ▸ (mem_sdiff.mp (hfy1U i hiK).1).1), hnot6⟩
            · exact hnot6⟩)
          sdiff_subset
          (fun v hv he => by
            obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({z2, v} : Blk) ∈ addStar N6 y1 Ky1 fy1 j at hj
            have hvp := (mem_sdiff.mp hv).1
            have hvx : v ≠ x := fun h => (mem_sdiff.mp hv).2 (by simp [h])
            have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
            have hnot6 : ({z2, v} : Blk) ∉ usedEdges N6 :=
              not_mem_usedEdges_addEdge (fun h => hvx (by
                  have : x ∈ ({z2, v} : Blk) := h ▸ by simp
                  simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm hz2_m.1; exact h'.symm))
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1, hz12.symm⟩
                  (not_mem_usedEdges_addEdge (fun h => hvz1 (by
                      have : z1 ∈ ({z2, v} : Blk) := h ▸ by simp
                      simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm hz12.symm; exact h'.symm))
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2.symm, hz12.symm⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1, hsx_ne.2.2.2.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2.symm, hs1_ne.2.2.2.symm⟩ (not_mem_usedEdges_empty _))))))
            rw [addStar] at hj; split_ifs at hj with hjK
            · rcases mem_insert.mp hj with heq | h6
              · have : z2 ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
                simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1z2 h.symm; exact hz2y1_np (h ▸ (mem_sdiff.mp (hfy1U j hjK).1).1)
              · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h6⟩)
            · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
      let N8 := addStar N7 z2 Kz2 fz2
      change Compat7 T c N8 at hN8; change degN N8 z2 = degN N7 z2 + 1 at hd8_z2; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
      -- Step 3: x (6_3_1, M <= 2)
      let Fx' := (freeC c x) \ {j0, c3, c4}
      have hFx' : Fx'.card = 3 := by
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
          card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
      let Ux' := (pNbr T x) \ {z1, z2, sx}
      have hUx' : 6 ≤ Ux'.card := by
        have := card_pNbr hT x
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hz1x; exact hz2x; exact (mem_inter.mp hsx_in).1),
          card_insert_of_notMem (by simp [hz12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
      have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card ≤ 2 := by
        calc ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card
            ≤ ∑ i ∈ Fx', ((if i ∈ Ky1 then 1 else 0) + (if i ∈ Kz2 then 1 else 0)) := sum_le_sum fun i hi => by
              have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hsub : Ux' ∩ usedV N8 i ⊆ (if i ∈ Ky1 then {fy1 i} else ∅) ∪ (if i ∈ Kz2 then {fz2 i} else ∅) := fun v hv => by
                obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                have hvp := (mem_sdiff.mp hvU).1
                have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
                have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                have hnot6 : v ∉ usedV N6 i :=
                  not_mem_usedV_addEdge (fun h => absurd h hi4)
                    (not_mem_usedV_addEdge (fun h => absurd h hi3)
                      (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
                        (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN2_ne0 i hi0]; simp))))
                rw [usedV_addStar] at hvu; by_cases hiZ : i ∈ Kz2
                · rw [if_pos hiZ] at hvu; simp only [mem_insert] at hvu
                  rcases hvu with rfl | rfl | h7
                  · exact absurd rfl hvz2
                  · exact mem_union.mpr (Or.inr (by rw [if_pos hiZ]; exact mem_singleton.mpr rfl))
                  · rw [usedV_addStar] at h7; split_ifs at h7 with hiY
                    · simp only [mem_insert] at h7; rcases h7 with rfl | rfl | h6; exact absurd rfl hv1
                      exact mem_union.mpr (Or.inl (by rw [if_pos hiY]; exact mem_singleton.mpr rfl)); exact absurd h6 hnot6
                    · exact absurd h7 hnot6
                · rw [if_neg hiZ] at hvu; rw [usedV_addStar] at hvu; split_ifs at hvu with hiY
                  · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h6; exact absurd rfl hv1
                    exact mem_union.mpr (Or.inl (by rw [if_pos hiY]; exact mem_singleton.mpr rfl)); exact absurd h6 hnot6
                  · exact absurd hvu hnot6
              exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)))
          _ = (∑ i ∈ Fx', if i ∈ Ky1 then 1 else 0) + (∑ i ∈ Fx', if i ∈ Kz2 then 1 else 0) := sum_add_distrib
          _ ≤ Ky1.card + Kz2.card := by
              rw [sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
              exact Nat.add_le_add (card_le_card fun z hz => (mem_filter.mp hz).2) (card_le_card fun z hz => (mem_filter.mp hz).2)
          _ = 2 := by omega
      obtain ⟨Kx, fx, _, _, _, _, hN9, hd9x, hd9_le⟩ :=
        hall_star_6_3_1 hT hc hpair hN8 hFx' hUx' hMx
          (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hnot6x : x ∉ usedV N6 i :=
              not_mem_usedV_addEdge (fun h => absurd h hi4)
                (not_mem_usedV_addEdge (fun h => absurd h hi3)
                  (not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1.symm, hz2_m.1.symm⟩)
                    (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN2_ne0 i hi0]; simp))))
            have hnot7x : x ∉ usedV N7 i := by
              rw [usedV_addStar]; split_ifs with hiY
              · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ (mem_sdiff.mp (hfy1U i hiY).1).1), hnot6x⟩
              · exact hnot6x
            rw [usedV_addStar]; split_ifs with hiZ
            · simp only [mem_insert, not_or]; exact ⟨hz2_m.1.symm, fun h => (mem_sdiff.mp (hfz2U i hiZ).1).2 (by simp [h]), hnot7x⟩
            · exact hnot7x⟩)
          sdiff_subset
          (fun v hv he => by
            obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N7 z2 Kz2 fz2 j at hj
            have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
            have hvn : v ≠ z1 ∧ v ≠ z2 ∧ v ≠ sx := by
              have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
            have hnot6 : ({x, v} : Blk) ∉ usedEdges N6 :=
              not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hz2_m.1.symm)
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hz1_m.1.symm)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _))))))
            have hnot7 : ({x, v} : Blk) ∉ N7 j := fun h7 => by
              change ({x, v} : Blk) ∈ addStar N6 y1 Ky1 fy1 j at h7
              rw [addStar] at h7; split_ifs at h7 with hjY
              · rcases mem_insert.mp h7 with heq | h6
                · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
                  simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ (mem_sdiff.mp (hfy1U j hjY).1).1)
                · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h6⟩)
              · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
            rw [addStar] at hj; split_ifs at hj with hjZ
            · rcases mem_insert.mp hj with heq | h7
              · have : x ∈ ({z2, fz2 j} : Blk) := heq ▸ by simp
                simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hz2_m.1 h.symm; exact (mem_sdiff.mp (hfz2U j hjZ).1).2 (by simp [h])
              · exact hnot7 h7
            · exact hnot7 hj)
      let N9 := addStar N8 x Kx fx
      change Compat7 T c N9 at hN9; change degN N9 x = degN N8 x + 1 at hd9x; change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
      have hi1 : degN N1 y1 = degN N0 y1 + 1 ∧ degN N1 s1 = degN N0 s1 + 1 := degN_addEdge_inc N0 j0 he1
      have hi2 : degN N2 x = degN N1 x + 1 ∧ degN N2 sx = degN N1 sx + 1 := degN_addEdge_inc N1 j0 he2
      have hi3 : degN N3 y1 = degN N2 y1 + 1 ∧ degN N3 z1 = degN N2 z1 + 1 := degN_addEdge_inc N2 c1 he3
      have hi4 : degN N4 z1 = degN N3 z1 + 1 ∧ degN N4 z2 = degN N3 z2 + 1 := degN_addEdge_inc N3 c2 he4
      have hi5 : degN N5 x = degN N4 x + 1 ∧ degN N5 z1 = degN N4 z1 + 1 := degN_addEdge_inc N4 c3 he5
      have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 z2 = degN N5 z2 + 1 := degN_addEdge_inc N5 c4 he6
      have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
          degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v := fun v =>
        ⟨degN_addEdge_ge N1 j0 x sx v, degN_addEdge_ge N2 c1 y1 z1 v, degN_addEdge_ge N3 c2 z1 z2 v,
         degN_addEdge_ge N4 c3 x z1 v, degN_addEdge_ge N5 c4 x z2 v⟩
      refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hle x; have := hd7_le x; have := hd8_le x; omega) fun y hyd => ?_
      have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
      have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
      simp only [mem_insert, mem_singleton] at hyR
      rcases hyR with hy | hy | hy <;> rw [hy]
      · have := hle y1; have := hd8_le y1; have := hd9_le y1; omega
      · have := hle z1; have := hd7_le z1; have := hd8_le z1; have := hd9_le z1; omega
      · have := hle z2; have := hd7_le z2; have := hd9_le z2; omega
    · -- Case 3b+3d unified: y1 ∉ B ∧ z2 ∉ B (z1 may or may not be in B)!
      -- Match {z2, s2}, {y1, s1}, {x, sx} in j0; add {y1,z1},{z1,z2},{x,z1},{x,z2}; y1 (5_3_1, M=0), x (6_3_1, M<=1)!
      have hj0_fy1 : j0 ∈ freeC c y1 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hy1B⟩
      have hz2_S0 : 2 ≤ (pNbr T z2 ∩ S0).card := by
        have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z2; have h2 := card_pNbr hT z2
        have h3 : ((W \ B) ∩ pNbr T z2).card ≤ 2 := by
          have hsub : (W \ B) ∩ pNbr T z2 ⊆ {x, z1} := fun u hu => by
            have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
            simp only [W, mem_insert, mem_singleton] at huW
            rcases huW with rfl | rfl | rfl | rfl; simp; exact absurd hup hy1z2_np; simp; exact absurd rfl (mem_filter.mp hup).2.1
          exact (card_le_card hsub).trans card_le_two
        change (pNbr T z2).card ≤ (pNbr T z2 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z2).card at h1; omega
      have hy1_S0 : 3 ≤ (pNbr T y1 ∩ S0).card := by
        have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) y1; have h2 := card_pNbr hT y1
        have h3 : ((W \ B) ∩ pNbr T y1).card ≤ 1 := by
          have hsub : (W \ B) ∩ pNbr T y1 ⊆ {z1} := fun u hu => by
            have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
            simp only [W, mem_insert, mem_singleton] at huW
            rcases huW with rfl | rfl | rfl | rfl; exact absurd hup hx1_np; exact absurd rfl (mem_filter.mp hup).2.1; simp; exact absurd hup hz2y1_np
          exact (card_le_card hsub).trans (by simp)
        change (pNbr T y1).card ≤ (pNbr T y1 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T y1).card at h1; omega
      have hx_S0 : 4 ≤ (pNbr T x ∩ S0).card := by
        have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) x; have h2 := card_pNbr hT x
        have h3 : ((W \ B) ∩ pNbr T x).card ≤ 2 := by
          have hsub : (W \ B) ∩ pNbr T x ⊆ {z1, z2} := fun u hu => by
            have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
            simp only [W, mem_insert, mem_singleton] at huW
            rcases huW with rfl | rfl | rfl | rfl; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hy1x_np; simp; simp
          exact (card_le_card hsub).trans card_le_two
        change (pNbr T x).card ≤ (pNbr T x ∩ S0).card + 3 + ((W \ B) ∩ pNbr T x).card at h1; omega
      obtain ⟨s2, hs2⟩ := card_pos.mp (by omega : 0 < (pNbr T z2 ∩ S0).card)
      obtain ⟨s1, hs1⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T y1 ∩ S0) (a := s2); omega : 0 < ((pNbr T y1 ∩ S0).erase s2).card)
      have hs12 : s1 ≠ s2 := (mem_erase.mp hs1).1; have hs1_in := mem_of_mem_erase hs1
      obtain ⟨sx, hsx⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s2, s1}
        have hi : ((pNbr T x ∩ S0) ∩ {s2, s1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < ((pNbr T x ∩ S0) \ {s2, s1}).card)
      have hsx_in := (mem_sdiff.mp hsx).1
      have hsx2 : sx ≠ s2 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
      have hsx1 : sx ≠ s1 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
      have hs2_ne := hS0_ne s2 (mem_inter.mp hs2).2; have hs1_ne := hS0_ne s1 (mem_inter.mp hs1_in).2; have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
      obtain ⟨c1, hc1⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c y1 ∩ freeC c z1) (a := j0); omega : 0 < ((freeC c y1 ∩ freeC c z1).erase j0).card)
      have hc1_0 : c1 ≠ j0 := (mem_erase.mp hc1).1; have hc1_in := mem_of_mem_erase hc1
      obtain ⟨c2, hc2⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (freeC c z1 ∩ freeC c z2) {j0, c1}
        have hi : ((freeC c z1 ∩ freeC c z2) ∩ {j0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < ((freeC c z1 ∩ freeC c z2) \ {j0, c1}).card)
      have hc2_in := (mem_sdiff.mp hc2).1
      have hc2_0 : c2 ≠ j0 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
      have hc2_1 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
      obtain ⟨c3, hc3⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z1) {j0, c1, c2}
        have h3 : ({j0, c1, c2} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
        have hi : ((freeC c x ∩ freeC c z1) ∩ {j0, c1, c2}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
        omega : 0 < ((freeC c x ∩ freeC c z1) \ {j0, c1, c2}).card)
      have hc3_in := (mem_sdiff.mp hc3).1
      have hc3_0 : c3 ≠ j0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      have hc3_2 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
      obtain ⟨c4, hc4⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {j0, c2, c3}
        have h3 : ({j0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
        have hi : ((freeC c x ∩ freeC c z2) ∩ {j0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
        omega : 0 < ((freeC c x ∩ freeC c z2) \ {j0, c2, c3}).card)
      have hc4_in := (mem_sdiff.mp hc4).1
      have hc4_0 : c4 ≠ j0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
      have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
      have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
      let N0 : Col7 → Spc := fun _ => ∅
      have he1 : ({z2, s2} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
      let N1 := addEdge N0 j0 z2 s2
      have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hs2_ne.2.2.2.symm (mem_inter.mp hs2).1
        (mem_uncV_of_singleton hcl hz2B) (mem_sdiff.mp (mem_inter.mp hs2).2).1 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
      have he2 : ({y1, s1} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hs1_ne.2.2.2, hs12⟩ (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 j0 y1 s1
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hs1_ne.2.1.symm (mem_inter.mp hs1_in).1
        (mem_uncV_of_singleton hcl hy1B) (mem_sdiff.mp (mem_inter.mp hs1_in).2).1
        (not_mem_usedV_addEdge (fun _ => ⟨hy1z2, hs2_ne.2.1.symm⟩) (not_mem_usedV_empty _ _))
        (not_mem_usedV_addEdge (fun _ => ⟨hs1_ne.2.2.2, hs12⟩) (not_mem_usedV_empty _ _)) he2
      have he3 : ({x, sx} : Blk) ∉ usedEdges N2 :=
        not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.1, hsx1⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsx2⟩ (not_mem_usedEdges_empty _))
      let N3 := addEdge N2 j0 x sx
      have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hsx_ne.1.symm (mem_inter.mp hsx_in).1
        (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
        (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hs1_ne.1.symm⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1.symm, hs2_ne.1.symm⟩) (not_mem_usedV_empty _ _)))
        (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.1, hsx1⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsx2⟩) (not_mem_usedV_empty _ _))) he3
      have hN3_ne0 : ∀ i : Col7, i ≠ j0 → usedV N3 i = ∅ := fun i hi0 => by
        rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
      have hnot_N3_W : ∀ u v : Pt, u ∈ W → v ∈ W → ({u, v} : Blk) ∉ usedEdges N3 := fun u v hu hv =>
        not_mem_usedEdges_addEdge (fun h => by
          have : sx ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hu
          · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hv)
          (not_mem_usedEdges_addEdge (fun h => by
            have : s1 ∈ ({u, v} : Blk) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
            · exact (mem_sdiff.mp (mem_inter.mp hs1_in).2).2 hu
            · exact (mem_sdiff.mp (mem_inter.mp hs1_in).2).2 hv)
            (not_mem_usedEdges_addEdge (fun h => by
              have : s2 ∈ ({u, v} : Blk) := h ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
              · exact (mem_sdiff.mp (mem_inter.mp hs2).2).2 hu
              · exact (mem_sdiff.mp (mem_inter.mp hs2).2).2 hv) (not_mem_usedEdges_empty _)))
      have he4 : ({y1, z1} : Blk) ∉ usedEdges N3 := hnot_N3_W y1 z1 (by simp [W]) (by simp [W])
      let N4 := addEdge N3 c1 y1 z1
      have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hy1z1 hz1y1
        (mem_filter.mp (mem_inter.mp hc1_in).1).2 (mem_filter.mp (mem_inter.mp hc1_in).2).2
        (by rw [hN3_ne0 c1 hc1_0]; simp) (by rw [hN3_ne0 c1 hc1_0]; simp) he4
      have he5 : ({z1, z2} : Blk) ∉ usedEdges N4 :=
        not_mem_usedEdges_addEdge_of_not_mem ⟨hy1z2.symm, hz12.symm⟩ (hnot_N3_W z1 z2 (by simp [W]) (by simp [W]))
      let N5 := addEdge N4 c2 z1 z2
      have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hz12 hz2z1
        (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
        (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN3_ne0 c2 hc2_0]; simp))
        (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN3_ne0 c2 hc2_0]; simp)) he5
      have he6 : ({x, z1} : Blk) ∉ usedEdges N5 :=
        not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N3_W x z1 (by simp [W]) (by simp [W])))
      let N6 := addEdge N5 c3 x z1
      have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hz1_m.1.symm hz1x
        (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
        (not_mem_usedV_addEdge (fun h => absurd h hc3_2) (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN3_ne0 c3 hc3_0]; simp)))
        (not_mem_usedV_addEdge (fun h => absurd h hc3_2) (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN3_ne0 c3 hc3_0]; simp))) he6
      have he7 : ({x, z2} : Blk) ∉ usedEdges N6 :=
        not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N3_W x z2 (by simp [W]) (by simp [W]))))
      let N7 := addEdge N6 c4 x z2
      have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hz2_m.1.symm hz2x
        (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
        (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
          (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN3_ne0 c4 hc4_0]; simp))))
        (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
          (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN3_ne0 c4 hc4_0]; simp)))) he7
      -- Step 1: y1 (5_3_1, M = 0)
      let Fy1' := (freeC c y1) \ {j0, c1}
      have hFy1' : Fy1'.card = 3 := by
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hj0_fy1; exact (mem_inter.mp hc1_in).1),
          card_pair hc1_0.symm, hFy1]
      let Uy1' := (pNbr T y1) \ {z1, s1}
      have hUy1' : 5 ≤ Uy1'.card := by
        have := card_pNbr hT y1
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1y1; exact (mem_inter.mp hs1_in).1),
          card_pair hs1_ne.2.2.1.symm]; omega
      have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N7 i).card ≤ 1 := by
        have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N7 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hvp := (mem_sdiff.mp hvU).1
          have hvx : v ≠ x := fun h => hx1_np (h ▸ hvp)
          have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
          have hvz2 : v ≠ z2 := fun h => hz2y1_np (h ▸ hvp)
          exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
                (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN3_ne0 i hi0]; simp)))) hvu)
        rw [sum_congr rfl h0, sum_const_zero]; omega
      obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN8, hd8_1, hd8_le⟩ :=
        hall_star_5_3_1 hT hc hpair hN7 hFy1' hUy1' hMy1
          (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hy1z1, hy1z2⟩)
                  (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN3_ne0 i hi0]; simp))))⟩)
          sdiff_subset
          (fun v hv => by
            have hvp := (mem_sdiff.mp hv).1; have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
            have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
            have hvs1 : v ≠ s1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
            exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z2⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z1⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z1, hy1z2⟩
                  (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz1 hy1z1)
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvs1 hs1_ne.2.1.symm)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2, hs2_ne.2.1.symm⟩ (not_mem_usedEdges_empty _))))))))
      let N8 := addStar N7 y1 Ky1 fy1
      change Compat7 T c N8 at hN8; change degN N8 y1 = degN N7 y1 + 1 at hd8_1; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
      -- Step 2: x (6_3_1, M <= 1)
      let Fx' := (freeC c x) \ {j0, c3, c4}
      have hFx' : Fx'.card = 3 := by
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
          card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
      let Ux' := (pNbr T x) \ {z1, z2, sx}
      have hUx' : 6 ≤ Ux'.card := by
        have := card_pNbr hT x
        rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hz1x; exact hz2x; exact (mem_inter.mp hsx_in).1),
          card_insert_of_notMem (by simp [hz12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
      have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card ≤ 2 := by
        calc ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card
            ≤ ∑ i ∈ Fx', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i hi => by
              have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hsub : Ux' ∩ usedV N8 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
                obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                have hvp := (mem_sdiff.mp hvU).1
                have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
                have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
                have hnot7 : v ∉ usedV N7 i :=
                  not_mem_usedV_addEdge (fun h => absurd h hi4)
                    (not_mem_usedV_addEdge (fun h => absurd h hi3)
                      (not_mem_usedV_addEdge (fun _ => ⟨hvz1, hvz2⟩)
                        (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN3_ne0 i hi0]; simp))))
                rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
                · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h7; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h7 hnot7
                · exact absurd hvu hnot7
              exact (card_le_card hsub).trans (by split_ifs <;> simp)
          _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
          _ ≤ 2 := by omega
      obtain ⟨Kx, fx, _, _, _, _, hN9, hd9x, hd9_le⟩ :=
        hall_star_6_3_1 hT hc hpair hN8 hFx' hUx' hMx
          (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
            have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hnot7x : x ∉ usedV N7 i :=
              not_mem_usedV_addEdge (fun h => absurd h hi4)
                (not_mem_usedV_addEdge (fun h => absurd h hi3)
                  (not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1.symm, hz2_m.1.symm⟩)
                    (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN3_ne0 i hi0]; simp))))
            rw [usedV_addStar]; split_ifs with hiK
            · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ (mem_sdiff.mp (hfy1U i hiK).1).1), hnot7x⟩
            · exact hnot7x⟩)
          sdiff_subset
          (fun v hv he => by
            obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N7 y1 Ky1 fy1 j at hj
            have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
            have hvn : v ≠ z1 ∧ v ≠ z2 ∧ v ≠ sx := by
              have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
            have hnot7 : ({x, v} : Blk) ∉ usedEdges N7 :=
              not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hz2_m.1.symm)
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hz1_m.1.symm)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hz2_m.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hs1_ne.1.symm⟩
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩ (not_mem_usedEdges_empty _)))))))
            rw [addStar] at hj; split_ifs at hj with hjK
            · rcases mem_insert.mp hj with heq | h7
              · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
                simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ (mem_sdiff.mp (hfy1U j hjK).1).1)
              · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
            · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
      let N9 := addStar N8 x Kx fx
      change Compat7 T c N9 at hN9; change degN N9 x = degN N8 x + 1 at hd9x; change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
      have hi1 : degN N1 z2 = degN N0 z2 + 1 ∧ degN N1 s2 = degN N0 s2 + 1 := degN_addEdge_inc N0 j0 he1
      have hi2 : degN N2 y1 = degN N1 y1 + 1 ∧ degN N2 s1 = degN N1 s1 + 1 := degN_addEdge_inc N1 j0 he2
      have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 sx = degN N2 sx + 1 := degN_addEdge_inc N2 j0 he3
      have hi4 : degN N4 y1 = degN N3 y1 + 1 ∧ degN N4 z1 = degN N3 z1 + 1 := degN_addEdge_inc N3 c1 he4
      have hi5 : degN N5 z1 = degN N4 z1 + 1 ∧ degN N5 z2 = degN N4 z2 + 1 := degN_addEdge_inc N4 c2 he5
      have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 z1 = degN N5 z1 + 1 := degN_addEdge_inc N5 c3 he6
      have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 z2 = degN N6 z2 + 1 := degN_addEdge_inc N6 c4 he7
      have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
          degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v := fun v =>
        ⟨degN_addEdge_ge N1 j0 y1 s1 v, degN_addEdge_ge N2 j0 x sx v, degN_addEdge_ge N3 c1 y1 z1 v,
         degN_addEdge_ge N4 c2 z1 z2 v, degN_addEdge_ge N5 c3 x z1 v, degN_addEdge_ge N6 c4 x z2 v⟩
      refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hle x; have := hd8_le x; omega) fun y hyd => ?_
      have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
      have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
      simp only [mem_insert, mem_singleton] at hyR
      rcases hyR with hy | hy | hy <;> rw [hy]
      · have := hle y1; have := hd9_le y1; omega
      · have := hle z1; have := hd8_le z1; have := hd9_le z1; omega
      · have := hle z2; have := hd8_le z2; have := hd9_le z2; omega

/-- Subcase 4 (`z1 ∈ pNbr T y1, z2 ∉ pNbr T y1, z2 ∉ pNbr T z1`) given singleton `B` disjoint from `W = {x, y1, z1, z2}`. -/
private lemma solve_13_12_sub4_of_sing {T : Spc} (hT : Packing T) {x y1 z1 z2 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, z1, z2})
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hz12 : z1 ≠ z2)
    (hy1x_np : y1 ∉ pNbr T x) (hz1x : z1 ∈ pNbr T x) (hz2x : z2 ∈ pNbr T x)
    (hz1y1 : z1 ∈ pNbr T y1) (hz2y1_np : z2 ∉ pNbr T y1) (hz2z1_np : z2 ∉ pNbr T z1)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {j0 : Col7} {B : Blk} (hBT : B ∈ T) (hcl : colClass c j0 = {B})
    (hxnB : x ∉ B) (hy1nB : y1 ∉ B) (hz1nB : z1 ∉ B) (hz2nB : z2 ∉ B) :
    SaturatedRecovery T := by
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz1_m : z1 ≠ x ∧ d T z1 = 2 := (mem_filter.mp (show z1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz2_m : z2 ≠ x ∧ d T z2 = 2 := (mem_filter.mp (show z2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFy1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hFz1 : (freeC c z1).card = 5 := by have := card_freeC hc z1; omega
  have hFz2 : (freeC c z2).card = 5 := by have := card_freeC hc z2; omega
  have hB3 : B.card = 3 := Packing.size hT B hBT
  let W : Blk := {x, y1, z1, z2}
  let S0 : Blk := uncV c j0 \ W
  have hS0_ne : ∀ s ∈ S0, s ≠ x ∧ s ≠ y1 ∧ s ≠ z1 ∧ s ≠ z2 := fun s hs => by
    have h := (mem_sdiff.mp hs).2; simp only [W, mem_insert, mem_singleton] at h; push Not at h; exact h
  have hc_1z1 : 3 ≤ (freeC c y1 ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c y1) (B := freeC c z1); omega
  have hc_xz1 : 4 ≤ (freeC c x ∩ freeC c z1).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z1); omega
  have hc_xz2 : 4 ≤ (freeC c x ∩ freeC c z2).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z2); omega
  have hx1_np : x ∉ pNbr T y1 := fun h => hy1x_np (pNbr_symm h)
  have hy1z2_np : y1 ∉ pNbr T z2 := fun h => hz2y1_np (pNbr_symm h)
  have hz1z2_np : z1 ∉ pNbr T z2 := fun h => hz2z1_np (pNbr_symm h)
  have hj0_fx : j0 ∈ freeC c x := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hxnB⟩
  have hj0_fy1 : j0 ∈ freeC c y1 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hy1nB⟩
  have hj0_fz2 : j0 ∈ freeC c z2 := mem_filter.mpr ⟨mem_univ _, mem_uncV_of_singleton hcl hz2nB⟩
  -- S0 bounds: z1 >= 2, z2 >= 3, y1 >= 3, x >= 4 -> greedy match all 4 in j0!
  have hz1_S0 : 2 ≤ (pNbr T z1 ∩ S0).card := by
    have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z1; have h2 := card_pNbr hT z1
    have h3 : ((W \ B) ∩ pNbr T z1).card ≤ 2 := by
      have hsub : (W \ B) ∩ pNbr T z1 ⊆ {x, y1} := fun u hu => by
        have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
        simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl | rfl; simp; simp; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hz2z1_np
      exact (card_le_card hsub).trans card_le_two
    change (pNbr T z1).card ≤ (pNbr T z1 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z1).card at h1; omega
  have hz2_S0 : 3 ≤ (pNbr T z2 ∩ S0).card := by
    have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) z2; have h2 := card_pNbr hT z2
    have h3 : ((W \ B) ∩ pNbr T z2).card ≤ 1 := by
      have hsub : (W \ B) ∩ pNbr T z2 ⊆ {x} := fun u hu => by
        have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
        simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl | rfl; simp; exact absurd hup hy1z2_np; exact absurd hup hz1z2_np; exact absurd rfl (mem_filter.mp hup).2.1
      exact (card_le_card hsub).trans (by simp)
    change (pNbr T z2).card ≤ (pNbr T z2 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T z2).card at h1; omega
  have hy1_S0 : 3 ≤ (pNbr T y1 ∩ S0).card := by
    have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) y1; have h2 := card_pNbr hT y1
    have h3 : ((W \ B) ∩ pNbr T y1).card ≤ 1 := by
      have hsub : (W \ B) ∩ pNbr T y1 ⊆ {z1} := fun u hu => by
        have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
        simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl | rfl; exact absurd hup hx1_np; exact absurd rfl (mem_filter.mp hup).2.1; simp; exact absurd hup hz2y1_np
      exact (card_le_card hsub).trans (by simp)
    change (pNbr T y1).card ≤ (pNbr T y1 ∩ S0).card + 3 + ((W \ B) ∩ pNbr T y1).card at h1; omega
  have hx_S0 : 4 ≤ (pNbr T x ∩ S0).card := by
    have h1 := card_pNbr_inter_S0_ge hB3 hcl (W := W) x; have h2 := card_pNbr hT x
    have h3 : ((W \ B) ∩ pNbr T x).card ≤ 2 := by
      have hsub : (W \ B) ∩ pNbr T x ⊆ {z1, z2} := fun u hu => by
        have huW := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hup := (mem_inter.mp hu).2
        simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl | rfl; exact absurd rfl (mem_filter.mp hup).2.1; exact absurd hup hy1x_np; simp; simp
      exact (card_le_card hsub).trans card_le_two
    change (pNbr T x).card ≤ (pNbr T x ∩ S0).card + 3 + ((W \ B) ∩ pNbr T x).card at h1; omega
  obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T z1 ∩ S0).card)
  obtain ⟨s2, hs2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T z2 ∩ S0) (a := s1); omega : 0 < ((pNbr T z2 ∩ S0).erase s1).card)
  have hs21 : s2 ≠ s1 := (mem_erase.mp hs2).1; have hs2_in := mem_of_mem_erase hs2
  obtain ⟨sy, hsy⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (pNbr T y1 ∩ S0) {s1, s2}
    have hi : ((pNbr T y1 ∩ S0) ∩ {s1, s2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((pNbr T y1 ∩ S0) \ {s1, s2}).card)
  have hsy_in := (mem_sdiff.mp hsy).1
  have hsy1 : sy ≠ s1 := fun h => (mem_sdiff.mp hsy).2 (by simp [h])
  have hsy2 : sy ≠ s2 := fun h => (mem_sdiff.mp hsy).2 (by simp [h])
  obtain ⟨sx, hsx⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s1, s2, sy}
    have h3 : ({s1, s2, sy} : Blk).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have hi : ((pNbr T x ∩ S0) ∩ {s1, s2, sy}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
    omega : 0 < ((pNbr T x ∩ S0) \ {s1, s2, sy}).card)
  have hsx_in := (mem_sdiff.mp hsx).1
  have hsx1 : sx ≠ s1 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
  have hsx2 : sx ≠ s2 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
  have hsxy : sx ≠ sy := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
  have hs1_ne := hS0_ne s1 (mem_inter.mp hs1).2; have hs2_ne := hS0_ne s2 (mem_inter.mp hs2_in).2
  have hsy_ne := hS0_ne sy (mem_inter.mp hsy_in).2; have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
  obtain ⟨c1, hc1⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c y1 ∩ freeC c z1) (a := j0); omega : 0 < ((freeC c y1 ∩ freeC c z1).erase j0).card)
  have hc1_0 : c1 ≠ j0 := (mem_erase.mp hc1).1; have hc1_in := mem_of_mem_erase hc1
  obtain ⟨c3, hc3⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z1) {j0, c1}
    have hi : ((freeC c x ∩ freeC c z1) ∩ {j0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c z1) \ {j0, c1}).card)
  have hc3_in := (mem_sdiff.mp hc3).1
  have hc3_0 : c3 ≠ j0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
  have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
  obtain ⟨c4, hc4⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z2) {j0, c3}
    have hi : ((freeC c x ∩ freeC c z2) ∩ {j0, c3}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c z2) \ {j0, c3}).card)
  have hc4_in := (mem_sdiff.mp hc4).1
  have hc4_0 : c4 ≠ j0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
  let N0 : Col7 → Spc := fun _ => ∅
  have he1 : ({z1, s1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
  let N1 := addEdge N0 j0 z1 s1
  have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hs1_ne.2.2.1.symm (mem_inter.mp hs1).1
    (mem_uncV_of_singleton hcl hz1nB) (mem_sdiff.mp (mem_inter.mp hs1).2).1 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
  have he2 : ({z2, s2} : Blk) ∉ usedEdges N1 := not_mem_usedEdges_addEdge_of_not_mem ⟨hs2_ne.2.2.1, hs21⟩ (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 j0 z2 s2
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hs2_ne.2.2.2.symm (mem_inter.mp hs2_in).1
    (mem_uncV_of_singleton hcl hz2nB) (mem_sdiff.mp (mem_inter.mp hs2_in).2).1
    (not_mem_usedV_addEdge (fun _ => ⟨hz12.symm, hs1_ne.2.2.2.symm⟩) (not_mem_usedV_empty _ _))
    (not_mem_usedV_addEdge (fun _ => ⟨hs2_ne.2.2.1, hs21⟩) (not_mem_usedV_empty _ _)) he2
  have he3 : ({y1, sy} : Blk) ∉ usedEdges N2 :=
    not_mem_usedEdges_addEdge_of_not_mem ⟨hsy_ne.2.2.2, hsy2⟩
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hsy_ne.2.2.1, hsy1⟩ (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 j0 y1 sy
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hsy_ne.2.1.symm (mem_inter.mp hsy_in).1
    (mem_uncV_of_singleton hcl hy1nB) (mem_sdiff.mp (mem_inter.mp hsy_in).2).1
    (not_mem_usedV_addEdge (fun _ => ⟨hy1z2, hs2_ne.2.1.symm⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1z1, hs1_ne.2.1.symm⟩) (not_mem_usedV_empty _ _)))
    (not_mem_usedV_addEdge (fun _ => ⟨hsy_ne.2.2.2, hsy2⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hsy_ne.2.2.1, hsy1⟩) (not_mem_usedV_empty _ _))) he3
  have he4 : ({x, sx} : Blk) ∉ usedEdges N3 :=
    not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.1, hsxy⟩
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsx2⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.1, hsx1⟩ (not_mem_usedEdges_empty _)))
  let N4 := addEdge N3 j0 x sx
  have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hsx_ne.1.symm (mem_inter.mp hsx_in).1
    (mem_uncV_of_singleton hcl hxnB) (mem_sdiff.mp (mem_inter.mp hsx_in).2).1
    (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hsy_ne.1.symm⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1.symm, hs2_ne.1.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hz1_m.1.symm, hs1_ne.1.symm⟩) (not_mem_usedV_empty _ _))))
    (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.1, hsxy⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsx2⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.1, hsx1⟩) (not_mem_usedV_empty _ _)))) he4
  have hN4_ne0 : ∀ i : Col7, i ≠ j0 → usedV N4 i = ∅ := fun i hi0 => by
    rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
  have hnot_N4_W : ∀ u v : Pt, u ∈ W → v ∈ W → ({u, v} : Blk) ∉ usedEdges N4 := fun u v hu hv =>
    not_mem_usedEdges_addEdge (fun h => by
      have : sx ∈ ({u, v} : Blk) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
      · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hu
      · exact (mem_sdiff.mp (mem_inter.mp hsx_in).2).2 hv)
      (not_mem_usedEdges_addEdge (fun h => by
        have : sy ∈ ({u, v} : Blk) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
        · exact (mem_sdiff.mp (mem_inter.mp hsy_in).2).2 hu
        · exact (mem_sdiff.mp (mem_inter.mp hsy_in).2).2 hv)
        (not_mem_usedEdges_addEdge (fun h => by
          have : s2 ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hs2_in).2).2 hu
          · exact (mem_sdiff.mp (mem_inter.mp hs2_in).2).2 hv)
          (not_mem_usedEdges_addEdge (fun h => by
            have : s1 ∈ ({u, v} : Blk) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl
            · exact (mem_sdiff.mp (mem_inter.mp hs1).2).2 hu
            · exact (mem_sdiff.mp (mem_inter.mp hs1).2).2 hv) (not_mem_usedEdges_empty _))))
  have he5 : ({y1, z1} : Blk) ∉ usedEdges N4 := hnot_N4_W y1 z1 (by simp [W]) (by simp [W])
  let N5 := addEdge N4 c1 y1 z1
  have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hy1z1 hz1y1
    (mem_filter.mp (mem_inter.mp hc1_in).1).2 (mem_filter.mp (mem_inter.mp hc1_in).2).2
    (by rw [hN4_ne0 c1 hc1_0]; simp) (by rw [hN4_ne0 c1 hc1_0]; simp) he5
  have he6 : ({x, z1} : Blk) ∉ usedEdges N5 :=
    not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N4_W x z1 (by simp [W]) (by simp [W]))
  let N6 := addEdge N5 c3 x z1
  have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hz1_m.1.symm hz1x
    (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp))
    (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp)) he6
  have he7 : ({x, z2} : Blk) ∉ usedEdges N6 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hz2_m.1.symm hz12.symm hz1_m.1.symm)
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩ (hnot_N4_W x z2 (by simp [W]) (by simp [W])))
  let N7 := addEdge N6 c4 x z2
  have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hz2_m.1.symm hz2x
    (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp)))
    (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp))) he7
  -- Step 1: y1 (5_3_1, M = 0)
  let Fy1' := (freeC c y1) \ {j0, c1}
  have hFy1' : Fy1'.card = 3 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hj0_fy1; exact (mem_inter.mp hc1_in).1),
      card_pair hc1_0.symm, hFy1]
  let Uy1' := (pNbr T y1) \ {z1, sy}
  have hUy1' : 5 ≤ Uy1'.card := by
    have := card_pNbr hT y1
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hz1y1; exact (mem_inter.mp hsy_in).1),
      card_pair hsy_ne.2.2.1.symm]; omega
  have hMy1 : ∑ i ∈ Fy1', (Uy1' ∩ usedV N7 i).card ≤ 1 := by
    have h0 : ∀ i ∈ Fy1', (Uy1' ∩ usedV N7 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
      have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
      have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
      have hvp := (mem_sdiff.mp hvU).1
      have hvx : v ≠ x := fun h => hx1_np (h ▸ hvp)
      have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
      have hvz2 : v ≠ z2 := fun h => hz2y1_np (h ▸ hvp)
      exact not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz2⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
          (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN4_ne0 i hi0]; simp))) hvu)
    rw [sum_congr rfl h0, sum_const_zero]; omega
  obtain ⟨Ky1, fy1, _, hKy1, hfy1U, _, hN8, hd8_1, hd8_le⟩ :=
    hall_star_5_3_1 hT hc hpair hN7 hFy1' hUy1' hMy1
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z2⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, hy1z1⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN4_ne0 i hi0]; simp)))⟩)
      sdiff_subset
      (fun v hv => by
        have hvp := (mem_sdiff.mp hv).1; have hv1 : v ≠ y1 := (mem_filter.mp hvp).2.1
        have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
        have hvsy : v ≠ sy := fun h => (mem_sdiff.mp hv).2 (by simp [h])
        exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z2⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hy1z1⟩
            (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvz1 hy1z1)
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, hsx_ne.2.1.symm⟩
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hv1.symm hvsy hsy_ne.2.1.symm)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2, hs2_ne.2.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z1, hs1_ne.2.1.symm⟩ (not_mem_usedEdges_empty _))))))))
  let N8 := addStar N7 y1 Ky1 fy1
  change Compat7 T c N8 at hN8; change degN N8 y1 = degN N7 y1 + 1 at hd8_1; change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
  -- Step 2: z2 (5_3_1, M <= 1)
  let Fz2' := (freeC c z2) \ {j0, c4}
  have hFz2' : Fz2'.card = 3 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hj0_fz2; exact (mem_inter.mp hc4_in).2),
      card_pair hc4_0.symm, hFz2]
  let Uz2' := (pNbr T z2) \ {x, s2}
  have hUz2' : 5 ≤ Uz2'.card := by
    have := card_pNbr hT z2
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hz2x; exact (mem_inter.mp hs2_in).1),
      card_pair hs2_ne.1.symm]; omega
  have hMz2 : ∑ i ∈ Fz2', (Uz2' ∩ usedV N8 i).card ≤ 1 := by
    calc ∑ i ∈ Fz2', (Uz2' ∩ usedV N8 i).card
        ≤ ∑ i ∈ Fz2', (if i ∈ Ky1 then 1 else 0) := sum_le_sum fun i hi => by
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hsub : Uz2' ∩ usedV N8 i ⊆ if i ∈ Ky1 then {fy1 i} else ∅ := fun v hv => by
            obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
            have hvp := (mem_sdiff.mp hvU).1
            have hvx : v ≠ x := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            have hv1 : v ≠ y1 := fun h => hy1z2_np (h ▸ hvp)
            have hvz1 : v ≠ z1 := fun h => hz1z2_np (h ▸ hvp)
            have hnot7 : v ∉ usedV N7 i :=
              not_mem_usedV_addEdge (fun h => absurd h hi4)
                (not_mem_usedV_addEdge (fun _ => ⟨hvx, hvz1⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN4_ne0 i hi0]; simp)))
            rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
            · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h7; exact absurd rfl hv1; exact mem_singleton.mpr rfl; exact absurd h7 hnot7
            · exact absurd hvu hnot7
          exact (card_le_card hsub).trans (by split_ifs <;> simp)
      _ ≤ Ky1.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
      _ = 1 := hKy1
  obtain ⟨Kz2, fz2, _, hKz2, hfz2U, _, hN9, hd9_z2, hd9_le⟩ :=
    hall_star_5_3_1 hT hc hpair hN8 hFz2' hUz2' hMz2
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hnot7 : z2 ∉ usedV N7 i :=
          not_mem_usedV_addEdge (fun h => absurd h hi4)
            (not_mem_usedV_addEdge (fun _ => ⟨hz2_m.1, hz12.symm⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1z2.symm, hz12.symm⟩) (by rw [hN4_ne0 i hi0]; simp)))
        rw [usedV_addStar]; split_ifs with hiK
        · simp only [mem_insert, not_or]; exact ⟨hy1z2.symm, fun h => hz2y1_np (h ▸ (mem_sdiff.mp (hfy1U i hiK).1).1), hnot7⟩
        · exact hnot7⟩)
      sdiff_subset
      (fun v hv he => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({z2, v} : Blk) ∈ addStar N7 y1 Ky1 fy1 j at hj
        have hvp := (mem_sdiff.mp hv).1; have hvz2 : v ≠ z2 := (mem_filter.mp hvp).2.1
        have hvx : v ≠ x := fun h => (mem_sdiff.mp hv).2 (by simp [h])
        have hvs2 : v ≠ s2 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
        have hnot7 : ({z2, v} : Blk) ∉ usedEdges N7 :=
          not_mem_usedEdges_addEdge (fun h => hvx (by
              have : x ∈ ({z2, v} : Blk) := h ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact absurd h'.symm hz2_m.1; exact h'.symm))
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1, hz12.symm⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2.symm, hz12.symm⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1, hsx_ne.2.2.2.symm⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1z2.symm, hsy_ne.2.2.2.symm⟩
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hvz2.symm hvs2 hs2_ne.2.2.2.symm)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz12.symm, hs1_ne.2.2.2.symm⟩ (not_mem_usedEdges_empty _)))))))
        rw [addStar] at hj; split_ifs at hj with hjK
        · rcases mem_insert.mp hj with heq | h7
          · have : z2 ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1z2 h.symm; exact hz2y1_np (h ▸ (mem_sdiff.mp (hfy1U j hjK).1).1)
          · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
        · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
  let N9 := addStar N8 z2 Kz2 fz2
  change Compat7 T c N9 at hN9; change degN N9 z2 = degN N8 z2 + 1 at hd9_z2; change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
  -- Step 3: x (6_3_1, M <= 2)
  let Fx' := (freeC c x) \ {j0, c3, c4}
  have hFx' : Fx'.card = 3 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hj0_fx; exact (mem_inter.mp hc3_in).1; exact (mem_inter.mp hc4_in).1),
      card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
  let Ux' := (pNbr T x) \ {z1, z2, sx}
  have hUx' : 6 ≤ Ux'.card := by
    have := card_pNbr hT x
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hz1x; exact hz2x; exact (mem_inter.mp hsx_in).1),
      card_insert_of_notMem (by simp [hz12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm]; omega
  have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N9 i).card ≤ 2 := by
    calc ∑ i ∈ Fx', (Ux' ∩ usedV N9 i).card
        ≤ ∑ i ∈ Fx', ((if i ∈ Ky1 then 1 else 0) + (if i ∈ Kz2 then 1 else 0)) := sum_le_sum fun i hi => by
          have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hsub : Ux' ∩ usedV N9 i ⊆ (if i ∈ Ky1 then {fy1 i} else ∅) ∪ (if i ∈ Kz2 then {fz2 i} else ∅) := fun v hv => by
            obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
            have hvp := (mem_sdiff.mp hvU).1
            have hv1 : v ≠ y1 := fun h => hy1x_np (h ▸ hvp)
            have hvz1 : v ≠ z1 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            have hvz2 : v ≠ z2 := fun h => (mem_sdiff.mp hvU).2 (by simp [h])
            have hnot7 : v ∉ usedV N7 i :=
              not_mem_usedV_addEdge (fun h => absurd h hi4)
                (not_mem_usedV_addEdge (fun h => absurd h hi3)
                  (not_mem_usedV_addEdge (fun _ => ⟨hv1, hvz1⟩) (by rw [hN4_ne0 i hi0]; simp)))
            rw [usedV_addStar] at hvu; by_cases hiZ : i ∈ Kz2
            · rw [if_pos hiZ] at hvu; simp only [mem_insert] at hvu
              rcases hvu with rfl | rfl | h8
              · exact absurd rfl hvz2
              · exact mem_union.mpr (Or.inr (by rw [if_pos hiZ]; exact mem_singleton.mpr rfl))
              · rw [usedV_addStar] at h8; split_ifs at h8 with hiY
                · simp only [mem_insert] at h8; rcases h8 with rfl | rfl | h7; exact absurd rfl hv1
                  exact mem_union.mpr (Or.inl (by rw [if_pos hiY]; exact mem_singleton.mpr rfl)); exact absurd h7 hnot7
                · exact absurd h8 hnot7
            · rw [if_neg hiZ] at hvu; rw [usedV_addStar] at hvu; split_ifs at hvu with hiY
              · simp only [mem_insert] at hvu; rcases hvu with rfl | rfl | h7; exact absurd rfl hv1
                exact mem_union.mpr (Or.inl (by rw [if_pos hiY]; exact mem_singleton.mpr rfl)); exact absurd h7 hnot7
              · exact absurd hvu hnot7
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)))
      _ = (∑ i ∈ Fx', if i ∈ Ky1 then 1 else 0) + (∑ i ∈ Fx', if i ∈ Kz2 then 1 else 0) := sum_add_distrib
      _ ≤ Ky1.card + Kz2.card := by
          rw [sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
          exact Nat.add_le_add (card_le_card fun z hz => (mem_filter.mp hz).2) (card_le_card fun z hz => (mem_filter.mp hz).2)
      _ = 2 := by omega
  obtain ⟨Kx, fx, _, _, _, _, hN10, hd10x, hd10_le⟩ :=
    hall_star_6_3_1 hT hc hpair hN9 hFx' hUx' hMx
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hi0 : i ≠ j0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hnot7x : x ∉ usedV N7 i :=
          not_mem_usedV_addEdge (fun h => absurd h hi4)
            (not_mem_usedV_addEdge (fun h => absurd h hi3)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hz1_m.1.symm⟩) (by rw [hN4_ne0 i hi0]; simp)))
        have hnot8x : x ∉ usedV N8 i := by
          rw [usedV_addStar]; split_ifs with hiY
          · simp only [mem_insert, not_or]; exact ⟨hy1_m.1.symm, fun h => hx1_np (h ▸ (mem_sdiff.mp (hfy1U i hiY).1).1), hnot7x⟩
          · exact hnot7x
        rw [usedV_addStar]; split_ifs with hiZ
        · simp only [mem_insert, not_or]; exact ⟨hz2_m.1.symm, fun h => (mem_sdiff.mp (hfz2U i hiZ).1).2 (by simp [h]), hnot8x⟩
        · exact hnot8x⟩)
      sdiff_subset
      (fun v hv he => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp he; change ({x, v} : Blk) ∈ addStar N8 z2 Kz2 fz2 j at hj
        have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
        have hvn : v ≠ z1 ∧ v ≠ z2 ∧ v ≠ sx := by
          have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
        have hnot7 : ({x, v} : Blk) ∉ usedEdges N7 :=
          not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hz2_m.1.symm)
            (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hz1_m.1.symm)
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hz1_m.1.symm⟩
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hsy_ne.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz2_m.1.symm, hs2_ne.1.symm⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hz1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _)))))))
        have hnot8 : ({x, v} : Blk) ∉ N8 j := fun h8 => by
          change ({x, v} : Blk) ∈ addStar N7 y1 Ky1 fy1 j at h8
          rw [addStar] at h8; split_ifs at h8 with hjY
          · rcases mem_insert.mp h8 with heq | h7
            · have : x ∈ ({y1, fy1 j} : Blk) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hy1_m.1 h.symm; exact hx1_np (h ▸ (mem_sdiff.mp (hfy1U j hjY).1).1)
            · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
          · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h8⟩)
        rw [addStar] at hj; split_ifs at hj with hjZ
        · rcases mem_insert.mp hj with heq | h8
          · have : x ∈ ({z2, fz2 j} : Blk) := heq ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hz2_m.1 h.symm; exact (mem_sdiff.mp (hfz2U j hjZ).1).2 (by simp [h])
          · exact hnot8 h8
        · exact hnot8 hj)
  let N10 := addStar N9 x Kx fx
  change Compat7 T c N10 at hN10; change degN N10 x = degN N9 x + 1 at hd10x; change ∀ w, degN N9 w ≤ degN N10 w at hd10_le
  have hi1 : degN N1 z1 = degN N0 z1 + 1 ∧ degN N1 s1 = degN N0 s1 + 1 := degN_addEdge_inc N0 j0 he1
  have hi2 : degN N2 z2 = degN N1 z2 + 1 ∧ degN N2 s2 = degN N1 s2 + 1 := degN_addEdge_inc N1 j0 he2
  have hi3 : degN N3 y1 = degN N2 y1 + 1 ∧ degN N3 sy = degN N2 sy + 1 := degN_addEdge_inc N2 j0 he3
  have hi4 : degN N4 x = degN N3 x + 1 ∧ degN N4 sx = degN N3 sx + 1 := degN_addEdge_inc N3 j0 he4
  have hi5 : degN N5 y1 = degN N4 y1 + 1 ∧ degN N5 z1 = degN N4 z1 + 1 := degN_addEdge_inc N4 c1 he5
  have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 z1 = degN N5 z1 + 1 := degN_addEdge_inc N5 c3 he6
  have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 z2 = degN N6 z2 + 1 := degN_addEdge_inc N6 c4 he7
  have hle : ∀ v, degN N1 v ≤ degN N2 v ∧ degN N2 v ≤ degN N3 v ∧ degN N3 v ≤ degN N4 v ∧
      degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v := fun v =>
    ⟨degN_addEdge_ge N1 j0 z2 s2 v, degN_addEdge_ge N2 j0 y1 sy v, degN_addEdge_ge N3 j0 x sx v,
     degN_addEdge_ge N4 c1 y1 z1 v, degN_addEdge_ge N5 c3 x z1 v, degN_addEdge_ge N6 c4 x z2 v⟩
  refine recovery_of_compat7 hT hx huniq hc hN10 (by have := hle x; have := hd8_le x; have := hd9_le x; omega) fun y hyd => ?_
  have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
  have hyR : y ∈ ({y1, z1, z2} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
  simp only [mem_insert, mem_singleton] at hyR
  rcases hyR with hy | hy | hy <;> rw [hy]
  · have := hle y1; have := hd9_le y1; have := hd10_le y1; omega
  · have := hle z1; have := hd8_le z1; have := hd9_le z1; have := hd10_le z1; omega
  · have := hle z2; have := hd8_le z2; have := hd10_le z2; omega

/-- Solves |T| = 13, |R| = 3, r2 = 2 (`y1 ∉ pNbr T x`, `z1, z2 ∈ pNbr T x`, `z1 ∈ pNbr T y1`). -/
theorem solve_13_12 {T : Spc} (hT : Packing T) {x y1 z1 z2 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x) (h13 : T.card = 13)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, z1, z2})
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hz12 : z1 ≠ z2)
    (hy1x_np : y1 ∉ pNbr T x) (hz1x : z1 ∈ pNbr T x) (hz2x : z2 ∈ pNbr T x)
    (hz1y1 : z1 ∈ pNbr T y1) :
    SaturatedRecovery T := by
  obtain ⟨c, hc, hpair0⟩ := E19M14Color.paired7_of_le14 hT (by omega) huniq
  have hpair : ∀ i : Col7, (colClass c i).card ≤ 2 := fun i => (card_colClass c i).le.trans (hpair0 i)
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz1_m : z1 ≠ x ∧ d T z1 = 2 := (mem_filter.mp (show z1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hz2_m : z2 ≠ x ∧ d T z2 = 2 := (mem_filter.mp (show z2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hdeg5 : ∀ v : Pt, d T v ≤ 5 := fun v => by have := card_pNbr hT v; omega
  let W : Blk := {x, y1, z1, z2}
  have hW_deg2 : ∀ v ∈ W, d T v ≤ 2 := fun v hv => by
    simp only [W, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hsum_W : ∑ t ∈ T, (t ∩ W).card = 7 := by
    have hdc : ∑ t ∈ T, (t ∩ W).card = ∑ v ∈ W, d T v := by
      simp only [d, card_eq_sum_ones, sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_; rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    rw [hdc, sum_insert (by simp [hy1_m.1.symm, hz1_m.1.symm, hz2_m.1.symm]),
      sum_insert (by simp [hy1z1, hy1z2]), sum_pair hz12]; omega
  -- Helper: any t ∈ T with 2 <= (t ∩ W).card has >= 6 disjoint triples in T!
  have hdisj_ge6 : ∀ t ∈ T, 2 ≤ (t ∩ W).card → 6 ≤ (T.filter fun A => Disjoint A t).card := fun t ht h2 => by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (t ∩ W).card)
    have hut : u ∈ t := (mem_inter.mp hu).1; have hvt : v ∈ t := (mem_inter.mp hv).1
    have hdu := hW_deg2 u (mem_inter.mp hu).2; have hdv := hW_deg2 v (mem_inter.mp hv).2
    have hsp1 := add_sum_erase t (fun w => d T w - 1) hut
    have hsp2 := add_sum_erase (t.erase u) (fun w => d T w - 1) (mem_erase.mpr ⟨huv.symm, hvt⟩)
    have hrest : ∑ w ∈ (t.erase u).erase v, (d T w - 1) ≤ 4 := by
      calc ∑ w ∈ (t.erase u).erase v, (d T w - 1) ≤ ∑ _w ∈ (t.erase u).erase v, 4 := sum_le_sum fun w _ => by have := hdeg5 w; omega
        _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvt⟩), card_erase_of_mem hut, Packing.size hT t ht]
    have hge := card_disj_ge hT ht
    omega
  -- Helper: 1 swap gives singleton B with (B ∩ W).card ≤ 1 and x ∉ B!
  have get_W1 : ∃ (c' : ↑T → Col7) (j0 : Col7) (B : Blk),
      (∀ X Y : ↑T, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c' X ≠ c' Y) ∧
      (∀ i : Col7, (colClass c' i).card ≤ 2) ∧
      B ∈ T ∧ colClass c' j0 = {B} ∧ x ∉ B ∧ (B ∩ W).card ≤ 1 := by
    obtain ⟨c0, t0, ht0T, hc0_eq, hoth2⟩ := exists_singleton_at_13 h13 hpair
    have hxn_of_W1 : ∀ B ∈ T, (B ∩ W).card ≤ 1 → x ∉ B := fun B hBT hB1 hxB => by
      have hy1B : y1 ∈ B := by by_contra h; exact hy1x_np (mem_pNbr_x hx hBT hxB h)
      have hsub : ({x, y1} : Blk) ⊆ B ∩ W := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨hxB, by simp [W]⟩
        · exact mem_inter.mpr ⟨hy1B, by simp [W]⟩
      have := card_le_card hsub; rw [card_pair hy1_m.1.symm] at this; omega
    by_cases h1 : (t0 ∩ W).card ≤ 1
    · exact ⟨c, c0, t0, hc, hpair, ht0T, hc0_eq, hxn_of_W1 t0 ht0T h1, h1⟩
    · let Bad := T.filter fun t => 2 ≤ (t ∩ W).card
      have ht0_Bad : t0 ∈ Bad := mem_filter.mpr ⟨ht0T, by omega⟩
      have hBad_le3 : Bad.card ≤ 3 := by
        have hsum : 2 * Bad.card ≤ ∑ t ∈ T, (t ∩ W).card := by
          calc 2 * Bad.card = ∑ _t ∈ Bad, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ t ∈ Bad, (t ∩ W).card := sum_le_sum fun t ht => (mem_filter.mp ht).2
            _ ≤ ∑ t ∈ T, (t ∩ W).card := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
        omega
      have h6 := hdisj_ge6 t0 ht0T (by omega)
      have hlt : (Bad.erase t0).card < (T.filter fun A => Disjoint A t0).card := by rw [card_erase_of_mem ht0_Bad]; omega
      obtain ⟨c', j0, B, hc', hpair', hBT, hBnBad, hcl, _⟩ := singleton_swap_avoid hT h13 hc hpair hc0_eq hoth2 hlt
      have hB1 : (B ∩ W).card ≤ 1 := by by_contra h; exact hBnBad (mem_filter.mpr ⟨hBT, by omega⟩)
      exact ⟨c', j0, B, hc', hpair', hBT, hcl, hxn_of_W1 B hBT hB1, hB1⟩
  by_cases hz2y1 : z2 ∈ pNbr T y1
  · by_cases hz2z1 : z2 ∈ pNbr T z1
    · exact solve_13_12_sub1 hT hx huniq hReq hy1z1 hy1z2 hz12 hy1x_np hz1x hz2x hz1y1 hz2y1 hz2z1 hc hpair
    · obtain ⟨c', j0, B, hc', hpair', hBT, hcl, hxnB, hBW1⟩ := get_W1
      exact solve_13_12_sub2_of_sing hT hx huniq hReq hy1z1 hy1z2 hz12 hy1x_np hz1x hz2x hz1y1 hz2y1 hz2z1 hc' hpair' hBT hcl hxnB hBW1
  · by_cases hz2z1 : z2 ∈ pNbr T z1
    · obtain ⟨c', j0, B, hc', hpair', hBT, hcl, hxnB, hBW1⟩ := get_W1
      exact solve_13_12_sub3_of_sing hT hx huniq hReq hy1z1 hy1z2 hz12 hy1x_np hz1x hz2x hz1y1 hz2y1 hz2z1 hc' hpair' hBT hcl hxnB hBW1
    · -- Subcase 4: z2 ∉ pNbr T y1 ∧ z2 ∉ pNbr T z1! Show HitW.card <= 4 and <= 2 swaps give Disjoint B W!
      let HitW := T.filter fun t => (t ∩ W).Nonempty
      have hex_pair : ∀ u v : Pt, u ≠ v → v ∉ pNbr T u → ∃ t ∈ T, u ∈ t ∧ v ∈ t := fun u v huv hnp => by
        by_contra hnone; push Not at hnone
        exact hnp (mem_filter.mpr ⟨mem_univ _, huv.symm, fun t ht ⟨hu, hv⟩ => hnone t ht hu hv⟩)
      obtain ⟨tx, htxT, hxtx, hy1tx⟩ := hex_pair x y1 hy1_m.1.symm hy1x_np
      obtain ⟨ta, htaT, hy1ta, hz2ta⟩ := hex_pair y1 z2 hy1z2 hz2y1
      obtain ⟨tb, htbT, hz1tb, hz2tb⟩ := hex_pair z1 z2 hz12 hz2z1
      have htx_ta : tx ≠ ta := fun h => not_mem_pNbr_of_triple htxT hxtx (h ▸ hz2ta) hz2x
      have htx_tb : tx ≠ tb := fun h => not_mem_pNbr_of_triple htxT hxtx (h ▸ hz1tb) hz1x
      have hta_tb : ta ≠ tb := fun h => not_mem_pNbr_of_triple htaT hy1ta (h ▸ hz1tb) hz1y1
      have h3_in : ({tx, ta, tb} : Spc) ⊆ HitW := fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨htxT, ⟨x, mem_inter.mpr ⟨hxtx, by simp [W]⟩⟩⟩
        · exact mem_filter.mpr ⟨htaT, ⟨y1, mem_inter.mpr ⟨hy1ta, by simp [W]⟩⟩⟩
        · exact mem_filter.mpr ⟨htbT, ⟨z1, mem_inter.mpr ⟨hz1tb, by simp [W]⟩⟩⟩
      have h3_ge2 : ∀ t ∈ ({tx, ta, tb} : Spc), 2 ≤ (t ∩ W).card := fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl
        · exact (by rw [card_pair hy1_m.1.symm] : 2 = ({x, y1} : Blk).card) ▸ card_le_card (fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hxtx, by simp [W]⟩; exact mem_inter.mpr ⟨hy1tx, by simp [W]⟩)
        · exact (by rw [card_pair hy1z2] : 2 = ({y1, z2} : Blk).card) ▸ card_le_card (fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hy1ta, by simp [W]⟩; exact mem_inter.mpr ⟨hz2ta, by simp [W]⟩)
        · exact (by rw [card_pair hz12] : 2 = ({z1, z2} : Blk).card) ▸ card_le_card (fun u hu => by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_inter.mpr ⟨hz1tb, by simp [W]⟩; exact mem_inter.mpr ⟨hz2tb, by simp [W]⟩)
      have hHitW_le4 : HitW.card ≤ 4 := by
        have hsum_Hit : ∑ t ∈ HitW, (t ∩ W).card = 7 := by
          rw [← hsum_W]; refine sum_subset (filter_subset _ _) fun t htT hnt => ?_
          rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
          exact fun hne => hnt (mem_filter.mpr ⟨htT, hne⟩)
        have hsp := sum_sdiff (s₁ := {tx, ta, tb}) (s₂ := HitW) (f := fun t => (t ∩ W).card) h3_in
        have hsum3 : 6 ≤ ∑ t ∈ ({tx, ta, tb} : Spc), (t ∩ W).card := by
          calc 6 = ∑ _t ∈ ({tx, ta, tb} : Spc), 2 := by rw [sum_const, smul_eq_mul, card_insert_of_notMem (by simp [htx_ta, htx_tb]), card_pair hta_tb]
            _ ≤ ∑ t ∈ ({tx, ta, tb} : Spc), (t ∩ W).card := sum_le_sum h3_ge2
        have hsum_rem : (HitW \ {tx, ta, tb}).card ≤ ∑ t ∈ HitW \ {tx, ta, tb}, (t ∩ W).card := by
          calc (HitW \ {tx, ta, tb}).card = ∑ _t ∈ HitW \ {tx, ta, tb}, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ t ∈ HitW \ {tx, ta, tb}, (t ∩ W).card := sum_le_sum fun t ht => card_pos.mpr (mem_filter.mp (mem_sdiff.mp ht).1).2
        have hcard_sp := card_sdiff_of_subset h3_in
        rw [card_insert_of_notMem (by simp [htx_ta, htx_tb]), card_pair hta_tb] at hcard_sp
        omega
      -- Helper: given any singleton B with B ∉ HitW, finish via solve_13_12_sub4_of_sing!
      have finish_sub4 : ∀ (c' : ↑T → Col7) (j0 : Col7) (B : Blk),
          (∀ X Y : ↑T, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c' X ≠ c' Y) →
          (∀ i : Col7, (colClass c' i).card ≤ 2) →
          B ∈ T → B ∉ HitW → colClass c' j0 = {B} → SaturatedRecovery T := by
        intro c' j0 B hc' hpair' hBT hBnH hcl
        have hdisjBW : ∀ v ∈ W, v ∉ B := fun v hv hvB => hBnH (mem_filter.mpr ⟨hBT, ⟨v, mem_inter.mpr ⟨hvB, hv⟩⟩⟩)
        exact solve_13_12_sub4_of_sing hT hx huniq hReq hy1z1 hy1z2 hz12 hy1x_np hz1x hz2x hz1y1 hz2y1 hz2z1
          hc' hpair' hBT hcl (hdisjBW x (by simp [W])) (hdisjBW y1 (by simp [W])) (hdisjBW z1 (by simp [W])) (hdisjBW z2 (by simp [W]))
      obtain ⟨c0, t0, ht0T, hc0_eq, hoth2⟩ := exists_singleton_at_13 h13 hpair
      by_cases ht0H : t0 ∈ HitW
      · by_cases h2 : 2 ≤ (t0 ∩ W).card
        · have h6 := hdisj_ge6 t0 ht0T h2
          have hlt : (HitW.erase t0).card < (T.filter fun A => Disjoint A t0).card := by rw [card_erase_of_mem ht0H]; omega
          obtain ⟨c', j0, B, hc', hpair', hBT, hBnH, hcl, _⟩ := singleton_swap_avoid hT h13 hc hpair hc0_eq hoth2 hlt
          exact finish_sub4 c' j0 B hc' hpair' hBT hBnH hcl
        · -- (t0 ∩ W).card = 1 -> t0 ∉ {tx, ta, tb}, so HitW.erase t0 ⊆ {tx, ta, tb}!
          -- |D(t0)| >= 3 > 0; pick any A in D(t0), swap to get B1: either B1 ∉ HitW (done!), or B1 ∈ {tx, ta, tb} -> 1 more swap gives B2 ∉ HitW!
          have hdisj_ge3 : 3 ≤ (T.filter fun A => Disjoint A t0).card := by
            obtain ⟨u, hu⟩ := (mem_filter.mp ht0H).2
            have hut : u ∈ t0 := (mem_inter.mp hu).1; have hdu := hW_deg2 u (mem_inter.mp hu).2
            have hsp := add_sum_erase t0 (fun w => d T w - 1) hut
            have hrest : ∑ w ∈ t0.erase u, (d T w - 1) ≤ 8 := by
              calc ∑ w ∈ t0.erase u, (d T w - 1) ≤ ∑ _w ∈ t0.erase u, 4 := sum_le_sum fun w _ => by have := hdeg5 w; omega
                _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hut, Packing.size hT t0 ht0T]
            have hge := card_disj_ge hT ht0T; omega
          obtain ⟨A, hAD⟩ := card_pos.mp (by omega : 0 < (T.filter fun A => Disjoint A t0).card)
          obtain ⟨c1, j1, B1, hc1, hpair1, hB1_j, _, hcl1, hoth1⟩ :=
            singleton_swap hT h13 hc hpair hc0_eq hoth2 (mem_filter.mp hAD).1 (mem_filter.mp hAD).2
          have hB1T : B1 ∈ T := (mem_colClass.mp hB1_j).1
          by_cases hB1H : B1 ∈ HitW
          · have hB1_ne_t0 : B1 ≠ t0 := fun h => by
              have hAT := (mem_filter.mp hAD).1; have hdisjA := (mem_filter.mp hAD).2
              have hAt0 : A ≠ t0 := fun heq => by have h3 := Packing.size hT A hAT; have hemp : A = ∅ := disjoint_self.mp (heq ▸ hdisjA); rw [hemp, card_empty] at h3; omega
              have hct0 : c ⟨t0, ht0T⟩ = c0 := (mem_colClass.mp (show t0 ∈ colClass c c0 by rw [hc0_eq]; simp)).2
              have hcB1 : c ⟨B1, hB1T⟩ = c ⟨A, hAT⟩ := (mem_colClass.mp hB1_j).2
              have hcA0 : c ⟨A, hAT⟩ = c0 := by subst h; exact hcB1.symm.trans hct0
              exact hAt0 (mem_singleton.mp (hc0_eq ▸ mem_colClass.mpr ⟨hAT, hcA0⟩))
            have hB1_in3 : B1 ∈ ({tx, ta, tb} : Spc) := by
              have ht0_not3 : t0 ∉ ({tx, ta, tb} : Spc) := fun h => h2 (h3_ge2 t0 h)
              have hsub : insert t0 {tx, ta, tb} ⊆ HitW := insert_subset ht0H h3_in
              have hcard4 : (insert t0 {tx, ta, tb} : Spc).card = 4 := by
                rw [card_insert_of_notMem ht0_not3, card_insert_of_notMem (by simp [htx_ta, htx_tb]), card_pair hta_tb]
              have heq4 : HitW = insert t0 {tx, ta, tb} := (eq_of_subset_of_card_le hsub (by omega)).symm
              rcases mem_insert.mp (heq4 ▸ hB1H) with h | h; exact absurd h hB1_ne_t0; exact h
            have h6 := hdisj_ge6 B1 hB1T (h3_ge2 B1 hB1_in3)
            have hlt : (HitW.erase B1).card < (T.filter fun A => Disjoint A B1).card := by rw [card_erase_of_mem hB1H]; omega
            obtain ⟨c2, j2, B2, hc2, hpair2, hB2T, hB2nH, hcl2, _⟩ := singleton_swap_avoid hT h13 hc1 hpair1 hcl1 hoth1 hlt
            exact finish_sub4 c2 j2 B2 hc2 hpair2 hB2T hB2nH hcl2
          · exact finish_sub4 c1 j1 B1 hc1 hpair1 hB1T hB1H hcl1
      · exact finish_sub4 c c0 t0 hc hpair ht0T ht0H hc0_eq


theorem solve_13_is12 {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x) (h13 : T.card = 13)
    (hR3 : (univ.filter fun y => y ≠ x ∧ d T y = 2).card = 3)
    (hr2_raw : ((univ.filter fun y => y ≠ x ∧ d T y = 2).filter fun y => ∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)).card = 2) :
    SaturatedRecovery T := by
  set R := univ.filter fun y => y ≠ x ∧ d T y = 2
  have hdc := double_count_W_R hT hx
  change (R.card + 1) * R.card + 6 * T.card ≤
    (2 * (R.filter fun y => y ∈ pNbr T x).card + (R.offDiag.filter fun p => p.2 ∈ pNbr T p.1).card) +
    (11 - R.card) * (10 - R.card) + 4 + 8 * R.card at hdc
  rw [hR3, h13] at hdc
  let R2 := R.filter fun y => y ∈ pNbr T x
  let R1 := R.filter fun y => y ∉ pNbr T x
  have hR2_eq_raw : R2 = R.filter (fun y => ∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t)) := by
    ext y; simp only [R2, mem_filter, pNbr, mem_univ, true_and]
    constructor
    · rintro ⟨hyR, _, h⟩; exact ⟨hyR, h⟩
    · rintro ⟨hyR, h⟩; exact ⟨hyR, (mem_filter.mp hyR).2.1, h⟩
  have hr2_2 : R2.card = 2 := by rw [hR2_eq_raw]; exact hr2_raw
  have hsp_R : R2.card + R1.card = 3 := by
    have hd : Disjoint R2 R1 := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
      (mem_filter.mp (mem_inter.mp hy).2).2 (mem_filter.mp (mem_inter.mp hy).1).2)
    rw [← card_union_of_disjoint hd, filter_union_filter_not_eq, hR3]
  have hR1_1 : R1.card = 1 := by omega
  obtain ⟨tx, htx_eq⟩ := card_eq_one.mp hx
  have htxT : tx ∈ T := (mem_filter.mp (show tx ∈ T.filter (fun t => x ∈ t) by rw [htx_eq]; simp)).1
  have hxtx : x ∈ tx := (mem_filter.mp (show tx ∈ T.filter (fun t => x ∈ t) by rw [htx_eq]; simp)).2
  have hR1_sub : R1 ⊆ tx.erase x := fun y hy => by
    obtain ⟨hyR, hynp⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨(mem_filter.mp hyR).2.1, ?_⟩
    by_contra hntx; exact hynp (mem_pNbr_x hx htxT hxtx hntx)
  obtain ⟨y1, hR1_eq⟩ := card_eq_one.mp hR1_1
  obtain ⟨z1, z2, hz12, hR2_eq⟩ := card_eq_two.mp hr2_2
  have hy1 := mem_filter.mp (show y1 ∈ R1 by rw [hR1_eq]; simp)
  have hz1 := mem_filter.mp (show z1 ∈ R2 by rw [hR2_eq]; simp)
  have hz2 := mem_filter.mp (show z2 ∈ R2 by rw [hR2_eq]; simp)
  have hy1z1 : y1 ≠ z1 := fun h => hy1.2 (h ▸ hz1.2)
  have hy1z2 : y1 ≠ z2 := fun h => hy1.2 (h ▸ hz2.2)
  have hReq : R = {y1, z1, z2} := (eq_of_subset_of_card_le (fun w hw => by
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hy1.1; exact hz1.1; exact hz2.1)
    (by rw [card_insert_of_notMem (by simp [hy1z1, hy1z2]), card_pair hz12, hR3])).symm
  by_cases hz1y1 : z1 ∈ pNbr T y1
  · exact solve_13_12 hT hx huniq h13 hReq hy1z1 hy1z2 hz12 hy1.2 hz1.2 hz2.2 hz1y1
  · by_cases hz2y1 : z2 ∈ pNbr T y1
    · exact solve_13_12 hT hx huniq h13
        (show R = {y1, z2, z1} by rw [hReq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
        hy1z2 hy1z1 hz12.symm hy1.2 hz2.2 hz1.2 hz2y1
    · have hy1tx : y1 ∈ tx := mem_of_mem_erase (hR1_sub (by rw [hR1_eq]; simp))
      have h1_other : ((T.filter fun t => y1 ∈ t).erase tx).card = 1 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨htxT, hy1tx⟩)]; change d T y1 - 1 = 1; have := (mem_filter.mp hy1.1).2.2; omega
      obtain ⟨ta, hta_eq⟩ := card_eq_one.mp h1_other
      have hta_in : ta ∈ (T.filter fun t => y1 ∈ t).erase tx := by rw [hta_eq]; simp
      have htaT : ta ∈ T := (mem_filter.mp (mem_of_mem_erase hta_in)).1
      have hy1ta : y1 ∈ ta := (mem_filter.mp (mem_of_mem_erase hta_in)).2
      have hta_ne : ta ≠ tx := (mem_erase.mp hta_in).1
      have hfilt_y1 : (T.filter fun t => y1 ∈ t) = {tx, ta} :=
        (eq_of_subset_of_card_le (fun t ht => by simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact mem_filter.mpr ⟨htxT, hy1tx⟩; exact mem_filter.mpr ⟨htaT, hy1ta⟩)
          (by rw [card_pair hta_ne.symm]; exact (mem_filter.mp hy1.1).2.2.le)).symm
      have hz1ta : z1 ∈ ta := by
        by_contra h; exact hz1y1 (mem_filter.mpr ⟨mem_univ _, hy1z1.symm, fun t ht ⟨hy1t, hz1t⟩ => by
          rcases mem_insert.mp (hfilt_y1 ▸ mem_filter.mpr ⟨ht, hy1t⟩) with rfl | h'
          · exact not_mem_pNbr_of_triple htxT hxtx hz1t hz1.2
          · exact h (mem_singleton.mp h' ▸ hz1t)⟩)
      have hz2ta : z2 ∈ ta := by
        by_contra h; exact hz2y1 (mem_filter.mpr ⟨mem_univ _, hy1z2.symm, fun t ht ⟨hy1t, hz2t⟩ => by
          rcases mem_insert.mp (hfilt_y1 ▸ mem_filter.mpr ⟨ht, hy1t⟩) with rfl | h'
          · exact not_mem_pNbr_of_triple htxT hxtx hz2t hz2.2
          · exact h (mem_singleton.mp h' ▸ hz2t)⟩)
      have hunc0 : (R.offDiag.filter fun p => p.2 ∈ pNbr T p.1).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => by
        obtain ⟨hoff, hvp⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hoff
        rw [hReq] at hp1 hp2; simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2
        · exact hne (h1.trans h2.symm)
        · exact not_mem_pNbr_of_triple htaT hy1ta hz1ta (h1 ▸ h2 ▸ hvp)
        · exact not_mem_pNbr_of_triple htaT hy1ta hz2ta (h1 ▸ h2 ▸ hvp)
        · exact not_mem_pNbr_of_triple htaT hz1ta hy1ta (h1 ▸ h2 ▸ hvp)
        · exact hne (h1.trans h2.symm)
        · exact not_mem_pNbr_of_triple htaT hz1ta hz2ta (h1 ▸ h2 ▸ hvp)
        · exact not_mem_pNbr_of_triple htaT hz2ta hy1ta (h1 ▸ h2 ▸ hvp)
        · exact not_mem_pNbr_of_triple htaT hz2ta hz1ta (h1 ▸ h2 ▸ hvp)
        · exact hne (h1.trans h2.symm))
      change 12 + 78 ≤ 2 * R2.card + _ + 56 + 4 + 24 at hdc; omega
end E19M14H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro T hT x hx huniq h13 hR3 hr2
  exact E19M14H3.solve_13_is12 hT hx huniq h13 hR3 hr2

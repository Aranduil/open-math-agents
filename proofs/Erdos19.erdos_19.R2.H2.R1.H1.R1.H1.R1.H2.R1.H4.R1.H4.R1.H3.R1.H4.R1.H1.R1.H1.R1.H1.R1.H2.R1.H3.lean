import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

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

/-- Proper list-edge-coloring of K4 with free-color sets of sizes (6, 5, 5, 5) in Fin 7. -/
lemma list_edge_color_K4 {Fx F1 F2 F3 : Finset Col7}
    (hFx : Fx.card = 6) (hF1 : F1.card = 5) (hF2 : F2.card = 5) (hF3 : F3.card = 5) :
    ∃ c12 c13 c23 cx1 cx2 cx3 : Col7,
      c12 ∈ F1 ∩ F2 ∧ c13 ∈ F1 ∩ F3 ∧ c23 ∈ F2 ∩ F3 ∧
      cx1 ∈ Fx ∩ F1 ∧ cx2 ∈ Fx ∩ F2 ∧ cx3 ∈ Fx ∩ F3 ∧
      cx1 ≠ cx2 ∧ cx1 ≠ cx3 ∧ cx2 ≠ cx3 ∧
      cx1 ≠ c12 ∧ cx1 ≠ c13 ∧ c12 ≠ c13 ∧
      cx2 ≠ c12 ∧ cx2 ≠ c23 ∧ c12 ≠ c23 ∧
      cx3 ≠ c13 ∧ cx3 ≠ c23 ∧ c13 ≠ c23 := by
  have h12 : 3 ≤ (F1 ∩ F2).card := by have := inter_card_ge_of_univ7 (A := F1) (B := F2); omega
  have h13 : 3 ≤ (F1 ∩ F3).card := by have := inter_card_ge_of_univ7 (A := F1) (B := F3); omega
  have h23 : 3 ≤ (F2 ∩ F3).card := by have := inter_card_ge_of_univ7 (A := F2) (B := F3); omega
  have hx1 : 4 ≤ (Fx ∩ F1).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := F1); omega
  have hx2 : 4 ≤ (Fx ∩ F2).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := F2); omega
  have hx3 : 4 ≤ (Fx ∩ F3).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := F3); omega
  have ha_ex : (univ \ Fx).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨a, ha⟩ := ha_ex
  have haFx : a ∉ Fx := (mem_sdiff.mp ha).2
  have hFx_eq : ∀ u : Col7, u ≠ a → u ∈ Fx := fun u hua => by
    by_contra hu
    have hsub : ({a, u} : Finset Col7) ⊆ univ \ Fx := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact mem_sdiff.mpr ⟨mem_univ _, hu⟩
    have h2 := card_le_card hsub; rw [card_pair hua.symm, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at h2
    omega
  -- Helper when a in Fi cap Fj (symmetrized by explicit branch)
  have solve_with_a : ∀ {A B C : Finset Col7},
      A.card = 5 → B.card = 5 → C.card = 5 → a ∈ A → a ∈ B →
      ∃ cab cac cbc cxa cxb cxc : Col7,
        cab ∈ A ∩ B ∧ cac ∈ A ∩ C ∧ cbc ∈ B ∩ C ∧
        cxa ∈ Fx ∩ A ∧ cxb ∈ Fx ∩ B ∧ cxc ∈ Fx ∩ C ∧
        cxa ≠ cxb ∧ cxa ≠ cxc ∧ cxb ≠ cxc ∧
        cxa ≠ cab ∧ cxa ≠ cac ∧ cab ≠ cac ∧
        cxb ≠ cab ∧ cxb ≠ cbc ∧ cab ≠ cbc ∧
        cxc ≠ cac ∧ cxc ≠ cbc ∧ cac ≠ cbc := by
    intro A B C hA hB hC haA haB
    have hAC : 3 ≤ (A ∩ C).card := by have := inter_card_ge_of_univ7 (A := A) (B := C); omega
    have hBC : 3 ≤ (B ∩ C).card := by have := inter_card_ge_of_univ7 (A := B) (B := C); omega
    have hxA : 4 ≤ (Fx ∩ A).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := A); omega
    have hxB : 4 ≤ (Fx ∩ B).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := B); omega
    have hxC : 4 ≤ (Fx ∩ C).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := C); omega
    obtain ⟨cac, hcac⟩ := card_pos.mp (by
      have := pred_card_le_card_erase (s := A ∩ C) (a := a); omega : 0 < ((A ∩ C).erase a).card)
    have hcac_ne : cac ≠ a := (mem_erase.mp hcac).1
    have hcac_in : cac ∈ A ∩ C := mem_of_mem_erase hcac
    obtain ⟨cbc, hcbc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (B ∩ C) {a, cac}
      have h2 : ((B ∩ C) ∩ {a, cac}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((B ∩ C) \ {a, cac}).card)
    have hcbc_in : cbc ∈ B ∩ C := (mem_sdiff.mp hcbc).1
    have hcbc_ne_a : cbc ≠ a := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    have hcbc_ne_ac : cbc ≠ cac := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    obtain ⟨cxc, hcxc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ C) {cac, cbc}
      have h2 : ((Fx ∩ C) ∩ {cac, cbc}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((Fx ∩ C) \ {cac, cbc}).card)
    have hcxc_in : cxc ∈ Fx ∩ C := (mem_sdiff.mp hcxc).1
    have hcxc_ne_ac : cxc ≠ cac := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_bc : cxc ≠ cbc := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    obtain ⟨cxb, hcxb⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ B) {cbc, cxc}
      have h2 : ((Fx ∩ B) ∩ {cbc, cxc}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((Fx ∩ B) \ {cbc, cxc}).card)
    have hcxb_in : cxb ∈ Fx ∩ B := (mem_sdiff.mp hcxb).1
    have hcxb_ne_bc : cxb ≠ cbc := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_xc : cxb ≠ cxc := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_a : cxb ≠ a := fun h => haFx (h ▸ (mem_inter.mp hcxb_in).1)
    obtain ⟨cxa, hcxa⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ A) {cac, cxb, cxc}
      have h2 : ((Fx ∩ A) ∩ {cac, cxb, cxc}).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right card_le_two 1))
      omega : 0 < ((Fx ∩ A) \ {cac, cxb, cxc}).card)
    have hcxa_in : cxa ∈ Fx ∩ A := (mem_sdiff.mp hcxa).1
    have hcxa_ne_ac : cxa ≠ cac := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_xb : cxa ≠ cxb := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_xc : cxa ≠ cxc := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_a : cxa ≠ a := fun h => haFx (h ▸ (mem_inter.mp hcxa_in).1)
    exact ⟨a, cac, cbc, cxa, cxb, cxc, mem_inter.mpr ⟨haA, haB⟩, hcac_in, hcbc_in,
      hcxa_in, hcxb_in, hcxc_in, hcxa_ne_xb, hcxa_ne_xc, hcxb_ne_xc,
      hcxa_ne_a, hcxa_ne_ac, hcac_ne.symm, hcxb_ne_a, hcxb_ne_bc, hcbc_ne_a.symm,
      hcxc_ne_ac, hcxc_ne_bc, hcbc_ne_ac.symm⟩
  -- Helper when a not in B and a not in C
  have solve_without_a : ∀ {A B C : Finset Col7},
      A.card = 5 → B.card = 5 → C.card = 5 → a ∉ B → a ∉ C →
      ∃ cab cac cbc cxa cxb cxc : Col7,
        cab ∈ A ∩ B ∧ cac ∈ A ∩ C ∧ cbc ∈ B ∩ C ∧
        cxa ∈ Fx ∩ A ∧ cxb ∈ Fx ∩ B ∧ cxc ∈ Fx ∩ C ∧
        cxa ≠ cxb ∧ cxa ≠ cxc ∧ cxb ≠ cxc ∧
        cxa ≠ cab ∧ cxa ≠ cac ∧ cab ≠ cac ∧
        cxb ≠ cab ∧ cxb ≠ cbc ∧ cab ≠ cbc ∧
        cxc ≠ cac ∧ cxc ≠ cbc ∧ cac ≠ cbc := by
    intro A B C hA hB hC haB haC
    have hAB : 3 ≤ (A ∩ B).card := by have := inter_card_ge_of_univ7 (A := A) (B := B); omega
    have hAC : 3 ≤ (A ∩ C).card := by have := inter_card_ge_of_univ7 (A := A) (B := C); omega
    have hBC : 3 ≤ (B ∩ C).card := by have := inter_card_ge_of_univ7 (A := B) (B := C); omega
    have hxA : 4 ≤ (Fx ∩ A).card := by have := inter_card_ge_of_univ7 (A := Fx) (B := A); omega
    have hBsub : B ⊆ Fx := fun u hu => hFx_eq u fun h => haB (h ▸ hu)
    have hCsub : C ⊆ Fx := fun u hu => hFx_eq u fun h => haC (h ▸ hu)
    have hxB : (Fx ∩ B).card = 5 := by rw [inter_eq_right.mpr hBsub, hB]
    have hxC : (Fx ∩ C).card = 5 := by rw [inter_eq_right.mpr hCsub, hC]
    obtain ⟨cab, hcab⟩ := card_pos.mp (by omega : 0 < (A ∩ B).card)
    obtain ⟨cac, hcac⟩ := card_pos.mp (by
      have := pred_card_le_card_erase (s := A ∩ C) (a := cab); omega : 0 < ((A ∩ C).erase cab).card)
    have hcac_ne : cac ≠ cab := (mem_erase.mp hcac).1
    have hcac_in : cac ∈ A ∩ C := mem_of_mem_erase hcac
    obtain ⟨cbc, hcbc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (B ∩ C) {cab, cac}
      have h2 : ((B ∩ C) ∩ {cab, cac}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((B ∩ C) \ {cab, cac}).card)
    have hcbc_in : cbc ∈ B ∩ C := (mem_sdiff.mp hcbc).1
    have hcbc_ne_ab : cbc ≠ cab := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    have hcbc_ne_ac : cbc ≠ cac := fun h => (mem_sdiff.mp hcbc).2 (by simp [h])
    obtain ⟨cxa, hcxa⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ A) {cab, cac}
      have h2 : ((Fx ∩ A) ∩ {cab, cac}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((Fx ∩ A) \ {cab, cac}).card)
    have hcxa_in : cxa ∈ Fx ∩ A := (mem_sdiff.mp hcxa).1
    have hcxa_ne_ab : cxa ≠ cab := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    have hcxa_ne_ac : cxa ≠ cac := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
    obtain ⟨cxb, hcxb⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ B) {cab, cbc, cxa}
      have h2 : ((Fx ∩ B) ∩ {cab, cbc, cxa}).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right card_le_two 1))
      omega : 0 < ((Fx ∩ B) \ {cab, cbc, cxa}).card)
    have hcxb_in : cxb ∈ Fx ∩ B := (mem_sdiff.mp hcxb).1
    have hcxb_ne_ab : cxb ≠ cab := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_bc : cxb ≠ cbc := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    have hcxb_ne_xa : cxb ≠ cxa := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
    obtain ⟨cxc, hcxc⟩ := card_pos.mp (by
      have h1 := card_sdiff_add_card_inter (Fx ∩ C) {cac, cbc, cxa, cxb}
      have h4 : ({cac, cbc, cxa, cxb} : Finset Col7).card ≤ 4 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)
      have h2 : ((Fx ∩ C) ∩ {cac, cbc, cxa, cxb}).card ≤ 4 := (card_le_card inter_subset_right).trans h4
      omega : 0 < ((Fx ∩ C) \ {cac, cbc, cxa, cxb}).card)
    have hcxc_in : cxc ∈ Fx ∩ C := (mem_sdiff.mp hcxc).1
    have hcxc_ne_ac : cxc ≠ cac := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_bc : cxc ≠ cbc := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_xa : cxc ≠ cxa := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    have hcxc_ne_xb : cxc ≠ cxb := fun h => (mem_sdiff.mp hcxc).2 (by simp [h])
    exact ⟨cab, cac, cbc, cxa, cxb, cxc, hcab, hcac_in, hcbc_in, hcxa_in, hcxb_in, hcxc_in,
      hcxb_ne_xa.symm, hcxc_ne_xa.symm, hcxc_ne_xb.symm, hcxa_ne_ab, hcxa_ne_ac, hcac_ne.symm,
      hcxb_ne_ab, hcxb_ne_bc, hcbc_ne_ab.symm, hcxc_ne_ac, hcxc_ne_bc, hcbc_ne_ac.symm⟩
  by_cases ha1 : a ∈ F1
  · by_cases ha2 : a ∈ F2
    · exact solve_with_a hF1 hF2 hF3 ha1 ha2
    · by_cases ha3 : a ∈ F3
      · obtain ⟨c13, c12, c32, cx1, cx3, cx2, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := solve_with_a hF1 hF3 hF2 ha1 ha3
        exact ⟨c12, c13, c32, cx1, cx2, cx3, h2, h1, by rwa [inter_comm], h4, h6, h5,
          h8, h7, h9.symm, h11, h10, h12.symm, h16, h17, h18, h13, h14, h15⟩
      · exact solve_without_a hF1 hF2 hF3 ha2 ha3
  · by_cases ha2 : a ∈ F2
    · by_cases ha3 : a ∈ F3
      · obtain ⟨c23, c21, c31, cx2, cx3, cx1, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := solve_with_a hF2 hF3 hF1 ha2 ha3
        exact ⟨c21, c31, c23, cx1, cx2, cx3, by rwa [inter_comm], by rwa [inter_comm], h1,
          h6, h4, h5, h8.symm, h9.symm, h7, h16, h17, h18, h11, h10, h12.symm, h14, h13, h15.symm⟩
      · obtain ⟨c21, c23, c13, cx2, cx1, cx3, h1, h2, h3, h4, h5, h6,
          h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := solve_without_a hF2 hF1 hF3 ha1 ha3
        exact ⟨c21, c13, c23, cx1, cx2, cx3, by rwa [inter_comm], h3, h2,
          h5, h4, h6, h7.symm, h9, h8, h13, h14, h15, h10, h11, h12, h17, h16, h18.symm⟩
    · exact solve_without_a hF3 hF1 hF2 ha1 ha2 |> fun ⟨c31, c32, c12, cx3, cx1, cx2,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ =>
      ⟨c12, c31, c32, cx1, cx2, cx3, h3, by rwa [inter_comm], by rwa [inter_comm],
        h5, h6, h4, h9, h7.symm, h8.symm, h14, h13, h15.symm, h17, h16, h18.symm, h10, h11, h12⟩

/-- Four sets of sizes >= (2, 3, 3, 3) have 4 distinct representatives unless the last 3 are equal of size 3 and contain the first. -/
lemma sdr_four_of_3323 {α : Type*} [DecidableEq α] {L1 L2 L3 L4 : Finset α}
    (h1 : 2 ≤ L1.card) (h2 : 3 ≤ L2.card) (h3 : 3 ≤ L3.card) (h4 : 3 ≤ L4.card) :
    (∃ a1 a2 a3 a4 : α, a1 ∈ L1 ∧ a2 ∈ L2 ∧ a3 ∈ L3 ∧ a4 ∈ L4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4) ∨
    (L2.card = 3 ∧ L3 = L2 ∧ L4 = L2 ∧ L1 ⊆ L2) := by
  have greedy_of_ge4 : ∀ {A B C D : Finset α},
      2 ≤ A.card → 3 ≤ B.card → 3 ≤ C.card → 4 ≤ D.card →
      ∃ a b c d : α, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ d ∈ D ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro A B C D hA hB hC hD
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hb⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := B) (a := a); omega : 0 < (B.erase a).card)
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hbB : b ∈ B := mem_of_mem_erase hb
    obtain ⟨c, hc⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter C {a, b}
      have hi : (C ∩ {a, b}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < (C \ {a, b}).card)
    have hcC : c ∈ C := (mem_sdiff.mp hc).1
    have hca : c ≠ a := fun h => (mem_sdiff.mp hc).2 (by simp [h])
    have hcb : c ≠ b := fun h => (mem_sdiff.mp hc).2 (by simp [h])
    obtain ⟨d, hd⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter D {a, b, c}
      have h3le : ({a, b, c} : Finset α).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hi : (D ∩ {a, b, c}).card ≤ 3 := (card_le_card inter_subset_right).trans h3le
      omega : 0 < (D \ {a, b, c}).card)
    have hdD : d ∈ D := (mem_sdiff.mp hd).1
    have hda : d ≠ a := fun h => (mem_sdiff.mp hd).2 (by simp [h])
    have hdb : d ≠ b := fun h => (mem_sdiff.mp hd).2 (by simp [h])
    have hdc : d ≠ c := fun h => (mem_sdiff.mp hd).2 (by simp [h])
    exact ⟨a, b, c, d, ha, hbB, hcC, hdD, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩
  by_cases h24 : 4 ≤ L2.card
  · obtain ⟨a1, a3, a4, a2, p1, p3, p4, p2, n13, n14, n12, n34, n32, n42⟩ := greedy_of_ge4 h1 h3 h4 h24
    exact Or.inl ⟨a1, a2, a3, a4, p1, p2, p3, p4, n12, n13, n14, n32.symm, n42.symm, n34⟩
  by_cases h34 : 4 ≤ L3.card
  · obtain ⟨a1, a2, a4, a3, p1, p2, p4, p3, n12, n14, n13, n24, n23, n43⟩ := greedy_of_ge4 h1 h2 h4 h34
    exact Or.inl ⟨a1, a2, a3, a4, p1, p2, p3, p4, n12, n13, n14, n23, n24, n43.symm⟩
  by_cases h44 : 4 ≤ L4.card
  · exact Or.inl (greedy_of_ge4 h1 h2 h3 h44)
  have h2eq : L2.card = 3 := by omega
  have h3eq : L3.card = 3 := by omega
  have h4eq : L4.card = 3 := by omega
  have of_diff : ∀ {A B C D : Finset α},
      2 ≤ A.card → B.card = 3 → C.card = 3 → D.card = 3 → D ≠ B →
      ∃ a b c d : α, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ d ∈ D ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro A B C D hA hB hC hD hne
    have hnot : ¬ D ⊆ B := fun hsub => hne (eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨d, hdD, hdB⟩ := not_subset.mp hnot
    obtain ⟨a, ha⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := A) (a := d); omega : 0 < (A.erase d).card)
    have had : a ≠ d := (mem_erase.mp ha).1
    have haA : a ∈ A := mem_of_mem_erase ha
    obtain ⟨c, hc⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter C {a, d}
      have hi : (C ∩ {a, d}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < (C \ {a, d}).card)
    have hcC : c ∈ C := (mem_sdiff.mp hc).1
    have hca : c ≠ a := fun h => (mem_sdiff.mp hc).2 (by simp [h])
    have hcd : c ≠ d := fun h => (mem_sdiff.mp hc).2 (by simp [h])
    obtain ⟨b, hb⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter B {a, c}
      have hi : (B ∩ {a, c}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < (B \ {a, c}).card)
    have hbB : b ∈ B := (mem_sdiff.mp hb).1
    have hba : b ≠ a := fun h => (mem_sdiff.mp hb).2 (by simp [h])
    have hbc : b ≠ c := fun h => (mem_sdiff.mp hb).2 (by simp [h])
    have hbd : b ≠ d := fun h => hdB (h ▸ hbB)
    exact ⟨a, b, c, d, haA, hbB, hcC, hdD, hba.symm, hca.symm, had, hbc, hbd, hcd⟩
  by_cases h42 : L4 = L2
  · by_cases h32 : L3 = L2
    · by_cases h1sub : L1 ⊆ L2
      · exact Or.inr ⟨h2eq, h32, h42, h1sub⟩
      · obtain ⟨a1, ha1L1, ha1L2⟩ := not_subset.mp h1sub
        obtain ⟨a2, a3, a4, h23, h24, h34, hL2eq⟩ := card_eq_three.mp h2eq
        have ha2 : a2 ∈ L2 := by rw [hL2eq]; simp
        have ha3 : a3 ∈ L2 := by rw [hL2eq]; simp
        have ha4 : a4 ∈ L2 := by rw [hL2eq]; simp
        exact Or.inl ⟨a1, a2, a3, a4, ha1L1, ha2, h32 ▸ ha3, h42 ▸ ha4,
          fun h => ha1L2 (h ▸ ha2), fun h => ha1L2 (h ▸ ha3), fun h => ha1L2 (h ▸ ha4),
          h23, h24, h34⟩
    · obtain ⟨a1, a2, a4, a3, p1, p2, p4, p3, n12, n14, n13, n24, n23, n43⟩ :=
        of_diff h1 h2eq h4eq h3eq h32
      exact Or.inl ⟨a1, a2, a3, a4, p1, p2, p3, p4, n12, n13, n14, n23, n24, n43.symm⟩
  · exact Or.inl (of_diff h1 h2eq h3eq h4eq h42)

lemma hall_star_6_3_2_zero {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {N : Col7 → Spc} (hN : Compat7 T c N) {u : Pt} {F : Finset Col7} {U : Blk}
    (hF3 : F.card = 3) (hU6 : 6 ≤ U.card)
    (hM0 : ∑ i ∈ F, (U ∩ usedV N i).card = 0)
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
  have hSle3 : S.card ≤ 3 := (card_le_card hSF).trans hF3.le
  set B := S.biUnion fun i => (U \ covV c i) \ usedV N i
  have hBsubU : B ⊆ U := fun v hv => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have hMzero : ∀ i ∈ S, (U ∩ usedV N i).card = 0 := fun i hi => by
    have hle : (U ∩ usedV N i).card ≤ ∑ j ∈ F, (U ∩ usedV N j).card :=
      single_le_sum (f := fun j => (U ∩ usedV N j).card) (fun _ _ => Nat.zero_le _) (hSF hi)
    omega
  have hsub_cov : ∀ i ∈ S, U \ B ⊆ covV c i := fun i hi v hv => by
    have h1 := sdiff_covV_sub_inter_usedV (c := c) (N := N) (U := U) hi
    by_contra hnc
    have hv' : v ∈ U ∩ usedV N i := h1 (mem_sdiff.mpr ⟨hv, hnc⟩)
    rw [card_eq_zero.mp (hMzero i hi)] at hv'
    exact notMem_empty _ hv'
  by_cases hS2 : S.card = 2
  · have hB0 : B = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨i1, i2, hne, hSeq⟩ := card_eq_two.mp hS2
    have hi1 : i1 ∈ S := by rw [hSeq]; simp
    have hi2 : i2 ∈ S := by rw [hSeq]; simp
    obtain ⟨X, hXU, hX6⟩ := exists_subset_card_eq hU6
    have hX1 : X ⊆ covV c i1 := fun v hv => hsub_cov i1 hi1 (by rw [hB0, sdiff_empty]; exact hXU hv)
    have hX2 : X ⊆ covV c i2 := fun v hv => hsub_cov i2 hi2 (by rw [hB0, sdiff_empty]; exact hXU hv)
    have hle4 := no_eq6_and_ge5 hT hc hpair hX6 hne hX1
    have h6 : (X ∩ covV c i2).card = 6 := by rw [inter_eq_left.mpr hX2, hX6]
    omega
  · have hS3 : S.card = 3 := by omega
    have hUB5 : 5 ≤ (U \ B).card := by rw [card_sdiff_of_subset hBsubU]; omega
    obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hUB5
    obtain ⟨i1, i2, _, hne, _, _, hSeq⟩ := card_eq_three.mp hS3
    have hi1 : i1 ∈ S := by rw [hSeq]; simp
    have hi2 : i2 ∈ S := by rw [hSeq]; simp
    exact at_most_one_cover_5 hT hc hpair hX5 hne (hXsub.trans (hsub_cov i1 hi1)) (hXsub.trans (hsub_cov i2 hi2))

/-- Three vertices with |F_m| = 3, |U_m| = 5 and not all U_m equal have 3 distinct (color, vertex) misses. -/
lemma three_miss_pairs_of_unequal_5 {T : Spc} (hT : Packing T) {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    {F1 F2 F3 : Finset Col7} {U1 U2 U3 : Blk}
    (hF1 : F1.card = 3) (hF2 : F2.card = 3) (hF3 : F3.card = 3)
    (hU1 : U1.card = 5) (hU2 : U2.card = 5) (hU3 : U3.card = 5)
    (hneq : ¬ (U1 = U2 ∧ U2 = U3)) :
    ∃ (i1 i2 i3 : Col7) (v1 v2 v3 : Pt),
      i1 ∈ F1 ∧ v1 ∈ U1 \ covV c i1 ∧
      i2 ∈ F2 ∧ v2 ∈ U2 \ covV c i2 ∧
      i3 ∈ F3 ∧ v3 ∈ U3 \ covV c i3 ∧
      (i1, v1) ≠ (i2, v2) ∧ (i1, v1) ≠ (i3, v3) ∧ (i2, v2) ≠ (i3, v3) := by
  let L := fun (F : Finset Col7) (U : Blk) =>
    F.biUnion fun i => (U \ covV c i).image fun v => (i, v)
  have hmemL : ∀ {F : Finset Col7} {U : Blk} {p : Col7 × Pt},
      p ∈ L F U ↔ p.1 ∈ F ∧ p.2 ∈ U \ covV c p.1 := fun {F U} {p} => by
    simp only [L, mem_biUnion, mem_image]
    constructor
    · rintro ⟨i, hiF, v, hv, hp⟩; subst hp; exact ⟨hiF, hv⟩
    · rintro ⟨hiF, hv⟩; exact ⟨p.1, hiF, p.2, hv, Prod.mk.eta⟩
  have hLcard : ∀ {F : Finset Col7} {U : Blk}, F.card = 3 → U.card = 5 → 2 ≤ (L F U).card := by
    intro F U hF hU
    have hcov_le1 : (F.filter fun i => U ⊆ covV c i).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      by_contra hne; exact at_most_one_cover_5 hT hc hpair hU hne (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hnc_ge2 : 2 ≤ (F.filter fun i => ¬ U ⊆ covV c i).card := by
      have hsp : (F.filter fun i => U ⊆ covV c i).card + (F.filter fun i => ¬ U ⊆ covV c i).card = F.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext i; simp only [mem_union, mem_filter]; tauto
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (F.filter fun i => ¬ U ⊆ covV c i).card)
    obtain ⟨va, hvaU, hvaC⟩ := not_subset.mp (mem_filter.mp ha).2
    obtain ⟨vb, hvbU, hvbC⟩ := not_subset.mp (mem_filter.mp hb).2
    have hsub : ({(a, va), (b, vb)} : Finset (Col7 × Pt)) ⊆ L F U := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hmemL.mpr ⟨(mem_filter.mp ha).1, mem_sdiff.mpr ⟨hvaU, hvaC⟩⟩
      · exact hmemL.mpr ⟨(mem_filter.mp hb).1, mem_sdiff.mpr ⟨hvbU, hvbC⟩⟩
    have hpne : (a, va) ≠ (b, vb) := fun h => hab (Prod.mk.inj h).1
    exact (card_pair hpne).symm.le.trans (card_le_card hsub)
  have hL1 := hLcard hF1 hU1
  have hL2 := hLcard hF2 hU2
  have hL3 := hLcard hF3 hU3
  -- Helper: three sets of size >= 2 have 3 distinct elements unless all equal of size 2
  by_cases h3distinct : ∃ p1 p2 p3 : Col7 × Pt,
      p1 ∈ L F1 U1 ∧ p2 ∈ L F2 U2 ∧ p3 ∈ L F3 U3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3
  · obtain ⟨⟨i1, v1⟩, ⟨i2, v2⟩, ⟨i3, v3⟩, h1, h2, h3, n12, n13, n23⟩ := h3distinct
    exact ⟨i1, i2, i3, v1, v2, v3, (hmemL.mp h1).1, (hmemL.mp h1).2,
      (hmemL.mp h2).1, (hmemL.mp h2).2, (hmemL.mp h3).1, (hmemL.mp h3).2, n12, n13, n23⟩
  exfalso
  -- Show L1 = L2 = L3 of size 2
  have hall_eq : (L F1 U1).card = 2 ∧ L F2 U2 = L F1 U1 ∧ L F3 U3 = L F1 U1 := by
    have no_gt2 : ∀ {A B C : Finset (Col7 × Pt)},
        2 ≤ A.card → 2 ≤ B.card → 3 ≤ C.card →
        ∃ a b c, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      intro A B C hA hB hC
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hb⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := B) (a := a); omega : 0 < (B.erase a).card)
      obtain ⟨c, hc⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter C {a, b}
        have hi : (C ∩ {a, b}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < (C \ {a, b}).card)
      exact ⟨a, b, c, ha, mem_of_mem_erase hb, (mem_sdiff.mp hc).1, (mem_erase.mp hb).1.symm,
        fun h => (mem_sdiff.mp hc).2 (by simp [h]), fun h => (mem_sdiff.mp hc).2 (by simp [h])⟩
    have hc1 : (L F1 U1).card = 2 := by
      by_contra hne; have h3 : 3 ≤ (L F1 U1).card := by omega
      obtain ⟨p2, p3, p1, h2, h3', h1, n23, n21, n31⟩ := no_gt2 hL2 hL3 h3
      exact h3distinct ⟨p1, p2, p3, h1, h2, h3', n21.symm, n31.symm, n23⟩
    have hc2 : (L F2 U2).card = 2 := by
      by_contra hne; have h3 : 3 ≤ (L F2 U2).card := by omega
      obtain ⟨p1, p3, p2, h1, h3', h2, n13, n12, n32⟩ := no_gt2 hL1 hL3 h3
      exact h3distinct ⟨p1, p2, p3, h1, h2, h3', n12, n13, n32.symm⟩
    have hc3 : (L F3 U3).card = 2 := by
      by_contra hne; have h3 : 3 ≤ (L F3 U3).card := by omega
      obtain ⟨p1, p2, p3, h1, h2, h3', n12, n13, n23⟩ := no_gt2 hL1 hL2 h3
      exact h3distinct ⟨p1, p2, p3, h1, h2, h3', n12, n13, n23⟩
    have eq_of_no3 : ∀ {A B C : Finset (Col7 × Pt)},
        A.card = 2 → B.card = 2 → C.card = 2 →
        (¬ ∃ a b c, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) → B = A := by
      intro A B C hA hB hC hno
      by_contra hBA
      obtain ⟨b, hbB, hbA⟩ := not_subset.mp fun hsub => hBA (eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨c, hc⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := C) (a := b); omega : 0 < (C.erase b).card)
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hcC : c ∈ C := mem_of_mem_erase hc
      obtain ⟨a, ha⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := A) (a := c); omega : 0 < (A.erase c).card)
      have hac : a ≠ c := (mem_erase.mp ha).1
      have haA : a ∈ A := mem_of_mem_erase ha
      have hab : a ≠ b := fun h => hbA (h ▸ haA)
      exact hno ⟨a, b, c, haA, hbB, hcC, hab, hac, hcb.symm⟩
    have h21 : L F2 U2 = L F1 U1 := eq_of_no3 hc1 hc2 hc3 h3distinct
    have h31 : L F3 U3 = L F1 U1 := eq_of_no3 hc1 hc3 hc2 fun ⟨a, c, b, ha, hc', hb, hac, hab, hcb⟩ =>
      h3distinct ⟨a, b, c, ha, hb, hc', hab, hac, hcb.symm⟩
    exact ⟨hc1, h21, h31⟩
  obtain ⟨hL1_2, hL2_eq, hL3_eq⟩ := hall_eq
  obtain ⟨⟨k1, v1⟩, ⟨k2, v2⟩, hpne, hL1_pair⟩ := card_eq_two.mp hL1_2
  -- Derive contradiction from any pair (Fa, Ua), (Fb, Ub) with Ua != Ub and L Fa Ua = L Fb Ub = {(k1,v1),(k2,v2)}
  have contra_pair : ∀ {Fa Fb : Finset Col7} {Ua Ub : Blk},
      Fa.card = 3 → Fb.card = 3 → Ua.card = 5 → Ub.card = 5 → Ua ≠ Ub →
      L Fa Ua = {(k1, v1), (k2, v2)} → L Fb Ub = {(k1, v1), (k2, v2)} → False := by
    intro Fa Fb Ua Ub hFa hFb hUa hUb hUab hLa hLb
    have hk1Fa : k1 ∈ Fa := (hmemL.mp (show (k1, v1) ∈ L Fa Ua by rw [hLa]; simp)).1
    have hk2Fa : k2 ∈ Fa := (hmemL.mp (show (k2, v2) ∈ L Fa Ua by rw [hLa]; simp)).1
    have hk1Fb : k1 ∈ Fb := (hmemL.mp (show (k1, v1) ∈ L Fb Ub by rw [hLb]; simp)).1
    have hk2Fb : k2 ∈ Fb := (hmemL.mp (show (k2, v2) ∈ L Fb Ub by rw [hLb]; simp)).1
    have hk12 : k1 ≠ k2 := by
      intro heq
      have h2 := card_erase_of_mem hk1Fa
      rw [hFa] at h2
      obtain ⟨j1, j2, hjne, hjeq⟩ := card_eq_two.mp h2
      have hcov : ∀ j ∈ Fa.erase k1, Ua ⊆ covV c j := fun j hj v hv => by
        by_contra hnc
        have hmem : (j, v) ∈ L Fa Ua := hmemL.mpr ⟨mem_of_mem_erase hj, mem_sdiff.mpr ⟨hv, hnc⟩⟩
        rw [hLa] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (mem_erase.mp hj).1 rfl
        · exact (mem_erase.mp hj).1 heq.symm
      exact at_most_one_cover_5 hT hc hpair hUa hjne
        (hcov j1 (by rw [hjeq]; simp)) (hcov j2 (by rw [hjeq]; simp))
    -- Extract j1 in Fa \ {k1, k2} and j2 in Fb \ {k1, k2} covering Ua and Ub
    have hFa_s : (Fa \ {k1, k2}).card = 1 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
        card_pair hk12, hFa]
    obtain ⟨ja, hja_eq⟩ := card_eq_one.mp hFa_s
    have hja_in : ja ∈ Fa \ {k1, k2} := by rw [hja_eq]; simp
    have hja_Fa : ja ∈ Fa := (mem_sdiff.mp hja_in).1
    have hja_ne1 : ja ≠ k1 := fun h => (mem_sdiff.mp hja_in).2 (by simp [h])
    have hja_ne2 : ja ≠ k2 := fun h => (mem_sdiff.mp hja_in).2 (by simp [h])
    have hja_cov : Ua ⊆ covV c ja := fun v hv => by
      by_contra hnc
      have hmem : (ja, v) ∈ L Fa Ua := hmemL.mpr ⟨hja_Fa, mem_sdiff.mpr ⟨hv, hnc⟩⟩
      rw [hLa] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩; exact hja_ne1 h; exact hja_ne2 h
    have hFb_s : (Fb \ {k1, k2}).card = 1 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
        card_pair hk12, hFb]
    obtain ⟨jb, hjb_eq⟩ := card_eq_one.mp hFb_s
    have hjb_in : jb ∈ Fb \ {k1, k2} := by rw [hjb_eq]; simp
    have hjb_Fb : jb ∈ Fb := (mem_sdiff.mp hjb_in).1
    have hjb_ne1 : jb ≠ k1 := fun h => (mem_sdiff.mp hjb_in).2 (by simp [h])
    have hjb_ne2 : jb ≠ k2 := fun h => (mem_sdiff.mp hjb_in).2 (by simp [h])
    have hjb_cov : Ub ⊆ covV c jb := fun v hv => by
      by_contra hnc
      have hmem : (jb, v) ∈ L Fb Ub := hmemL.mpr ⟨hjb_Fb, mem_sdiff.mpr ⟨hv, hnc⟩⟩
      rw [hLb] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩; exact hjb_ne1 h; exact hjb_ne2 h
    set Uab := Ua ∪ Ub
    have hUab_ge6 : 6 ≤ Uab.card := by
      by_contra hlt
      have hle : Uab.card ≤ 5 := by omega
      have h1 : Ua = Uab := eq_of_subset_of_card_le subset_union_left (by omega)
      have h2 : Ub = Uab := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hUab (h1.trans h2.symm)
    have hk1_miss : Uab \ covV c k1 ⊆ {v1} := fun v hv => by
      obtain ⟨hvU, hvC⟩ := mem_sdiff.mp hv
      rcases mem_union.mp hvU with hva | hvb
      · have hmem : (k1, v) ∈ L Fa Ua := hmemL.mpr ⟨hk1Fa, mem_sdiff.mpr ⟨hva, hvC⟩⟩
        rw [hLa] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨h, _⟩; simp; exact absurd h hk12
      · have hmem : (k1, v) ∈ L Fb Ub := hmemL.mpr ⟨hk1Fb, mem_sdiff.mpr ⟨hvb, hvC⟩⟩
        rw [hLb] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨h, _⟩; simp; exact absurd h hk12
    have hk2_miss : Uab \ covV c k2 ⊆ {v2} := fun v hv => by
      obtain ⟨hvU, hvC⟩ := mem_sdiff.mp hv
      rcases mem_union.mp hvU with hva | hvb
      · have hmem : (k2, v) ∈ L Fa Ua := hmemL.mpr ⟨hk2Fa, mem_sdiff.mpr ⟨hva, hvC⟩⟩
        rw [hLa] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h hk12.symm; simp
      · have hmem : (k2, v) ∈ L Fb Ub := hmemL.mpr ⟨hk2Fb, mem_sdiff.mpr ⟨hvb, hvC⟩⟩
        rw [hLb] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h hk12.symm; simp
    by_cases hv12 : v1 = v2
    · have hge5 : 5 ≤ (Uab.erase v1).card := by have := pred_card_le_card_erase (s := Uab) (a := v1); omega
      obtain ⟨X, hXsub, hX5⟩ := exists_subset_card_eq hge5
      have hX1 : X ⊆ covV c k1 := fun w hw => by
        by_contra hnc
        have := hk1_miss (mem_sdiff.mpr ⟨mem_of_mem_erase (hXsub hw), hnc⟩)
        exact (mem_erase.mp (hXsub hw)).1 (mem_singleton.mp this)
      have hX2 : X ⊆ covV c k2 := fun w hw => by
        by_contra hnc
        have := hk2_miss (mem_sdiff.mpr ⟨mem_of_mem_erase (hXsub hw), hnc⟩)
        exact (mem_erase.mp (hXsub hw)).1 ((mem_singleton.mp this).trans hv12.symm)
      exact at_most_one_cover_5 hT hc hpair hX5 hk12 hX1 hX2
    · by_cases hge7 : 7 ≤ Uab.card
      · have hge6 : 6 ≤ (Uab.erase v1).card := by have := pred_card_le_card_erase (s := Uab) (a := v1); omega
        obtain ⟨X, hXsub, hX6⟩ := exists_subset_card_eq hge6
        have hX1 : X ⊆ covV c k1 := fun w hw => by
          by_contra hnc
          have := hk1_miss (mem_sdiff.mpr ⟨mem_of_mem_erase (hXsub hw), hnc⟩)
          exact (mem_erase.mp (hXsub hw)).1 (mem_singleton.mp this)
        have hX2_miss : (X \ covV c k2).card ≤ 1 :=
          (card_le_card (fun w hw => hk2_miss (mem_sdiff.mpr ⟨mem_of_mem_erase (hXsub (mem_sdiff.mp hw).1), (mem_sdiff.mp hw).2⟩))).trans (by simp)
        have hle4 := no_eq6_and_ge5 hT hc hpair hX6 hk12 hX1
        have hsp := card_sdiff_add_card_inter X (covV c k2)
        omega
      · have hUab6 : Uab.card = 6 := by omega
        by_cases hjab : ja = jb
        · have hcov_all : Uab ⊆ covV c ja := union_subset hja_cov (hjab ▸ hjb_cov)
          have hle4 := no_eq6_and_ge5 hT hc hpair hUab6 hja_ne1 hcov_all
          have hmiss1 : (Uab \ covV c k1).card ≤ 1 := (card_le_card hk1_miss).trans (by simp)
          have hsp := card_sdiff_add_card_inter Uab (covV c k1)
          omega
        · -- 4 distinct colors {ja, jb, k1, k2}, each missing <= 1 of Uab (size 6): 48 <= 47!
          let S4 : Finset Col7 := {ja, jb, k1, k2}
          have hS4_card : S4.card = 4 := by
            rw [card_insert_of_notMem (by simp [hjab, hja_ne1, hja_ne2]),
              card_insert_of_notMem (by simp [hjb_ne1, hjb_ne2]), card_pair hk12]
          have hcost := sum_miss_cost_bound hT (c := c) S4 Uab
          have hsc := sum_colClass_le_two_mul hpair S4
          have hsm : ∑ i ∈ S4, (Uab \ covV c i).card ≤ 4 := by
            calc ∑ i ∈ S4, (Uab \ covV c i).card
                ≤ ∑ _i ∈ S4, 1 := sum_le_sum fun i hi => by
                  simp only [S4, mem_insert, mem_singleton] at hi
                  rcases hi with hi | hi | hi | hi
                  · rw [hi]
                    have hle : (Uab \ covV c ja).card ≤ (Uab \ Ua).card :=
                      card_le_card (sdiff_subset_sdiff Subset.rfl hja_cov)
                    rw [card_sdiff_of_subset subset_union_left] at hle; change (Uab \ covV c ja).card ≤ Uab.card - Ua.card at hle; omega
                  · rw [hi]
                    have hle : (Uab \ covV c jb).card ≤ (Uab \ Ub).card :=
                      card_le_card (sdiff_subset_sdiff Subset.rfl hjb_cov)
                    rw [card_sdiff_of_subset subset_union_right] at hle; change (Uab \ covV c jb).card ≤ Uab.card - Ub.card at hle; omega
                  · rw [hi]; exact (card_le_card hk1_miss).trans (by simp)
                  · rw [hi]; exact (card_le_card hk2_miss).trans (by simp)
              _ = 4 := by rw [sum_const, smul_eq_mul, hS4_card]
          rw [hS4_card, hUab6] at hcost; rw [hS4_card] at hsc
          have hch6 : Nat.choose 6 2 = 15 := by decide
          rw [hch6] at hcost
          omega
  by_cases h12 : U1 = U2
  · have h23 : U2 ≠ U3 := fun h => hneq ⟨h12, h⟩
    exact contra_pair hF2 hF3 hU2 hU3 h23 (hL2_eq.trans hL1_pair) (hL3_eq.trans hL1_pair)
  · exact contra_pair hF1 hF2 hU1 hU2 h12 hL1_pair (hL2_eq.trans hL1_pair)

/-- Elementary pair inequality helper. -/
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

set_option maxHeartbeats 800000 in
/-- Solves R = {y1, y2, y3} disjoint from tx when K3 is uncovered on R. -/
theorem solve_03_K3 {T : Spc} (hT : Packing T) {x y1 y2 y3 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    (hR_eq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, y2, y3})
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (hy1x : y1 ∈ pNbr T x) (hy2x : y2 ∈ pNbr T x) (hy3x : y3 ∈ pNbr T x)
    (hy12 : y2 ∈ pNbr T y1) (hy13 : y3 ∈ pNbr T y1) (hy23 : y3 ∈ pNbr T y2) :
    SaturatedRecovery T := by
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hR_eq]; simp)).2
  have hy2_m : y2 ≠ x ∧ d T y2 = 2 := (mem_filter.mp (show y2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hR_eq]; simp)).2
  have hy3_m : y3 ≠ x ∧ d T y3 = 2 := (mem_filter.mp (show y3 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hR_eq]; simp)).2
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hF1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hF2 : (freeC c y2).card = 5 := by have := card_freeC hc y2; omega
  have hF3 : (freeC c y3).card = 5 := by have := card_freeC hc y3; omega
  obtain ⟨c12, c13, c23, cx1, cx2, cx3,
    hc12, hc13, hc23, hcx1, hcx2, hcx3,
    hx12, hx13, hx23, hx1_12, hx1_13, h12_13,
    hx2_12, hx2_23, h12_23, hx3_13, hx3_23, h13_23⟩ :=
    list_edge_color_K4 hFx hF1 hF2 hF3
  let N0 : Col7 → Spc := fun _ => ∅
  have he1 : ({y1, y2} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
  let N1 := addEdge N0 c12 y1 y2
  have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) h12 hy12
    (mem_filter.mp (mem_inter.mp hc12).1).2 (mem_filter.mp (mem_inter.mp hc12).2).2
    (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
  have he2 : ({y1, y3} : Blk) ∉ usedEdges N1 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq h13 h23.symm h12) (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 c13 y1 y3
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 h13 hy13
    (mem_filter.mp (mem_inter.mp hc13).1).2 (mem_filter.mp (mem_inter.mp hc13).2).2
    (not_mem_usedV_addEdge (fun h => absurd h h12_13.symm) (not_mem_usedV_empty _ _))
    (not_mem_usedV_addEdge (fun h => absurd h h12_13.symm) (not_mem_usedV_empty _ _)) he2
  have he3 : ({y2, y3} : Blk) ∉ usedEdges N2 :=
    not_mem_usedEdges_addEdge (pair_ne_right_eq h23 h12.symm h13.symm)
      (not_mem_usedEdges_addEdge_of_not_mem ⟨h13.symm, h23.symm⟩ (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 c23 y2 y3
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 h23 hy23
    (mem_filter.mp (mem_inter.mp hc23).1).2 (mem_filter.mp (mem_inter.mp hc23).2).2
    (not_mem_usedV_addEdge (fun h => absurd h h13_23.symm) (not_mem_usedV_addEdge (fun h => absurd h h12_23.symm) (not_mem_usedV_empty _ _)))
    (not_mem_usedV_addEdge (fun h => absurd h h13_23.symm) (not_mem_usedV_addEdge (fun h => absurd h h12_23.symm) (not_mem_usedV_empty _ _))) he3
  have he4 : ({x, y1} : Blk) ∉ usedEdges N3 :=
    not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy2_m.1.symm, hy3_m.1.symm⟩
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hy3_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hy2_m.1.symm⟩ (not_mem_usedEdges_empty _)))
  let N4 := addEdge N3 cx1 x y1
  have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hy1_m.1.symm hy1x
    (mem_filter.mp (mem_inter.mp hcx1).1).2 (mem_filter.mp (mem_inter.mp hcx1).2).2
    (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1.symm, hy3_m.1.symm⟩) (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy3_m.1.symm⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy2_m.1.symm⟩) (not_mem_usedV_empty _ _))))
    (not_mem_usedV_addEdge (fun _ => ⟨h12, h13⟩) (not_mem_usedV_addEdge (fun h => absurd h hx1_13)
      (not_mem_usedV_addEdge (fun h => absurd h hx1_12) (not_mem_usedV_empty _ _)))) he4
  have he5 : ({x, y2} : Blk) ∉ usedEdges N4 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hy2_m.1.symm h12.symm hy1_m.1.symm)
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy2_m.1.symm, hy3_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hy3_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hy2_m.1.symm⟩ (not_mem_usedEdges_empty _))))
  let N5 := addEdge N4 cx2 x y2
  have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hy2_m.1.symm hy2x
    (mem_filter.mp (mem_inter.mp hcx2).1).2 (mem_filter.mp (mem_inter.mp hcx2).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hx12.symm) (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1.symm, hy3_m.1.symm⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy3_m.1.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy2_m.1.symm⟩) (not_mem_usedV_empty _ _)))))
    (not_mem_usedV_addEdge (fun h => absurd h hx12.symm) (not_mem_usedV_addEdge (fun h => absurd h hx2_23)
      (not_mem_usedV_addEdge (fun _ => ⟨h12.symm, h23⟩)
        (not_mem_usedV_addEdge (fun h => absurd h hx2_12) (not_mem_usedV_empty _ _))))) he5
  have he6 : ({x, y3} : Blk) ∉ usedEdges N5 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hy3_m.1.symm h23.symm hy2_m.1.symm)
      (not_mem_usedEdges_addEdge (pair_ne_left_eq hy3_m.1.symm h13.symm hy1_m.1.symm)
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy2_m.1.symm, hy3_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hy3_m.1.symm⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1.symm, hy2_m.1.symm⟩ (not_mem_usedEdges_empty _)))))
  let N6 := addEdge N5 cx3 x y3
  have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hy3_m.1.symm hy3x
    (mem_filter.mp (mem_inter.mp hcx3).1).2 (mem_filter.mp (mem_inter.mp hcx3).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hx23.symm) (not_mem_usedV_addEdge (fun h => absurd h hx13.symm)
      (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1.symm, hy3_m.1.symm⟩) (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy3_m.1.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy2_m.1.symm⟩) (not_mem_usedV_empty _ _))))))
    (not_mem_usedV_addEdge (fun h => absurd h hx23.symm) (not_mem_usedV_addEdge (fun h => absurd h hx13.symm)
      (not_mem_usedV_addEdge (fun h => absurd h hx3_23) (not_mem_usedV_addEdge (fun h => absurd h hx3_13)
        (not_mem_usedV_addEdge (fun _ => ⟨h13.symm, h23.symm⟩) (not_mem_usedV_empty _ _)))))) he6
  have hi1 : degN N1 y1 = degN N0 y1 + 1 ∧ degN N1 y2 = degN N0 y2 + 1 := degN_addEdge_inc N0 c12 he1
  have hi2 : degN N2 y1 = degN N1 y1 + 1 ∧ degN N2 y3 = degN N1 y3 + 1 := degN_addEdge_inc N1 c13 he2
  have hi3 : degN N3 y2 = degN N2 y2 + 1 ∧ degN N3 y3 = degN N2 y3 + 1 := degN_addEdge_inc N2 c23 he3
  have hi4 : degN N4 x = degN N3 x + 1 ∧ degN N4 y1 = degN N3 y1 + 1 := degN_addEdge_inc N3 cx1 he4
  have hi5 : degN N5 x = degN N4 x + 1 ∧ degN N5 y2 = degN N4 y2 + 1 := degN_addEdge_inc N4 cx2 he5
  have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 y3 = degN N5 y3 + 1 := degN_addEdge_inc N5 cx3 he6
  have hdx : 3 ≤ degN N6 x := by
    have g1 : degN N0 x ≤ degN N1 x := degN_addEdge_ge N0 c12 y1 y2 x; have g2 : degN N1 x ≤ degN N2 x := degN_addEdge_ge N1 c13 y1 y3 x
    have g3 : degN N2 x ≤ degN N3 x := degN_addEdge_ge N2 c23 y2 y3 x; omega
  have hdy1 : 3 ≤ degN N6 y1 := by
    have g3 : degN N2 y1 ≤ degN N3 y1 := degN_addEdge_ge N2 c23 y2 y3 y1; have g5 : degN N4 y1 ≤ degN N5 y1 := degN_addEdge_ge N4 cx2 x y2 y1
    have g6 : degN N5 y1 ≤ degN N6 y1 := degN_addEdge_ge N5 cx3 x y3 y1; omega
  have hdy2 : 3 ≤ degN N6 y2 := by
    have g2 : degN N1 y2 ≤ degN N2 y2 := degN_addEdge_ge N1 c13 y1 y3 y2; have g4 : degN N3 y2 ≤ degN N4 y2 := degN_addEdge_ge N3 cx1 x y1 y2
    have g6 : degN N5 y2 ≤ degN N6 y2 := degN_addEdge_ge N5 cx3 x y3 y2; omega
  have hdy3 : 3 ≤ degN N6 y3 := by
    have g1 : degN N0 y3 ≤ degN N1 y3 := degN_addEdge_ge N0 c12 y1 y2 y3; have g4 : degN N3 y3 ≤ degN N4 y3 := degN_addEdge_ge N3 cx1 x y1 y3
    have g5 : degN N4 y3 ≤ degN N5 y3 := degN_addEdge_ge N4 cx2 x y2 y3; omega
  have hused6_sub : ∀ i : Col7, usedV N6 i ⊆ {x, y1, y2, y3} :=
    usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
      (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
        (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _))))))
  let Fx' := (freeC c x) \ {cx1, cx2, cx3}
  have hFx'_3 : Fx'.card = 3 := by
    rw [card_sdiff_of_subset (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (mem_inter.mp hcx1).1
      · exact (mem_inter.mp hcx2).1
      · exact (mem_inter.mp hcx3).1),
      card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23, hFx]
  let Ux' := (pNbr T x) \ {y1, y2, y3}
  have hUx'_6 : Ux'.card = 6 := by
    have hUx9 := card_pNbr hT x; rw [hx] at hUx9
    rw [card_sdiff_of_subset (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption),
      card_insert_of_notMem (by simp [h12, h13]), card_pair h23]; omega
  have hUx_out : ∀ v ∈ Ux', v ∉ ({x, y1, y2, y3} : Blk) := fun v hv => by
    have hv1 := (mem_sdiff.mp hv).1; have hv2 := (mem_sdiff.mp hv).2
    have hvx : v ≠ x := (mem_filter.mp hv1).2.1
    simp only [mem_insert, mem_singleton] at hv2 ⊢; rintro (rfl | rfl | rfl | rfl) <;> [exact hvx rfl; exact hv2 (Or.inl rfl); exact hv2 (Or.inr (Or.inl rfl)); exact hv2 (Or.inr (Or.inr rfl))]
  have hM0 : ∑ i ∈ Fx', (Ux' ∩ usedV N6 i).card ≤ 2 := by
    have h0 : ∑ i ∈ Fx', (Ux' ∩ usedV N6 i).card = 0 := sum_eq_zero fun i _ => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact hUx_out v (mem_inter.mp hv).1 (hused6_sub i (mem_inter.mp hv).2)
    omega
  obtain ⟨_, _, _, _, _, _, hN7, hd7_x, hd7_le⟩ :=
    hall_star_6_3_1 hT hc hpair hN6 hFx'_3 hUx'_6.ge hM0
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hne1 : i ≠ cx1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hne2 : i ≠ cx2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have hne3 : i ≠ cx3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        exact not_mem_usedV_addEdge (fun h => absurd h hne3) (not_mem_usedV_addEdge (fun h => absurd h hne2)
          (not_mem_usedV_addEdge (fun h => absurd h hne1) (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1.symm, hy3_m.1.symm⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy3_m.1.symm⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, hy2_m.1.symm⟩) (not_mem_usedV_empty _ _))))))⟩)
      sdiff_subset
      (fun v hv => by
        have h4 := hUx_out v hv; simp only [mem_insert, mem_singleton] at h4; push Not at h4
        exact not_mem_usedEdges_addEdge_of_not_mem ⟨h4.1, h4.2.2.2⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨h4.1, h4.2.2.1⟩
            (not_mem_usedEdges_addEdge_of_not_mem ⟨h4.1, h4.2.1⟩
              (not_mem_usedEdges_addEdge_of_not_mem ⟨h4.2.2.1, h4.2.2.2⟩
                (not_mem_usedEdges_addEdge_of_not_mem ⟨h4.2.1, h4.2.2.2⟩
                  (not_mem_usedEdges_addEdge_of_not_mem ⟨h4.2.1, h4.2.2.1⟩ (not_mem_usedEdges_empty _)))))))
  change degN _ x = degN N6 x + 1 at hd7_x
  change ∀ w, degN N6 w ≤ degN _ w at hd7_le
  refine recovery_of_compat7 hT hx huniq hc hN7 (by omega) fun y hyd => ?_
  have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
  have hyR : y ∈ ({y1, y2, y3} : Blk) := hR_eq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
  simp only [mem_insert, mem_singleton] at hyR
  rcases hyR with hy | hy | hy <;> rw [hy]
  · exact hdy1.trans (hd7_le y1)
  · exact hdy2.trans (hd7_le y2)
  · exact hdy3.trans (hd7_le y3)

set_option maxHeartbeats 800000 in
private lemma solve_03_P3 {T : Spc} (hT : Packing T) {x a b z0 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {a, b, z0})
    (hab : a ≠ b) (had : a ≠ z0) (hbd : b ≠ z0)
    (hax : a ∈ pNbr T x) (hbx : b ∈ pNbr T x) (hdx : z0 ∈ pNbr T x)
    (hab_p : b ∈ pNbr T a) (had_p : z0 ∈ pNbr T a) (hbd_np : z0 ∉ pNbr T b) :
    SaturatedRecovery T := by
  have ha_m : a ≠ x ∧ d T a = 2 := (mem_filter.mp (show a ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hb_m : b ≠ x ∧ d T b = 2 := (mem_filter.mp (show b ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hd_m : z0 ≠ x ∧ d T z0 = 2 := (mem_filter.mp (show z0 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFa : (freeC c a).card = 5 := by have := card_freeC hc a; omega
  have hFb : (freeC c b).card = 5 := by have := card_freeC hc b; omega
  have hFd : (freeC c z0).card = 5 := by have := card_freeC hc z0; omega
  have hAB : 3 ≤ (freeC c a ∩ freeC c b).card := by have := inter_card_ge_of_univ7 (A := freeC c a) (B := freeC c b); omega
  have hAD : 3 ≤ (freeC c a ∩ freeC c z0).card := by have := inter_card_ge_of_univ7 (A := freeC c a) (B := freeC c z0); omega
  have hxA : 4 ≤ (freeC c x ∩ freeC c a).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c a); omega
  have hxB : 4 ≤ (freeC c x ∩ freeC c b).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c b); omega
  have hxD : 4 ≤ (freeC c x ∩ freeC c z0).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z0); omega
  obtain ⟨cab, hcab⟩ := card_pos.mp (by omega : 0 < (freeC c a ∩ freeC c b).card)
  obtain ⟨cad, hcad⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c a ∩ freeC c z0) (a := cab); omega : 0 < ((freeC c a ∩ freeC c z0).erase cab).card)
  have hcad_ne : cad ≠ cab := (mem_erase.mp hcad).1
  have hcad_in : cad ∈ freeC c a ∩ freeC c z0 := mem_of_mem_erase hcad
  obtain ⟨cxa, hcxa⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c a) {cab, cad}
    have hi : ((freeC c x ∩ freeC c a) ∩ {cab, cad}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c a) \ {cab, cad}).card)
  have hcxa_in : cxa ∈ freeC c x ∩ freeC c a := (mem_sdiff.mp hcxa).1
  have hcxa_ab : cxa ≠ cab := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
  have hcxa_ad : cxa ≠ cad := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
  obtain ⟨cxb, hcxb⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b) {cab, cxa}
    have hi : ((freeC c x ∩ freeC c b) ∩ {cab, cxa}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c b) \ {cab, cxa}).card)
  have hcxb_in : cxb ∈ freeC c x ∩ freeC c b := (mem_sdiff.mp hcxb).1
  have hcxb_ab : cxb ≠ cab := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
  have hcxb_xa : cxb ≠ cxa := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
  obtain ⟨cxd, hcxd⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z0) {cad, cxa, cxb}
    have h3 : ({cad, cxa, cxb} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have hi : ((freeC c x ∩ freeC c z0) ∩ {cad, cxa, cxb}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
    omega : 0 < ((freeC c x ∩ freeC c z0) \ {cad, cxa, cxb}).card)
  have hcxd_in : cxd ∈ freeC c x ∩ freeC c z0 := (mem_sdiff.mp hcxd).1
  have hcxd_ad : cxd ≠ cad := fun h => (mem_sdiff.mp hcxd).2 (by simp [h])
  have hcxd_xa : cxd ≠ cxa := fun h => (mem_sdiff.mp hcxd).2 (by simp [h])
  have hcxd_xb : cxd ≠ cxb := fun h => (mem_sdiff.mp hcxd).2 (by simp [h])
  let N0 : Col7 → Spc := fun _ => ∅
  have he1 : ({a, b} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
  let N1 := addEdge N0 cab a b
  have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hab hab_p
    (mem_filter.mp (mem_inter.mp hcab).1).2 (mem_filter.mp (mem_inter.mp hcab).2).2
    (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
  have he2 : ({a, z0} : Blk) ∉ usedEdges N1 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq had hbd.symm hab) (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 cad a z0
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 had had_p
    (mem_filter.mp (mem_inter.mp hcad_in).1).2 (mem_filter.mp (mem_inter.mp hcad_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcad_ne) (not_mem_usedV_empty _ _))
    (not_mem_usedV_addEdge (fun h => absurd h hcad_ne) (not_mem_usedV_empty _ _)) he2
  have he3 : ({x, a} : Blk) ∉ usedEdges N2 :=
    not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hd_m.1.symm⟩
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb_m.1.symm⟩ (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 cxa x a
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 ha_m.1.symm hax
    (mem_filter.mp (mem_inter.mp hcxa_in).1).2 (mem_filter.mp (mem_inter.mp hcxa_in).2).2
    (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hd_m.1.symm⟩) (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb_m.1.symm⟩) (not_mem_usedV_empty _ _)))
    (not_mem_usedV_addEdge (fun h => absurd h hcxa_ad) (not_mem_usedV_addEdge (fun h => absurd h hcxa_ab) (not_mem_usedV_empty _ _))) he3
  have he4 : ({x, b} : Blk) ∉ usedEdges N3 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hb_m.1.symm hab.symm ha_m.1.symm)
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hd_m.1.symm⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb_m.1.symm⟩ (not_mem_usedEdges_empty _)))
  let N4 := addEdge N3 cxb x b
  have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hb_m.1.symm hbx
    (mem_filter.mp (mem_inter.mp hcxb_in).1).2 (mem_filter.mp (mem_inter.mp hcxb_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcxb_xa) (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hd_m.1.symm⟩)
      (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb_m.1.symm⟩) (not_mem_usedV_empty _ _))))
    (not_mem_usedV_addEdge (fun h => absurd h hcxb_xa) (not_mem_usedV_addEdge (fun _ => ⟨hab.symm, hbd⟩)
      (not_mem_usedV_addEdge (fun h => absurd h hcxb_ab) (not_mem_usedV_empty _ _)))) he4
  have he5 : ({x, z0} : Blk) ∉ usedEdges N4 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hd_m.1.symm hbd.symm hb_m.1.symm)
      (not_mem_usedEdges_addEdge (pair_ne_left_eq hd_m.1.symm had.symm ha_m.1.symm)
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hd_m.1.symm⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb_m.1.symm⟩ (not_mem_usedEdges_empty _))))
  let N5 := addEdge N4 cxd x z0
  have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hd_m.1.symm hdx
    (mem_filter.mp (mem_inter.mp hcxd_in).1).2 (mem_filter.mp (mem_inter.mp hcxd_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcxd_xb) (not_mem_usedV_addEdge (fun h => absurd h hcxd_xa)
      (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hd_m.1.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb_m.1.symm⟩) (not_mem_usedV_empty _ _)))))
    (not_mem_usedV_addEdge (fun h => absurd h hcxd_xb) (not_mem_usedV_addEdge (fun h => absurd h hcxd_xa)
      (not_mem_usedV_addEdge (fun h => absurd h hcxd_ad)
        (not_mem_usedV_addEdge (fun _ => ⟨had.symm, hbd.symm⟩) (not_mem_usedV_empty _ _))))) he5
  have hi1 : degN N1 a = degN N0 a + 1 ∧ degN N1 b = degN N0 b + 1 := degN_addEdge_inc N0 cab he1
  have hi2 : degN N2 a = degN N1 a + 1 ∧ degN N2 z0 = degN N1 z0 + 1 := degN_addEdge_inc N1 cad he2
  have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 a = degN N2 a + 1 := degN_addEdge_inc N2 cxa he3
  have hi4 : degN N4 x = degN N3 x + 1 ∧ degN N4 b = degN N3 b + 1 := degN_addEdge_inc N3 cxb he4
  have hi5 : degN N5 x = degN N4 x + 1 ∧ degN N5 z0 = degN N4 z0 + 1 := degN_addEdge_inc N4 cxd he5
  have hd5_x : 3 ≤ degN N5 x := by
    have g1 : degN N0 x ≤ degN N1 x := degN_addEdge_ge N0 cab a b x; have g2 : degN N1 x ≤ degN N2 x := degN_addEdge_ge N1 cad a z0 x; omega
  have hd5_a : 3 ≤ degN N5 a := by
    have g4 : degN N3 a ≤ degN N4 a := degN_addEdge_ge N3 cxb x b a; have g5 : degN N4 a ≤ degN N5 a := degN_addEdge_ge N4 cxd x z0 a; omega
  have hd5_b : 2 ≤ degN N5 b := by
    have g2 : degN N1 b ≤ degN N2 b := degN_addEdge_ge N1 cad a z0 b; have g3 : degN N2 b ≤ degN N3 b := degN_addEdge_ge N2 cxa x a b
    have g5 : degN N4 b ≤ degN N5 b := degN_addEdge_ge N4 cxd x z0 b; omega
  have hd5_d : 2 ≤ degN N5 z0 := by
    have g1 : degN N0 z0 ≤ degN N1 z0 := degN_addEdge_ge N0 cab a b z0; have g3 : degN N2 z0 ≤ degN N3 z0 := degN_addEdge_ge N2 cxa x a z0
    have g4 : degN N3 z0 ≤ degN N4 z0 := degN_addEdge_ge N3 cxb x b z0; omega
  have hused5_sub : ∀ i : Col7, usedV N5 i ⊆ {x, a, b, z0} :=
    usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
      (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
        (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _)))))
  have hnot_in_N5 : ∀ u v : Pt, v ∉ ({x, a, b, z0} : Blk) → ({u, v} : Blk) ∉ usedEdges N5 := fun u v hv => by
    simp only [mem_insert, mem_singleton] at hv; push Not at hv
    exact not_mem_usedEdges_addEdge_of_not_mem ⟨hv.1, hv.2.2.2⟩
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hv.1, hv.2.2.1⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hv.1, hv.2.1⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨hv.2.1, hv.2.2.2⟩
            (not_mem_usedEdges_addEdge_of_not_mem ⟨hv.2.1, hv.2.2.1⟩ (not_mem_usedEdges_empty _)))))
  have hdb_np : b ∉ pNbr T z0 := fun h => hbd_np (pNbr_symm h)
  -- Step 1: b (5_3_1, M = 0)
  let Fb' := (freeC c b) \ {cab, cxb}
  have hFb' : Fb'.card = 3 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hcab).2; exact (mem_inter.mp hcxb_in).2),
      card_pair hcxb_ab.symm, hFb]
  let Ub' := (pNbr T b) \ {x, a}
  have hUb' : Ub'.card = 5 := by
    have h7 := card_pNbr hT b; rw [hb_m.2] at h7
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hbx; exact pNbr_symm hab_p),
      card_pair ha_m.1.symm]; omega
  have hUb_disj : ∀ v ∈ Ub', v ∉ ({x, a, b, z0} : Blk) := fun v hv => by
    have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
    simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
    rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact h2.2 rfl; exact (mem_filter.mp h1).2.1 rfl; exact hbd_np h1
  have hMb : ∑ i ∈ Fb', (Ub' ∩ usedV N5 i).card ≤ 1 := by
    have h0 : ∑ i ∈ Fb', (Ub' ∩ usedV N5 i).card = 0 := sum_eq_zero fun i _ => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact hUb_disj v (mem_inter.mp hv).1 (hused5_sub i (mem_inter.mp hv).2)
    omega
  obtain ⟨Kb, fb, _, hKb1, hfbU, _, hN6, hd6_b, hd6_le⟩ :=
    hall_star_5_3_1 hT hc hpair hN5 hFb' hUb'.ge hMb
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have h1 : i ≠ cab := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        have h2 : i ≠ cxb := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        exact not_mem_usedV_addEdge (fun _ => ⟨hb_m.1, hbd⟩) (not_mem_usedV_addEdge (fun h => absurd h h2)
          (not_mem_usedV_addEdge (fun _ => ⟨hb_m.1, hab.symm⟩) (not_mem_usedV_addEdge (fun _ => ⟨hab.symm, hbd⟩)
            (not_mem_usedV_addEdge (fun h => absurd h h1) (not_mem_usedV_empty _ _)))))⟩)
      sdiff_subset (fun v hv => hnot_in_N5 b v (hUb_disj v hv))
  let N6 := addStar N5 b Kb fb
  change degN N6 b = degN N5 b + 1 at hd6_b
  change ∀ w, degN N5 w ≤ degN N6 w at hd6_le
  -- Step 2: z0 (5_3_1, M <= 1)
  let Fd' := (freeC c z0) \ {cad, cxd}
  have hFd' : Fd'.card = 3 := by
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hcad_in).2; exact (mem_inter.mp hcxd_in).2),
      card_pair hcxd_ad.symm, hFd]
  let Ud' := (pNbr T z0) \ {x, a}
  have hUd' : Ud'.card = 5 := by
    have h7 := card_pNbr hT z0; rw [hd_m.2] at h7
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hdx; exact pNbr_symm had_p),
      card_pair ha_m.1.symm]; omega
  have hUd_disj : ∀ v ∈ Ud', v ∉ ({x, a, b, z0} : Blk) := fun v hv => by
    have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
    simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
    rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact h2.2 rfl; exact hdb_np h1; exact (mem_filter.mp h1).2.1 rfl
  have hMd : ∑ i ∈ Fd', (Ud' ∩ usedV N6 i).card ≤ 1 := by
    have hst : ∑ i ∈ Fd', (Ud' ∩ usedV N6 i).card ≤ (∑ i ∈ Fd', (Ud' ∩ usedV N5 i).card) + Kb.card := sum_inter_usedV_addStar_le N5 (fun h => hUd_disj b h (by simp)) Kb fb Fd'
    have h0 : ∑ i ∈ Fd', (Ud' ∩ usedV N5 i).card = 0 := sum_eq_zero fun i _ => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact hUd_disj v (mem_inter.mp hv).1 (hused5_sub i (mem_inter.mp hv).2)
    omega
  obtain ⟨Kd, fd, _, hKd1, hfdU, _, hN7, hd7_d, hd7_le⟩ :=
    hall_star_5_3_1 hT hc hpair hN6 hFd' hUd'.ge hMd
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hnot5 : z0 ∉ usedV N5 i := by
          have h1 : i ≠ cad := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have h2 : i ≠ cxd := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          exact not_mem_usedV_addEdge (fun h => absurd h h2) (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1, hbd.symm⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1, had.symm⟩) (not_mem_usedV_addEdge (fun h => absurd h h1)
              (not_mem_usedV_addEdge (fun _ => ⟨had.symm, hbd.symm⟩) (not_mem_usedV_empty _ _)))))
        rw [usedV_addStar]; split_ifs with hiK
        · simp only [mem_insert, not_or]
          exact ⟨hbd.symm, fun h => hUb_disj z0 (h ▸ (hfbU i hiK).1) (by simp), hnot5⟩
        · exact hnot5⟩)
      sdiff_subset
      (fun v hv he => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
        change ({z0, v} : Blk) ∈ addStar N5 b Kb fb j at hj
        rw [addStar] at hj; split_ifs at hj with hjK
        · rcases mem_insert.mp hj with heq | hj5
          · have : z0 ∈ ({b, fb j} : Blk) := heq ▸ by simp
            rcases mem_insert.mp this with h | h; exact hbd h.symm; exact hUb_disj z0 (mem_singleton.mp h ▸ (hfbU j hjK).1) (by simp)
          · exact hnot_in_N5 z0 v (hUd_disj v hv) (mem_biUnion.mpr ⟨j, mem_univ _, hj5⟩)
        · exact hnot_in_N5 z0 v (hUd_disj v hv) (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
  let N7 := addStar N6 z0 Kd fd
  change degN N7 z0 = degN N6 z0 + 1 at hd7_d
  change ∀ w, degN N6 w ≤ degN N7 w at hd7_le
  -- Step 3: x (6_3_1, M <= 2)
  let Fx' := (freeC c x) \ {cxa, cxb, cxd}
  have hFx' : Fx'.card = 3 := by
    rw [card_sdiff_of_subset (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (mem_inter.mp hcxa_in).1
      · exact (mem_inter.mp hcxb_in).1
      · exact (mem_inter.mp hcxd_in).1),
      card_insert_of_notMem (by simp [hcxb_xa.symm, hcxd_xa.symm]), card_pair hcxd_xb.symm, hFx]
  let Ux' := (pNbr T x) \ {a, b, z0}
  have hUx' : Ux'.card = 6 := by
    have h9 := card_pNbr hT x; rw [hx] at h9
    rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption),
      card_insert_of_notMem (by simp [hab, had]), card_pair hbd]; omega
  have hUx_disj : ∀ v ∈ Ux', v ∉ ({x, a, b, z0} : Blk) := fun v hv => by
    have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
    have hvx : v ≠ x := (mem_filter.mp h1).2.1
    simp only [mem_insert, mem_singleton] at h2 ⊢; rintro (rfl | rfl | rfl | rfl) <;> [exact hvx rfl; exact h2 (Or.inl rfl); exact h2 (Or.inr (Or.inl rfl)); exact h2 (Or.inr (Or.inr rfl))]
  have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N7 i).card ≤ 2 := by
    have h2 : ∑ i ∈ Fx', (Ux' ∩ usedV N7 i).card ≤ (∑ i ∈ Fx', (Ux' ∩ usedV N6 i).card) + Kd.card := sum_inter_usedV_addStar_le N6 (fun h => hUx_disj z0 h (by simp)) Kd fd Fx'
    have h1 : ∑ i ∈ Fx', (Ux' ∩ usedV N6 i).card ≤ (∑ i ∈ Fx', (Ux' ∩ usedV N5 i).card) + Kb.card := sum_inter_usedV_addStar_le N5 (fun h => hUx_disj b h (by simp)) Kb fb Fx'
    have h0 : ∑ i ∈ Fx', (Ux' ∩ usedV N5 i).card = 0 := sum_eq_zero fun i _ => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact hUx_disj v (mem_inter.mp hv).1 (hused5_sub i (mem_inter.mp hv).2)
    omega
  obtain ⟨_, _, _, _, _, _, hN8, hd8_x, hd8_le⟩ :=
    hall_star_6_3_1 hT hc hpair hN7 hFx' hUx'.ge hMx
      (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
        have hnot5 : x ∉ usedV N5 i := by
          have h1 : i ≠ cxa := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have h2 : i ≠ cxb := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have h3 : i ≠ cxd := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          exact not_mem_usedV_addEdge (fun h => absurd h h3) (not_mem_usedV_addEdge (fun h => absurd h h2)
            (not_mem_usedV_addEdge (fun h => absurd h h1) (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hd_m.1.symm⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb_m.1.symm⟩) (not_mem_usedV_empty _ _)))))
        have hnot6 : x ∉ usedV N6 i := by
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨hb_m.1.symm, fun h => hUb_disj x (h ▸ (hfbU i hiK).1) (by simp), hnot5⟩
          · exact hnot5
        rw [usedV_addStar]; split_ifs with hiK
        · simp only [mem_insert, not_or]; exact ⟨hd_m.1.symm, fun h => hUd_disj x (h ▸ (hfdU i hiK).1) (by simp), hnot6⟩
        · exact hnot6⟩)
      sdiff_subset
      (fun v hv he => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
        have not6 : ({x, v} : Blk) ∉ N6 j := fun hj6 => by
          change ({x, v} : Blk) ∈ addStar N5 b Kb fb j at hj6
          rw [addStar] at hj6; split_ifs at hj6 with hiK
          · rcases mem_insert.mp hj6 with heq | hj5
            · have : x ∈ ({b, fb j} : Blk) := heq ▸ by simp
              rcases mem_insert.mp this with h | h; exact hb_m.1 h.symm; exact hUb_disj x (mem_singleton.mp h ▸ (hfbU j hiK).1) (by simp)
            · exact hnot_in_N5 x v (hUx_disj v hv) (mem_biUnion.mpr ⟨j, mem_univ _, hj5⟩)
          · exact hnot_in_N5 x v (hUx_disj v hv) (mem_biUnion.mpr ⟨j, mem_univ _, hj6⟩)
        change ({x, v} : Blk) ∈ addStar N6 z0 Kd fd j at hj
        rw [addStar] at hj; split_ifs at hj with hiK
        · rcases mem_insert.mp hj with heq | hj6
          · have : x ∈ ({z0, fd j} : Blk) := heq ▸ by simp
            rcases mem_insert.mp this with h | h; exact hd_m.1 h.symm; exact hUd_disj x (mem_singleton.mp h ▸ (hfdU j hiK).1) (by simp)
          · exact not6 hj6
        · exact not6 hj)
  have hd7_x : 3 ≤ degN N7 x := by have := hd6_le x; have := hd7_le x; omega
  change degN _ x = degN N7 x + 1 at hd8_x
  change ∀ w, degN N7 w ≤ degN _ w at hd8_le
  refine recovery_of_compat7 hT hx huniq hc hN8 (by omega) fun y hyd => ?_
  have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
  have hyR : y ∈ ({a, b, z0} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
  simp only [mem_insert, mem_singleton] at hyR
  rcases hyR with hy | hy | hy <;> rw [hy]
  · exact hd5_a.trans ((hd6_le a).trans ((hd7_le a).trans (hd8_le a)))
  · exact (by omega : 3 ≤ degN N6 b).trans ((hd7_le b).trans (hd8_le b))
  · exact (by have := hd6_le z0; omega : 3 ≤ degN N7 z0).trans (hd8_le z0)

set_option maxHeartbeats 1200000 in
private lemma solve_03_e1 {T : Spc} (hT : Packing T) {x a b z0 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    (hReq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {a, b, z0})
    (hab : a ≠ b) (had : a ≠ z0) (hbd : b ≠ z0)
    (hax : a ∈ pNbr T x) (hbx : b ∈ pNbr T x) (hdx : z0 ∈ pNbr T x)
    (hab_p : b ∈ pNbr T a) (had_np : z0 ∉ pNbr T a) (hbd_np : z0 ∉ pNbr T b)
    {c0 : Col7} (hc0_sing : (colClass c c0).card ≤ 1) (hx0 : x ∈ uncV c c0)
    (h0_in : (a ∈ uncV c c0 ∧ b ∈ uncV c c0) ∨ (a ∉ uncV c c0 ∧ b ∈ uncV c c0 ∧ z0 ∈ uncV c c0)) :
    SaturatedRecovery T := by
  have ha_m : a ≠ x ∧ d T a = 2 := (mem_filter.mp (show a ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hb_m : b ≠ x ∧ d T b = 2 := (mem_filter.mp (show b ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hd_m : z0 ≠ x ∧ d T z0 = 2 := (mem_filter.mp (show z0 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hReq]; simp)).2
  have hda_np : a ∉ pNbr T z0 := fun h => had_np (pNbr_symm h)
  have hdb_np : b ∉ pNbr T z0 := fun h => hbd_np (pNbr_symm h)
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hFa : (freeC c a).card = 5 := by have := card_freeC hc a; omega
  have hFb : (freeC c b).card = 5 := by have := card_freeC hc b; omega
  have hFd : (freeC c z0).card = 5 := by have := card_freeC hc z0; omega
  have hAB : 3 ≤ (freeC c a ∩ freeC c b).card := by have := inter_card_ge_of_univ7 (A := freeC c a) (B := freeC c b); omega
  have hxA : 4 ≤ (freeC c x ∩ freeC c a).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c a); omega
  have hxB : 4 ≤ (freeC c x ∩ freeC c b).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c b); omega
  have hxD : 4 ≤ (freeC c x ∩ freeC c z0).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c z0); omega
  obtain ⟨cab, hcab⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c a ∩ freeC c b) (a := c0); omega : 0 < ((freeC c a ∩ freeC c b).erase c0).card)
  have hcab_0 : cab ≠ c0 := (mem_erase.mp hcab).1
  have hcab_in : cab ∈ freeC c a ∩ freeC c b := mem_of_mem_erase hcab
  obtain ⟨cxa, hcxa⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c a) {c0, cab}
    have hi : ((freeC c x ∩ freeC c a) ∩ {c0, cab}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c a) \ {c0, cab}).card)
  have hcxa_in : cxa ∈ freeC c x ∩ freeC c a := (mem_sdiff.mp hcxa).1
  have hcxa_0 : cxa ≠ c0 := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
  have hcxa_ab : cxa ≠ cab := fun h => (mem_sdiff.mp hcxa).2 (by simp [h])
  obtain ⟨cxb, hcxb⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b) {c0, cab, cxa}
    have h3 : ({c0, cab, cxa} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have hi : ((freeC c x ∩ freeC c b) ∩ {c0, cab, cxa}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
    omega : 0 < ((freeC c x ∩ freeC c b) \ {c0, cab, cxa}).card)
  have hcxb_in : cxb ∈ freeC c x ∩ freeC c b := (mem_sdiff.mp hcxb).1
  have hcxb_0 : cxb ≠ c0 := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
  have hcxb_ab : cxb ≠ cab := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
  have hcxb_xa : cxb ≠ cxa := fun h => (mem_sdiff.mp hcxb).2 (by simp [h])
  obtain ⟨cxd, hcxd⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c z0) {c0, cxa, cxb}
    have h3 : ({c0, cxa, cxb} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have hi : ((freeC c x ∩ freeC c z0) ∩ {c0, cxa, cxb}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
    omega : 0 < ((freeC c x ∩ freeC c z0) \ {c0, cxa, cxb}).card)
  have hcxd_in : cxd ∈ freeC c x ∩ freeC c z0 := (mem_sdiff.mp hcxd).1
  have hcxd_0 : cxd ≠ c0 := fun h => (mem_sdiff.mp hcxd).2 (by simp [h])
  have hcxd_xa : cxd ≠ cxa := fun h => (mem_sdiff.mp hcxd).2 (by simp [h])
  have hcxd_xb : cxd ≠ cxb := fun h => (mem_sdiff.mp hcxd).2 (by simp [h])
  let N0 : Col7 → Spc := fun _ => ∅
  have he1 : ({a, b} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
  let N1 := addEdge N0 cab a b
  have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hab hab_p
    (mem_filter.mp (mem_inter.mp hcab_in).1).2 (mem_filter.mp (mem_inter.mp hcab_in).2).2
    (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
  have he2 : ({x, a} : Blk) ∉ usedEdges N1 :=
    not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb_m.1.symm⟩ (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 cxa x a
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 ha_m.1.symm hax
    (mem_filter.mp (mem_inter.mp hcxa_in).1).2 (mem_filter.mp (mem_inter.mp hcxa_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcxa_ab) (not_mem_usedV_empty _ _))
    (not_mem_usedV_addEdge (fun h => absurd h hcxa_ab) (not_mem_usedV_empty _ _)) he2
  have he3 : ({x, b} : Blk) ∉ usedEdges N2 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hb_m.1.symm hab.symm ha_m.1.symm)
      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb_m.1.symm⟩ (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 cxb x b
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hb_m.1.symm hbx
    (mem_filter.mp (mem_inter.mp hcxb_in).1).2 (mem_filter.mp (mem_inter.mp hcxb_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcxb_xa) (not_mem_usedV_addEdge (fun h => absurd h hcxb_ab) (not_mem_usedV_empty _ _)))
    (not_mem_usedV_addEdge (fun h => absurd h hcxb_xa) (not_mem_usedV_addEdge (fun h => absurd h hcxb_ab) (not_mem_usedV_empty _ _))) he3
  have he4 : ({x, z0} : Blk) ∉ usedEdges N3 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hd_m.1.symm hbd.symm hb_m.1.symm)
      (not_mem_usedEdges_addEdge (pair_ne_left_eq hd_m.1.symm had.symm ha_m.1.symm)
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb_m.1.symm⟩ (not_mem_usedEdges_empty _)))
  let N4 := addEdge N3 cxd x z0
  have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hd_m.1.symm hdx
    (mem_filter.mp (mem_inter.mp hcxd_in).1).2 (mem_filter.mp (mem_inter.mp hcxd_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcxd_xb) (not_mem_usedV_addEdge (fun h => absurd h hcxd_xa)
      (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb_m.1.symm⟩) (not_mem_usedV_empty _ _))))
    (not_mem_usedV_addEdge (fun h => absurd h hcxd_xb) (not_mem_usedV_addEdge (fun h => absurd h hcxd_xa)
      (not_mem_usedV_addEdge (fun _ => ⟨had.symm, hbd.symm⟩) (not_mem_usedV_empty _ _)))) he4
  have hi1 : degN N1 a = degN N0 a + 1 ∧ degN N1 b = degN N0 b + 1 := degN_addEdge_inc N0 cab he1
  have hi2 : degN N2 x = degN N1 x + 1 ∧ degN N2 a = degN N1 a + 1 := degN_addEdge_inc N1 cxa he2
  have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 b = degN N2 b + 1 := degN_addEdge_inc N2 cxb he3
  have hi4 : degN N4 x = degN N3 x + 1 ∧ degN N4 z0 = degN N3 z0 + 1 := degN_addEdge_inc N3 cxd he4
  have hd4_x : 3 ≤ degN N4 x := by
    have g1 : degN N0 x ≤ degN N1 x := degN_addEdge_ge N0 cab a b x; omega
  have hd4_a : 2 ≤ degN N4 a := by
    have g3 : degN N2 a ≤ degN N3 a := degN_addEdge_ge N2 cxb x b a; have g4 : degN N3 a ≤ degN N4 a := degN_addEdge_ge N3 cxd x z0 a; omega
  have hd4_b : 2 ≤ degN N4 b := by
    have g2 : degN N1 b ≤ degN N2 b := degN_addEdge_ge N1 cxa x a b; have g4 : degN N3 b ≤ degN N4 b := degN_addEdge_ge N3 cxd x z0 b; omega
  have hd4_d : 1 ≤ degN N4 z0 := by omega
  have hused4_sub : ∀ i : Col7, usedV N4 i ⊆ {x, a, b, z0} :=
    usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
      (usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _))))
  have hused4_c0 : usedV N4 c0 = ∅ := by
    rw [usedV_addEdge, if_neg hcxd_0.symm, usedV_addEdge, if_neg hcxb_0.symm,
      usedV_addEdge, if_neg hcxa_0.symm, usedV_addEdge, if_neg hcab_0.symm, usedV_empty]
  have hs_not_N4 : ∀ u s : Pt, s ∉ ({x, a, b, z0} : Blk) → ({u, s} : Blk) ∉ usedEdges N4 := fun u s hs => by
    simp only [mem_insert, mem_singleton] at hs; push Not at hs
    exact not_mem_usedEdges_addEdge_of_not_mem ⟨hs.1, hs.2.2.2⟩
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hs.1, hs.2.2.1⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hs.1, hs.2.1⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨hs.2.1, hs.2.2.1⟩ (not_mem_usedEdges_empty _))))
  have hH0_ge9 : 9 ≤ (uncV c c0).card := by
    have hc3 := (card_covV_le hT c c0).trans (by omega : 3 * (colClass c c0).card ≤ 3)
    have hsp := card_sdiff_add_card_inter (univ : Blk) (covV c c0)
    rw [univ_inter] at hsp; have hu12 : (univ : Blk).card = 12 := by simp
    change 9 ≤ (univ \ covV c c0).card; omega
  let S0 := (uncV c c0) \ {x, a, b, z0}
  have hS0_ge5 : 5 ≤ S0.card := by
    have hs := card_sdiff_add_card_inter (uncV c c0) {x, a, b, z0}
    change S0.card + (uncV c c0 ∩ {x, a, b, z0}).card = (uncV c c0).card at hs
    have h4 : ({x, a, b, z0} : Blk).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)
    have hi : (uncV c c0 ∩ {x, a, b, z0}).card ≤ 4 := (card_le_card inter_subset_right).trans h4
    omega
  have hS0_disj : ∀ s ∈ S0, s ∉ ({x, a, b, z0} : Blk) := fun s hs => (mem_sdiff.mp hs).2
  rcases h0_in with ⟨ha0, hb0⟩ | ⟨ha0, hb0, hd0⟩
  · -- Subcase 1a: a, b in uncV c c0! Match {a, s1}, {b, s2}, {x, s3} in c0; finish z0 via hall_star_6_3_2_zero!
    have hpa : 2 ≤ (pNbr T a ∩ S0).card := by
      have := card_pNbr_inter_ge hT (u := a) (S0 := S0) (A := {z0})
        (disjoint_singleton_right.mpr fun h => hS0_disj z0 h (by simp))
        (fun h => hS0_disj a h (by simp)) (by simp [had]) (by intro w hw; rw [mem_singleton.mp hw]; exact had_np)
      rw [card_singleton, ha_m.2] at this; omega
    have hpb : 2 ≤ (pNbr T b ∩ S0).card := by
      have := card_pNbr_inter_ge hT (u := b) (S0 := S0) (A := {z0})
        (disjoint_singleton_right.mpr fun h => hS0_disj z0 h (by simp))
        (fun h => hS0_disj b h (by simp)) (by simp [hbd]) (by intro w hw; rw [mem_singleton.mp hw]; exact hbd_np)
      rw [card_singleton, hb_m.2] at this; omega
    have hpx : 3 ≤ (pNbr T x ∩ S0).card := by
      have := card_pNbr_inter_ge hT (u := x) (S0 := S0) (A := ∅)
        (disjoint_empty_right _) (fun h => hS0_disj x h (by simp)) (by simp) (by simp)
      rw [card_empty, hx] at this; omega
    obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T a ∩ S0).card)
    obtain ⟨s2, hs2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T b ∩ S0) (a := s1); omega : 0 < ((pNbr T b ∩ S0).erase s1).card)
    have hs21 : s2 ≠ s1 := (mem_erase.mp hs2).1
    have hs2_in : s2 ∈ pNbr T b ∩ S0 := mem_of_mem_erase hs2
    obtain ⟨s3, hs3⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s1, s2}
      have hi : ((pNbr T x ∩ S0) ∩ {s1, s2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((pNbr T x ∩ S0) \ {s1, s2}).card)
    have hs3_in : s3 ∈ pNbr T x ∩ S0 := (mem_sdiff.mp hs3).1
    have hs31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
    have hs32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
    have hs1_out := hS0_disj s1 (mem_inter.mp hs1).2
    have hs2_out := hS0_disj s2 (mem_inter.mp hs2_in).2
    have hs3_out := hS0_disj s3 (mem_inter.mp hs3_in).2
    have he5 : ({a, s1} : Blk) ∉ usedEdges N4 := hs_not_N4 a s1 hs1_out
    let N5 := addEdge N4 c0 a s1
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4
      (fun h => hs1_out (by simp [h.symm])) (mem_inter.mp hs1).1 ha0 (mem_sdiff.mp (mem_inter.mp hs1).2).1
      (by rw [hused4_c0]; simp) (by rw [hused4_c0]; simp) he5
    have he6 : ({b, s2} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs2_out (by simp [h]), hs21⟩ (hs_not_N4 b s2 hs2_out)
    let N6 := addEdge N5 c0 b s2
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5
      (fun h => hs2_out (by simp [h.symm])) (mem_inter.mp hs2_in).1 hb0 (mem_sdiff.mp (mem_inter.mp hs2_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hab.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused4_c0]; simp))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs2_out (by simp [h]), hs21⟩) (by rw [hused4_c0]; simp)) he6
    have he7 : ({x, s3} : Blk) ∉ usedEdges N6 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), hs32⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), hs31⟩ (hs_not_N4 x s3 hs3_out))
    let N7 := addEdge N6 c0 x s3
    have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6
      (fun h => hs3_out (by simp [h.symm])) (mem_inter.mp hs3_in).1 hx0 (mem_sdiff.mp (mem_inter.mp hs3_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hb_m.1.symm, fun h => hs2_out (by simp [h])⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused4_c0]; simp)))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), hs32⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), hs31⟩) (by rw [hused4_c0]; simp))) he7
    have hi5 : degN N5 a = degN N4 a + 1 ∧ degN N5 s1 = degN N4 s1 + 1 := degN_addEdge_inc N4 c0 he5
    have hi6 : degN N6 b = degN N5 b + 1 ∧ degN N6 s2 = degN N5 s2 + 1 := degN_addEdge_inc N5 c0 he6
    have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 s3 = degN N6 s3 + 1 := degN_addEdge_inc N6 c0 he7
    have hused7_ne0 : ∀ i : Col7, i ≠ c0 → usedV N7 i = usedV N4 i := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0]
    have hFd_ge3 : 3 ≤ (((freeC c z0).erase cxd).erase c0).card := by
      have h1 := card_erase_of_mem (mem_inter.mp hcxd_in).2
      have h2 := pred_card_le_card_erase (s := (freeC c z0).erase cxd) (a := c0)
      omega
    obtain ⟨Fd', hFd'_sub, hFd'_3⟩ := exists_subset_card_eq hFd_ge3
    let Ud' := (pNbr T z0).erase x
    have hUd'_6 : Ud'.card = 6 := by
      have h7 := card_pNbr hT z0; rw [hd_m.2] at h7
      rw [card_erase_of_mem (pNbr_symm hdx)]; omega
    have hUd_disj : ∀ v ∈ Ud', v ∉ ({x, a, b, z0} : Blk) := fun v hv => by
      have hvx := (mem_erase.mp hv).1; have hvin := mem_of_mem_erase hv
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl); exact hvx rfl; exact hda_np hvin; exact hdb_np hvin; exact (mem_filter.mp hvin).2.1 rfl
    have hM0 : ∑ i ∈ Fd', (Ud' ∩ usedV N7 i).card = 0 := sum_eq_zero fun i hi => by
      have hi0 : i ≠ c0 := (mem_erase.mp (hFd'_sub hi)).1
      rw [hused7_ne0 i hi0, card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact hUd_disj v (mem_inter.mp hv).1 (hused4_sub i (mem_inter.mp hv).2)
    obtain ⟨_, _, _, _, _, _, hN8, hd8_d, hd8_le⟩ :=
      hall_star_6_3_2_zero hT hc hpair hN7 hFd'_3 hUd'_6.ge hM0
        (fun i hi => by
          have hi0 : i ≠ c0 := (mem_erase.mp (hFd'_sub hi)).1
          have hixd : i ≠ cxd := (mem_erase.mp (mem_of_mem_erase (hFd'_sub hi))).1
          refine ⟨(mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (hFd'_sub hi)))).2, ?_⟩
          rw [hused7_ne0 i hi0]
          exact not_mem_usedV_addEdge (fun h => absurd h hixd) (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1, hbd.symm⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1, had.symm⟩) (not_mem_usedV_addEdge (fun _ => ⟨had.symm, hbd.symm⟩) (not_mem_usedV_empty _ _)))))
        (erase_subset x _)
        (fun v hv =>
          not_mem_usedEdges_addEdge_of_left_not_mem ⟨hd_m.1, fun h => hs3_out (by simp [h])⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hbd.symm, fun h => hs2_out (by simp [h])⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨had.symm, fun h => hs1_out (by simp [h])⟩ (hs_not_N4 z0 v (hUd_disj v hv)))))
    have hd7_x : 4 ≤ degN N7 x := by
      have g5 : degN N4 x ≤ degN N5 x := degN_addEdge_ge N4 c0 a s1 x; have g6 : degN N5 x ≤ degN N6 x := degN_addEdge_ge N5 c0 b s2 x; omega
    have hd7_a : 3 ≤ degN N7 a := by
      have g6 : degN N5 a ≤ degN N6 a := degN_addEdge_ge N5 c0 b s2 a; have g7 : degN N6 a ≤ degN N7 a := degN_addEdge_ge N6 c0 x s3 a; omega
    have hd7_b : 3 ≤ degN N7 b := by
      have g5 : degN N4 b ≤ degN N5 b := degN_addEdge_ge N4 c0 a s1 b; have g7 : degN N6 b ≤ degN N7 b := degN_addEdge_ge N6 c0 x s3 b; omega
    have hd7_d : 1 ≤ degN N7 z0 := by
      have g5 : degN N4 z0 ≤ degN N5 z0 := degN_addEdge_ge N4 c0 a s1 z0; have g6 : degN N5 z0 ≤ degN N6 z0 := degN_addEdge_ge N5 c0 b s2 z0
      have g7 : degN N6 z0 ≤ degN N7 z0 := degN_addEdge_ge N6 c0 x s3 z0; omega
    change degN _ z0 = degN N7 z0 + 2 at hd8_d
    change ∀ w, degN N7 w ≤ degN _ w at hd8_le
    refine recovery_of_compat7 hT hx huniq hc hN8 (by have := hd8_le x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({a, b, z0} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · exact hd7_a.trans (hd8_le a)
    · exact hd7_b.trans (hd8_le b)
    · omega
  · -- Subcase 1b: a not in uncV c c0, b, z0 in uncV c c0!
    have hS0_ge6 : 6 ≤ S0.card := by
      have hsub : uncV c c0 ∩ {x, a, b, z0} ⊆ {x, b, z0} := fun w hw => by
        obtain ⟨hw0, hw4⟩ := mem_inter.mp hw
        simp only [mem_insert, mem_singleton] at hw4 ⊢
        rcases hw4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hw0 ha0
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have h3 : ({x, b, z0} : Blk).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      have hi : (uncV c c0 ∩ {x, a, b, z0}).card ≤ 3 := (card_le_card hsub).trans h3
      have hs := card_sdiff_add_card_inter (uncV c c0) {x, a, b, z0}
      change S0.card + (uncV c c0 ∩ {x, a, b, z0}).card = (uncV c c0).card at hs; omega
    have hpb : 3 ≤ (pNbr T b ∩ S0).card := by
      have := card_pNbr_inter_ge hT (u := b) (S0 := S0) (A := {z0})
        (disjoint_singleton_right.mpr fun h => hS0_disj z0 h (by simp))
        (fun h => hS0_disj b h (by simp)) (by simp [hbd]) (by intro w hw; rw [mem_singleton.mp hw]; exact hbd_np)
      rw [card_singleton, hb_m.2] at this; omega
    have hpd : 4 ≤ (pNbr T z0 ∩ S0).card := by
      have := card_pNbr_inter_ge hT (u := z0) (S0 := S0) (A := {a, b})
        (disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
          have h1 := hS0_disj w (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
          rcases mem_insert.mp h2 with rfl | h2'; exact h1 (by simp); exact h1 (by simp [mem_singleton.mp h2'])))
        (fun h => hS0_disj z0 h (by simp)) (by simp [had.symm, hbd.symm])
        (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hda_np; exact hdb_np)
      rw [card_pair hab, hd_m.2] at this; omega
    have hpx : 4 ≤ (pNbr T x ∩ S0).card := by
      have := card_pNbr_inter_ge hT (u := x) (S0 := S0) (A := ∅)
        (disjoint_empty_right _) (fun h => hS0_disj x h (by simp)) (by simp) (by simp)
      rw [card_empty, hx] at this; omega
    obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T b ∩ S0).card)
    obtain ⟨s2, hs2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T z0 ∩ S0) (a := s1); omega : 0 < ((pNbr T z0 ∩ S0).erase s1).card)
    have hs21 : s2 ≠ s1 := (mem_erase.mp hs2).1
    have hs2_in : s2 ∈ pNbr T z0 ∩ S0 := mem_of_mem_erase hs2
    obtain ⟨s3, hs3⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s1, s2}
      have hi : ((pNbr T x ∩ S0) ∩ {s1, s2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((pNbr T x ∩ S0) \ {s1, s2}).card)
    have hs3_in : s3 ∈ pNbr T x ∩ S0 := (mem_sdiff.mp hs3).1
    have hs31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
    have hs32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
    have hs1_out := hS0_disj s1 (mem_inter.mp hs1).2
    have hs2_out := hS0_disj s2 (mem_inter.mp hs2_in).2
    have hs3_out := hS0_disj s3 (mem_inter.mp hs3_in).2
    have he5 : ({b, s1} : Blk) ∉ usedEdges N4 := hs_not_N4 b s1 hs1_out
    let N5 := addEdge N4 c0 b s1
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4
      (fun h => hs1_out (by simp [h.symm])) (mem_inter.mp hs1).1 hb0 (mem_sdiff.mp (mem_inter.mp hs1).2).1
      (by rw [hused4_c0]; simp) (by rw [hused4_c0]; simp) he5
    have he6 : ({z0, s2} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs2_out (by simp [h]), hs21⟩ (hs_not_N4 z0 s2 hs2_out)
    let N6 := addEdge N5 c0 z0 s2
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5
      (fun h => hs2_out (by simp [h.symm])) (mem_inter.mp hs2_in).1 hd0 (mem_sdiff.mp (mem_inter.mp hs2_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hbd.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused4_c0]; simp))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs2_out (by simp [h]), hs21⟩) (by rw [hused4_c0]; simp)) he6
    have he7 : ({x, s3} : Blk) ∉ usedEdges N6 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), hs32⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), hs31⟩ (hs_not_N4 x s3 hs3_out))
    let N7 := addEdge N6 c0 x s3
    have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6
      (fun h => hs3_out (by simp [h.symm])) (mem_inter.mp hs3_in).1 hx0 (mem_sdiff.mp (mem_inter.mp hs3_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1.symm, fun h => hs2_out (by simp [h])⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hb_m.1.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused4_c0]; simp)))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), hs32⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), hs31⟩) (by rw [hused4_c0]; simp))) he7
    have hi5 : degN N5 b = degN N4 b + 1 ∧ degN N5 s1 = degN N4 s1 + 1 := degN_addEdge_inc N4 c0 he5
    have hi6 : degN N6 z0 = degN N5 z0 + 1 ∧ degN N6 s2 = degN N5 s2 + 1 := degN_addEdge_inc N5 c0 he6
    have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 s3 = degN N6 s3 + 1 := degN_addEdge_inc N6 c0 he7
    have hused7_ne0 : ∀ i : Col7, i ≠ c0 → usedV N7 i = usedV N4 i := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0]
    let Fa' := (freeC c a) \ {cab, cxa}
    have hFa' : Fa'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact (mem_inter.mp hcab_in).1; exact (mem_inter.mp hcxa_in).2),
        card_pair hcxa_ab.symm, hFa]
    let Ua' := (pNbr T a) \ {x, b}
    have hUa' : Ua'.card = 5 := by
      have h7 := card_pNbr hT a; rw [ha_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hax; exact hab_p),
        card_pair hb_m.1.symm]; omega
    have hUa_disj : ∀ v ∈ Ua', v ∉ ({x, a, b, z0} : Blk) := fun v hv => by
      have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact (mem_filter.mp h1).2.1 rfl; exact h2.2 rfl; exact had_np h1
    have hMa : ∑ i ∈ Fa', (Ua' ∩ usedV N7 i).card ≤ 1 := by
      have h0 : ∑ i ∈ Fa', (Ua' ∩ usedV N7 i).card = 0 := sum_eq_zero fun i hi => by
        have hi0 : i ≠ c0 := fun h => ha0 (h ▸ (mem_filter.mp (mem_sdiff.mp hi).1).2)
        rw [hused7_ne0 i hi0, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv; exact hUa_disj v (mem_inter.mp hv).1 (hused4_sub i (mem_inter.mp hv).2)
      omega
    obtain ⟨Ka, fa, _, hKa1, hfaU, _, hN8, hd8_a, hd8_le⟩ :=
      hall_star_5_3_1 hT hc hpair hN7 hFa' hUa'.ge hMa
        (fun i hi => by
          have hi0 : i ≠ c0 := fun h => ha0 (h ▸ (mem_filter.mp (mem_sdiff.mp hi).1).2)
          have hiab : i ≠ cab := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hixa : i ≠ cxa := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          refine ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, ?_⟩
          rw [hused7_ne0 i hi0]
          exact not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, had⟩) (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, hab⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hixa) (not_mem_usedV_addEdge (fun h => absurd h hiab) (not_mem_usedV_empty _ _)))))
        sdiff_subset
        (fun v hv =>
          not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, fun h => hs3_out (by simp [h])⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨had, fun h => hs2_out (by simp [h])⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab, fun h => hs1_out (by simp [h])⟩ (hs_not_N4 a v (hUa_disj v hv)))))
    let N8 := addStar N7 a Ka fa
    change degN N8 a = degN N7 a + 1 at hd8_a
    change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
    let Fd' := (freeC c z0) \ {c0, cxd}
    have hFd' : Fd'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, hd0⟩; exact (mem_inter.mp hcxd_in).2),
        card_pair hcxd_0.symm, hFd]
    let Ud' := (pNbr T z0) \ {x, s2}
    have hUd' : Ud'.card = 5 := by
      have h7 := card_pNbr hT z0; rw [hd_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hdx; exact (mem_inter.mp hs2_in).1),
        card_pair (fun h => hs2_out (by simp [h.symm]))]; omega
    have hUd_disj : ∀ v ∈ Ud', v ∉ ({x, a, b, z0} : Blk) := fun v hv => by
      have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact hda_np h1; exact hdb_np h1; exact (mem_filter.mp h1).2.1 rfl
    have hMd : ∑ i ∈ Fd', (Ud' ∩ usedV N8 i).card ≤ 1 := by
      have h1 : ∑ i ∈ Fd', (Ud' ∩ usedV N8 i).card ≤ (∑ i ∈ Fd', (Ud' ∩ usedV N7 i).card) + Ka.card := sum_inter_usedV_addStar_le N7 (fun h => hUd_disj a h (by simp)) Ka fa Fd'
      have h0 : ∑ i ∈ Fd', (Ud' ∩ usedV N7 i).card = 0 := sum_eq_zero fun i hi => by
        have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        rw [hused7_ne0 i hi0, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv; exact hUd_disj v (mem_inter.mp hv).1 (hused4_sub i (mem_inter.mp hv).2)
      omega
    obtain ⟨_, _, _, _, _, _, hN9, hd9_d, hd9_le⟩ :=
      hall_star_5_3_1 hT hc hpair hN8 hFd' hUd'.ge hMd
        (fun i hi => by
          have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hixd : i ≠ cxd := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          refine ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, ?_⟩
          have hdnot7 : z0 ∉ usedV N7 i := by
            rw [hused7_ne0 i hi0]
            exact not_mem_usedV_addEdge (fun h => absurd h hixd) (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1, hbd.symm⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hd_m.1, had.symm⟩) (not_mem_usedV_addEdge (fun _ => ⟨had.symm, hbd.symm⟩) (not_mem_usedV_empty _ _))))
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨had.symm, fun h => hUa_disj z0 (h ▸ (hfaU i hiK).1) (by simp), hdnot7⟩
          · exact hdnot7)
        sdiff_subset
        (fun v hv he => by
          have hvs2 : v ≠ s2 := fun h => (mem_sdiff.mp hv).2 (by simp [h])
          have hnot7 : ({z0, v} : Blk) ∉ usedEdges N7 :=
            not_mem_usedEdges_addEdge_of_left_not_mem ⟨hd_m.1, fun h => hs3_out (by simp [h])⟩
              (not_mem_usedEdges_addEdge (pair_ne_of_not_eq (fun h => hUd_disj v hv (by simp [h]))
                (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hvs2 h; exact hs2_out (by simp [h.symm])))
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hbd.symm, fun h => hs1_out (by simp [h])⟩ (hs_not_N4 z0 v (hUd_disj v hv))))
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
          change ({z0, v} : Blk) ∈ addStar N7 a Ka fa j at hj
          rw [addStar] at hj; split_ifs at hj with hiK
          · rcases mem_insert.mp hj with heq | hj7
            · have : z0 ∈ ({a, fa j} : Blk) := heq ▸ by simp
              rcases mem_insert.mp this with h | h; exact had h.symm; exact hUa_disj z0 (mem_singleton.mp h ▸ (hfaU j hiK).1) (by simp)
            · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, hj7⟩)
          · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
    have hd7_x : 4 ≤ degN N7 x := by
      have g5 : degN N4 x ≤ degN N5 x := degN_addEdge_ge N4 c0 b s1 x; have g6 : degN N5 x ≤ degN N6 x := degN_addEdge_ge N5 c0 z0 s2 x; omega
    have hd7_a : 2 ≤ degN N7 a := by
      have g5 : degN N4 a ≤ degN N5 a := degN_addEdge_ge N4 c0 b s1 a; have g6 : degN N5 a ≤ degN N6 a := degN_addEdge_ge N5 c0 z0 s2 a
      have g7 : degN N6 a ≤ degN N7 a := degN_addEdge_ge N6 c0 x s3 a; omega
    have hd7_b : 3 ≤ degN N7 b := by
      have g6 : degN N5 b ≤ degN N6 b := degN_addEdge_ge N5 c0 z0 s2 b; have g7 : degN N6 b ≤ degN N7 b := degN_addEdge_ge N6 c0 x s3 b; omega
    have hd7_d : 2 ≤ degN N7 z0 := by
      have g5 : degN N4 z0 ≤ degN N5 z0 := degN_addEdge_ge N4 c0 b s1 z0; have g7 : degN N6 z0 ≤ degN N7 z0 := degN_addEdge_ge N6 c0 x s3 z0; omega
    have hd8_d : 2 ≤ degN N8 z0 := by have := hd8_le z0; omega
    change degN _ z0 = degN N8 z0 + 1 at hd9_d
    change ∀ w, degN N8 w ≤ degN _ w at hd9_le
    refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hd8_le x; have := hd9_le x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({a, b, z0} : Blk) := hReq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · exact (by omega : 3 ≤ degN N8 a).trans (hd9_le a)
    · exact hd7_b.trans ((hd8_le b).trans (hd9_le b))
    · omega

set_option maxHeartbeats 1600000 in
private lemma solve_03_e0 {T : Spc} (hT : Packing T) {x y1 y2 y3 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    (hR_eq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, y2, y3})
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (hy1x : y1 ∈ pNbr T x) (hy2x : y2 ∈ pNbr T x) (hy3x : y3 ∈ pNbr T x)
    (h12p : y2 ∉ pNbr T y1) (h13p : y3 ∉ pNbr T y1) (h23p : y3 ∉ pNbr T y2)
    {c0 : Col7} (hc0_sing : (colClass c c0).card ≤ 1)
    (hx0 : x ∈ uncV c c0) (hy10 : y1 ∈ uncV c c0) (hy20 : y2 ∈ uncV c c0) :
    SaturatedRecovery T := by
  have hy1_m : y1 ≠ x ∧ d T y1 = 2 := (mem_filter.mp (show y1 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hR_eq]; simp)).2
  have hy2_m : y2 ≠ x ∧ d T y2 = 2 := (mem_filter.mp (show y2 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hR_eq]; simp)).2
  have hy3_m : y3 ≠ x ∧ d T y3 = 2 := (mem_filter.mp (show y3 ∈ univ.filter (fun y => y ≠ x ∧ d T y = 2) by rw [hR_eq]; simp)).2
  have h21p : y1 ∉ pNbr T y2 := fun h => h12p (pNbr_symm h)
  have h31p : y1 ∉ pNbr T y3 := fun h => h13p (pNbr_symm h)
  have h32p : y2 ∉ pNbr T y3 := fun h => h23p (pNbr_symm h)
  have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
  have hF1 : (freeC c y1).card = 5 := by have := card_freeC hc y1; omega
  have hF2 : (freeC c y2).card = 5 := by have := card_freeC hc y2; omega
  have hF3 : (freeC c y3).card = 5 := by have := card_freeC hc y3; omega
  have hx1c : 4 ≤ (freeC c x ∩ freeC c y1).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y1); omega
  have hx2c : 4 ≤ (freeC c x ∩ freeC c y2).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y2); omega
  have hx3c : 4 ≤ (freeC c x ∩ freeC c y3).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c y3); omega
  obtain ⟨cx1, hcx1⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := freeC c x ∩ freeC c y1) (a := c0); omega : 0 < ((freeC c x ∩ freeC c y1).erase c0).card)
  have hcx1_0 : cx1 ≠ c0 := (mem_erase.mp hcx1).1
  have hcx1_in : cx1 ∈ freeC c x ∩ freeC c y1 := mem_of_mem_erase hcx1
  obtain ⟨cx2, hcx2⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c y2) {c0, cx1}
    have hi : ((freeC c x ∩ freeC c y2) ∩ {c0, cx1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega : 0 < ((freeC c x ∩ freeC c y2) \ {c0, cx1}).card)
  have hcx2_in : cx2 ∈ freeC c x ∩ freeC c y2 := (mem_sdiff.mp hcx2).1
  have hcx2_0 : cx2 ≠ c0 := fun h => (mem_sdiff.mp hcx2).2 (by simp [h])
  have hcx2_1 : cx2 ≠ cx1 := fun h => (mem_sdiff.mp hcx2).2 (by simp [h])
  obtain ⟨cx3, hcx3⟩ := card_pos.mp (by
    have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c y3) {c0, cx1, cx2}
    have h3 : ({c0, cx1, cx2} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    have hi : ((freeC c x ∩ freeC c y3) ∩ {c0, cx1, cx2}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
    omega : 0 < ((freeC c x ∩ freeC c y3) \ {c0, cx1, cx2}).card)
  have hcx3_in : cx3 ∈ freeC c x ∩ freeC c y3 := (mem_sdiff.mp hcx3).1
  have hcx3_0 : cx3 ≠ c0 := fun h => (mem_sdiff.mp hcx3).2 (by simp [h])
  have hcx3_1 : cx3 ≠ cx1 := fun h => (mem_sdiff.mp hcx3).2 (by simp [h])
  have hcx3_2 : cx3 ≠ cx2 := fun h => (mem_sdiff.mp hcx3).2 (by simp [h])
  let N0 : Col7 → Spc := fun _ => ∅
  have he1 : ({x, y1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
  let N1 := addEdge N0 cx1 x y1
  have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hy1_m.1.symm hy1x
    (mem_filter.mp (mem_inter.mp hcx1_in).1).2 (mem_filter.mp (mem_inter.mp hcx1_in).2).2
    (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
  have he2 : ({x, y2} : Blk) ∉ usedEdges N1 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hy2_m.1.symm h12.symm hy1_m.1.symm) (not_mem_usedEdges_empty _)
  let N2 := addEdge N1 cx2 x y2
  have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hy2_m.1.symm hy2x
    (mem_filter.mp (mem_inter.mp hcx2_in).1).2 (mem_filter.mp (mem_inter.mp hcx2_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcx2_1) (not_mem_usedV_empty _ _))
    (not_mem_usedV_addEdge (fun h => absurd h hcx2_1) (not_mem_usedV_empty _ _)) he2
  have he3 : ({x, y3} : Blk) ∉ usedEdges N2 :=
    not_mem_usedEdges_addEdge (pair_ne_left_eq hy3_m.1.symm h23.symm hy2_m.1.symm)
      (not_mem_usedEdges_addEdge (pair_ne_left_eq hy3_m.1.symm h13.symm hy1_m.1.symm) (not_mem_usedEdges_empty _))
  let N3 := addEdge N2 cx3 x y3
  have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hy3_m.1.symm hy3x
    (mem_filter.mp (mem_inter.mp hcx3_in).1).2 (mem_filter.mp (mem_inter.mp hcx3_in).2).2
    (not_mem_usedV_addEdge (fun h => absurd h hcx3_2) (not_mem_usedV_addEdge (fun h => absurd h hcx3_1) (not_mem_usedV_empty _ _)))
    (not_mem_usedV_addEdge (fun h => absurd h hcx3_2) (not_mem_usedV_addEdge (fun h => absurd h hcx3_1) (not_mem_usedV_empty _ _))) he3
  have hi1 : degN N1 x = degN N0 x + 1 ∧ degN N1 y1 = degN N0 y1 + 1 := degN_addEdge_inc N0 cx1 he1
  have hi2 : degN N2 x = degN N1 x + 1 ∧ degN N2 y2 = degN N1 y2 + 1 := degN_addEdge_inc N1 cx2 he2
  have hi3 : degN N3 x = degN N2 x + 1 ∧ degN N3 y3 = degN N2 y3 + 1 := degN_addEdge_inc N2 cx3 he3
  have hd3_x : 3 ≤ degN N3 x := by omega
  have hd3_y1 : 1 ≤ degN N3 y1 := by
    have g2 : degN N1 y1 ≤ degN N2 y1 := degN_addEdge_ge N1 cx2 x y2 y1; have g3 : degN N2 y1 ≤ degN N3 y1 := degN_addEdge_ge N2 cx3 x y3 y1; omega
  have hd3_y2 : 1 ≤ degN N3 y2 := by
    have g3 : degN N2 y2 ≤ degN N3 y2 := degN_addEdge_ge N2 cx3 x y3 y2; omega
  have hd3_y3 : 1 ≤ degN N3 y3 := by omega
  have hused3_sub : ∀ i : Col7, usedV N3 i ⊆ {x, y1, y2, y3} :=
    usedV_addEdge_sub (by simp) (by simp) (usedV_addEdge_sub (by simp) (by simp)
      (usedV_addEdge_sub (by simp) (by simp) (usedV_empty_sub _)))
  have hused3_c0 : usedV N3 c0 = ∅ := by
    rw [usedV_addEdge, if_neg hcx3_0.symm, usedV_addEdge, if_neg hcx2_0.symm, usedV_addEdge, if_neg hcx1_0.symm, usedV_empty]
  have hs_not_N3 : ∀ u s : Pt, s ∉ ({x, y1, y2, y3} : Blk) → ({u, s} : Blk) ∉ usedEdges N3 := fun u s hs => by
    simp only [mem_insert, mem_singleton] at hs; push Not at hs
    exact not_mem_usedEdges_addEdge_of_not_mem ⟨hs.1, hs.2.2.2⟩
      (not_mem_usedEdges_addEdge_of_not_mem ⟨hs.1, hs.2.2.1⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨hs.1, hs.2.1⟩ (not_mem_usedEdges_empty _)))
  have hH0_ge9 : 9 ≤ (uncV c c0).card := by
    have hc3 := (card_covV_le hT c c0).trans (by omega : 3 * (colClass c c0).card ≤ 3)
    have hsp := card_sdiff_add_card_inter (univ : Blk) (covV c c0)
    rw [univ_inter] at hsp; have hu12 : (univ : Blk).card = 12 := by simp
    change 9 ≤ (univ \ covV c c0).card; omega
  let S0 := (uncV c c0) \ {x, y1, y2, y3}
  have hS0_ge5 : 5 ≤ S0.card := by
    have hs := card_sdiff_add_card_inter (uncV c c0) {x, y1, y2, y3}
    change S0.card + (uncV c c0 ∩ {x, y1, y2, y3}).card = (uncV c c0).card at hs
    have h4 : ({x, y1, y2, y3} : Blk).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)
    have hi : (uncV c c0 ∩ {x, y1, y2, y3}).card ≤ 4 := (card_le_card inter_subset_right).trans h4
    omega
  have hS0_disj : ∀ s ∈ S0, s ∉ ({x, y1, y2, y3} : Blk) := fun s hs => (mem_sdiff.mp hs).2
  have hpy1 : S0.card - 2 ≤ (pNbr T y1 ∩ S0).card := by
    have := card_pNbr_inter_ge hT (u := y1) (S0 := S0) (A := {y2, y3})
      (disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
        have h1 := hS0_disj w (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
        rcases mem_insert.mp h2 with rfl | h2'; exact h1 (by simp); exact h1 (by simp [mem_singleton.mp h2'])))
      (fun h => hS0_disj y1 h (by simp)) (by simp [h12, h13])
      (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact h12p; exact h13p)
    rw [card_pair h23, hy1_m.2] at this; omega
  have hpy2 : S0.card - 2 ≤ (pNbr T y2 ∩ S0).card := by
    have := card_pNbr_inter_ge hT (u := y2) (S0 := S0) (A := {y1, y3})
      (disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
        have h1 := hS0_disj w (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
        rcases mem_insert.mp h2 with rfl | h2'; exact h1 (by simp); exact h1 (by simp [mem_singleton.mp h2'])))
      (fun h => hS0_disj y2 h (by simp)) (by simp [h12.symm, h23])
      (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact h21p; exact h23p)
    rw [card_pair h13, hy2_m.2] at this; omega
  have hpy3 : S0.card - 2 ≤ (pNbr T y3 ∩ S0).card := by
    have := card_pNbr_inter_ge hT (u := y3) (S0 := S0) (A := {y1, y2})
      (disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
        have h1 := hS0_disj w (mem_inter.mp hw).1; have h2 := (mem_inter.mp hw).2
        rcases mem_insert.mp h2 with rfl | h2'; exact h1 (by simp); exact h1 (by simp [mem_singleton.mp h2'])))
      (fun h => hS0_disj y3 h (by simp)) (by simp [h13.symm, h23.symm])
      (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact h31p; exact h32p)
    rw [card_pair h12, hy3_m.2] at this; omega
  have hpx : S0.card - 2 ≤ (pNbr T x ∩ S0).card := by
    have := card_pNbr_inter_ge hT (u := x) (S0 := S0) (A := ∅)
      (disjoint_empty_right _) (fun h => hS0_disj x h (by simp)) (by simp) (by simp)
    rw [card_empty, hx] at this; omega
  by_cases hy30 : y3 ∈ uncV c c0
  · -- Subcase e_R = 0 with y1, y2, y3, x ALL in uncV c c0!
    have h4match : ∃ s1 s2 s3 s4 : Pt,
        s1 ∈ pNbr T y1 ∩ S0 ∧ s2 ∈ pNbr T y2 ∩ S0 ∧ s3 ∈ pNbr T y3 ∩ S0 ∧ s4 ∈ pNbr T x ∩ S0 ∧
        s1 ≠ s2 ∧ s1 ≠ s3 ∧ s1 ≠ s4 ∧ s2 ≠ s3 ∧ s2 ≠ s4 ∧ s3 ≠ s4 := by
      rcases sdr_four_of_3323 (by omega : 2 ≤ (pNbr T x ∩ S0).card)
        (by omega : 3 ≤ (pNbr T y1 ∩ S0).card) (by omega : 3 ≤ (pNbr T y2 ∩ S0).card)
        (by omega : 3 ≤ (pNbr T y3 ∩ S0).card) with
        ⟨s4, s1, s2, s3, h4, h1, h2, h3, n41, n42, n43, n12, n13, n23⟩ | ⟨hL1_3, h21_eq, h31_eq, hx1_sub⟩
      · exact ⟨s1, s2, s3, s4, h1, h2, h3, h4, n12, n13, n41.symm, n23, n42.symm, n43.symm⟩
      · exfalso
        have hmiss_ge2 : 2 ≤ (S0 \ (pNbr T y1 ∩ S0)).card := by
          rw [card_sdiff_of_subset inter_subset_right]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (S0 \ (pNbr T y1 ∩ S0)).card)
        have huS0 : u ∈ S0 := (mem_sdiff.mp hu).1
        have hvS0 : v ∈ S0 := (mem_sdiff.mp hv).1
        have hu_out := hS0_disj u huS0
        have hv_out := hS0_disj v hvS0
        have hu_n1 : u ∉ pNbr T y1 := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h, huS0⟩)
        have hv_n1 : v ∉ pNbr T y1 := fun h => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨h, hvS0⟩)
        have hu_n2 : u ∉ pNbr T y2 := fun h => (mem_sdiff.mp hu).2 (h21_eq ▸ mem_inter.mpr ⟨h, huS0⟩)
        have hv_n2 : v ∉ pNbr T y2 := fun h => (mem_sdiff.mp hv).2 (h21_eq ▸ mem_inter.mpr ⟨h, hvS0⟩)
        have hu_nx : u ∉ pNbr T x := fun h => (mem_sdiff.mp hu).2 (hx1_sub (mem_inter.mpr ⟨h, huS0⟩))
        have hv_nx : v ∉ pNbr T x := fun h => (mem_sdiff.mp hv).2 (hx1_sub (mem_inter.mpr ⟨h, hvS0⟩))
        obtain ⟨tx, htx_eq⟩ := card_eq_one.mp hx
        have htxT : tx ∈ T := (mem_filter.mp (show tx ∈ T.filter (fun t => x ∈ t) by rw [htx_eq]; simp)).1
        have hxtx : x ∈ tx := (mem_filter.mp (show tx ∈ T.filter (fun t => x ∈ t) by rw [htx_eq]; simp)).2
        have hux : u ∈ tx := by by_contra h; exact hu_nx (mem_pNbr_x hx htxT hxtx h)
        have hvx : v ∈ tx := by by_contra h; exact hv_nx (mem_pNbr_x hx htxT hxtx h)
        have triple_of_not_pNbr : ∀ {p q : Pt}, p ≠ q → q ∉ pNbr T p → ∃ t ∈ T, p ∈ t ∧ q ∈ t := by
          intro p q hpq hnp
          by_contra hnone; push Not at hnone
          exact hnp (mem_filter.mpr ⟨mem_univ _, hpq.symm, fun t ht ⟨hp, hq⟩ => hnone t ht hp hq⟩)
        obtain ⟨t1u, ht1uT, hy1_t1u, hu_t1u⟩ := triple_of_not_pNbr (fun h => hu_out (by simp [h])) hu_n1
        obtain ⟨t1v, ht1vT, hy1_t1v, hv_t1v⟩ := triple_of_not_pNbr (fun h => hv_out (by simp [h])) hv_n1
        have ht1_ne : t1u ≠ t1v := fun h => by
          have hne_tx : t1u ≠ tx := fun heq => not_mem_pNbr_of_triple htxT hxtx (heq ▸ hy1_t1u) hy1x
          have hsub : ({u, v} : Blk) ⊆ t1u ∩ tx := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl; exact mem_inter.mpr ⟨hu_t1u, hux⟩; exact mem_inter.mpr ⟨h ▸ hv_t1v, hvx⟩
          have h2 := card_le_card hsub; rw [card_pair huv] at h2
          have h1 := Packing.linear hT t1u ht1uT tx htxT hne_tx; omega
        have hfilt_y1 : (T.filter fun t => y1 ∈ t) = {t1u, t1v} := by
          refine eq_of_subset_of_card_le ?_ (by rw [card_pair ht1_ne]; exact hy1_m.2.symm.le)
          intro t ht; simp only [mem_insert, mem_singleton]
          by_contra hnot; push Not at hnot
          have hsub : ({t, t1u, t1v} : Spc) ⊆ T.filter fun b => y1 ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact ht
            · exact mem_filter.mpr ⟨ht1uT, hy1_t1u⟩
            · exact mem_filter.mpr ⟨ht1vT, hy1_t1v⟩
          have h3 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hnot.1, hnot.2]), card_pair ht1_ne] at h3
          change 3 ≤ d T y1 at h3; omega
        obtain ⟨t12, ht12T, hy1_t12, hy2_t12⟩ := triple_of_not_pNbr h12 h12p
        obtain ⟨t13, ht13T, hy1_t13, hy3_t13⟩ := triple_of_not_pNbr h13 h13p
        have ht12_mem : t12 = t1u ∨ t12 = t1v := by
          have : t12 ∈ ({t1u, t1v} : Spc) := hfilt_y1 ▸ mem_filter.mpr ⟨ht12T, hy1_t12⟩; simpa using this
        have ht13_mem : t13 = t1u ∨ t13 = t1v := by
          have : t13 ∈ ({t1u, t1v} : Spc) := hfilt_y1 ▸ mem_filter.mpr ⟨ht13T, hy1_t13⟩; simpa using this
        have hcontra_uv : ∀ {a b : Pt} {ta tb : Blk},
            a ∈ S0 → b ∈ S0 → a ≠ b → a ∉ pNbr T y2 → b ∉ pNbr T y2 →
            ta ∈ T → tb ∈ T → ta ≠ tb →
            y1 ∈ ta → y2 ∈ ta → a ∈ ta →
            y1 ∈ tb → y3 ∈ tb → b ∈ tb → False := by
          intro a b ta tb haS hbS hab han2 hbn2 htaT htbT htab hy1ta hy2ta hata hy1tb hy3tb hbtb
          have ha_out := hS0_disj a haS; have hb_out := hS0_disj b hbS
          have hta_eq : ta = {y1, y2, a} :=
            (eq_of_subset_of_card_le (fun w hw => by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption)
              (by
                have ha1 : y1 ≠ a := fun h => ha_out (by simp [h.symm])
                have ha2 : y2 ≠ a := fun h => ha_out (by simp [h.symm])
                rw [Packing.size hT ta htaT, card_insert_of_notMem (by simp [h12, ha1]), card_pair ha2])).symm
          obtain ⟨t23, ht23T, hy2_t23, hy3_t23⟩ := triple_of_not_pNbr h23 h23p
          obtain ⟨t2b, ht2bT, hy2_t2b, hb_t2b⟩ := triple_of_not_pNbr (fun h => hb_out (by simp [h])) hbn2
          have ht23_ne_ta : t23 ≠ ta := fun h => by
            rw [h, hta_eq] at hy3_t23; simp only [mem_insert, mem_singleton] at hy3_t23
            rcases hy3_t23 with h1 | h1 | h1
            · exact h13 h1.symm
            · exact h23 h1.symm
            · exact ha_out (by simp [h1])
          have ht2b_ne_ta : t2b ≠ ta := fun h => by
            rw [h, hta_eq] at hb_t2b; simp only [mem_insert, mem_singleton] at hb_t2b
            rcases hb_t2b with h1 | h1 | h1
            · exact hb_out (by simp [h1])
            · exact hb_out (by simp [h1])
            · exact hab h1.symm
          have ht23_eq_t2b : t23 = t2b := by
            by_contra hne
            have hsub : ({ta, t23, t2b} : Spc) ⊆ T.filter fun t => y2 ∈ t := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨htaT, hy2ta⟩
              · exact mem_filter.mpr ⟨ht23T, hy2_t23⟩
              · exact mem_filter.mpr ⟨ht2bT, hy2_t2b⟩
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [ht23_ne_ta.symm, ht2b_ne_ta.symm]), card_pair hne] at h3
            change 3 ≤ d T y2 at h3; omega
          have htb_ne_t23 : tb ≠ t23 := fun h => by
            have hy1_in : y1 ∈ t23 := h ▸ hy1tb
            have hsub : ({y1, y2} : Blk) ⊆ ta ∩ t23 := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl; exact mem_inter.mpr ⟨hy1ta, hy1_in⟩; exact mem_inter.mpr ⟨hy2ta, hy2_t23⟩
            have h2 := card_le_card hsub; rw [card_pair h12] at h2
            have h1 := Packing.linear hT ta htaT t23 ht23T ht23_ne_ta.symm; omega
          have hsub : ({y3, b} : Blk) ⊆ tb ∩ t23 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_inter.mpr ⟨hy3tb, hy3_t23⟩
            · exact mem_inter.mpr ⟨hbtb, ht23_eq_t2b ▸ hb_t2b⟩
          have h2 := card_le_card hsub; rw [card_pair (fun h => hb_out (by simp [h.symm]))] at h2
          have h1 := Packing.linear hT tb htbT t23 ht23T htb_ne_t23; omega
        have hnot_same : t12 ≠ t13 := fun h => by
          rcases ht12_mem with h12u | h12v
          · have h4 : ({y1, y2, y3, u} : Blk) ⊆ t1u := fun w hw => by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hy1_t1u
              · exact h12u ▸ hy2_t12
              · exact h12u ▸ h ▸ hy3_t13
              · exact hu_t1u
            have hc4 := card_le_card h4
            have hu1 : y1 ≠ u := fun h => hu_out (by simp [h.symm])
            have hu2 : y2 ≠ u := fun h => hu_out (by simp [h.symm])
            have hu3 : y3 ≠ u := fun h => hu_out (by simp [h.symm])
            rw [Packing.size hT t1u ht1uT, card_insert_of_notMem (by simp [h12, h13, hu1]),
              card_insert_of_notMem (by simp [h23, hu2]), card_pair hu3] at hc4; omega
          · have h4 : ({y1, y2, y3, v} : Blk) ⊆ t1v := fun w hw => by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hy1_t1v
              · exact h12v ▸ hy2_t12
              · exact h12v ▸ h ▸ hy3_t13
              · exact hv_t1v
            have hc4 := card_le_card h4
            have hv1 : y1 ≠ v := fun h => hv_out (by simp [h.symm])
            have hv2 : y2 ≠ v := fun h => hv_out (by simp [h.symm])
            have hv3 : y3 ≠ v := fun h => hv_out (by simp [h.symm])
            rw [Packing.size hT t1v ht1vT, card_insert_of_notMem (by simp [h12, h13, hv1]),
              card_insert_of_notMem (by simp [h23, hv2]), card_pair hv3] at hc4; omega
        rcases ht12_mem with rfl | rfl
        · rcases ht13_mem with h' | rfl
          · exact hnot_same h'.symm
          · exact hcontra_uv huS0 hvS0 huv hu_n2 hv_n2 ht1uT ht1vT ht1_ne hy1_t1u hy2_t12 hu_t1u hy1_t1v hy3_t13 hv_t1v
        · rcases ht13_mem with rfl | h'
          · exact hcontra_uv hvS0 huS0 huv.symm hv_n2 hu_n2 ht1vT ht1uT ht1_ne.symm hy1_t1v hy2_t12 hv_t1v hy1_t1u hy3_t13 hu_t1u
          · exact hnot_same h'.symm
    obtain ⟨s1_0, s2, s3, s4, hs1_0, hs2, hs3, hs4, h12_0, h13_0, h14_0, h23s, h24s, h34s⟩ := h4match
    have hgood_s : ∃ s1 : Pt, s1 ∈ pNbr T y1 ∩ S0 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s1 ≠ s4 ∧
        ¬ ((pNbr T y1) \ {x, s1} = (pNbr T y2) \ {x, s2} ∧ (pNbr T y2) \ {x, s2} = (pNbr T y3) \ {x, s3}) := by
      by_cases heq_all : (pNbr T y1) \ {x, s1_0} = (pNbr T y2) \ {x, s2} ∧
          (pNbr T y2) \ {x, s2} = (pNbr T y3) \ {x, s3}
      · have hs5_pos : 0 < (S0 \ {s1_0, s2, s3, s4}).card := by
          have hs := card_sdiff_add_card_inter S0 {s1_0, s2, s3, s4}
          have h4 : ({s1_0, s2, s3, s4} : Blk).card ≤ 4 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)
          have hi : (S0 ∩ {s1_0, s2, s3, s4}).card ≤ 4 := (card_le_card inter_subset_right).trans h4
          omega
        obtain ⟨s5, hs5⟩ := card_pos.mp hs5_pos
        have hs5S0 : s5 ∈ S0 := (mem_sdiff.mp hs5).1
        have hs5_ne : s5 ∉ ({s1_0, s2, s3, s4} : Blk) := (mem_sdiff.mp hs5).2
        simp only [mem_insert, mem_singleton] at hs5_ne; push Not at hs5_ne
        have hs1_out := hS0_disj s1_0 (mem_inter.mp hs1_0).2
        have hs2_out := hS0_disj s2 (mem_inter.mp hs2).2
        have hs3_out := hS0_disj s3 (mem_inter.mp hs3).2
        have hs5_out := hS0_disj s5 hs5S0
        have hs1_x : s1_0 ≠ x := fun he => hs1_out (by simp [he])
        have hs2_x : s2 ≠ x := fun he => hs2_out (by simp [he])
        have hs3_x : s3 ≠ x := fun he => hs3_out (by simp [he])
        have hs1_not_y2 : s1_0 ∉ pNbr T y2 := fun h => by
          have hin : s1_0 ∈ (pNbr T y2) \ {x, s2} := mem_sdiff.mpr ⟨h, by simp [h12_0, hs1_x]⟩
          rw [← heq_all.1] at hin; exact (mem_sdiff.mp hin).2 (by simp)
        have hs2_not_y1 : s2 ∉ pNbr T y1 := fun h => by
          have hin : s2 ∈ (pNbr T y1) \ {x, s1_0} := mem_sdiff.mpr ⟨h, by simp [h12_0.symm, hs2_x]⟩
          rw [heq_all.1] at hin; exact (mem_sdiff.mp hin).2 (by simp)
        have hs3_not_y1 : s3 ∉ pNbr T y1 := fun h => by
          have hin : s3 ∈ (pNbr T y1) \ {x, s1_0} := mem_sdiff.mpr ⟨h, by simp [h13_0.symm, hs3_x]⟩
          rw [heq_all.1, heq_all.2] at hin; exact (mem_sdiff.mp hin).2 (by simp)
        have hs5_in_y1 : s5 ∈ pNbr T y1 := by
          by_contra hns5
          have hsub : ({y2, y3, s2, s3, s5} : Blk) ⊆ (univ.erase y1) \ pNbr T y1 := fun w hw => by
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨h12.symm, mem_univ _⟩, h12p⟩
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨h13.symm, mem_univ _⟩, h13p⟩
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hs2_out (by simp [h]), mem_univ _⟩, hs2_not_y1⟩
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hs3_out (by simp [h]), mem_univ _⟩, hs3_not_y1⟩
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hs5_out (by simp [h]), mem_univ _⟩, hns5⟩
          have h5 := card_le_card hsub
          have h2s2 : y2 ≠ s2 := fun h => hs2_out (by simp [h.symm])
          have h2s3 : y2 ≠ s3 := fun h => hs3_out (by simp [h.symm])
          have h2s5 : y2 ≠ s5 := fun h => hs5_out (by simp [h.symm])
          have h3s2 : y3 ≠ s2 := fun h => hs2_out (by simp [h.symm])
          have h3s3 : y3 ≠ s3 := fun h => hs3_out (by simp [h.symm])
          have h3s5 : y3 ≠ s5 := fun h => hs5_out (by simp [h.symm])
          rw [card_insert_of_notMem (by simp [h23, h2s2, h2s3, h2s5]),
            card_insert_of_notMem (by simp [h3s2, h3s3, h3s5]),
            card_insert_of_notMem (by simp [h23s, hs5_ne.2.1.symm]),
            card_pair hs5_ne.2.2.1.symm] at h5
          have hpn : pNbr T y1 ⊆ univ.erase y1 := fun w hw => mem_erase.mpr ⟨(mem_filter.mp hw).2.1, mem_univ _⟩
          rw [card_sdiff_of_subset hpn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h5
          have hc7 := card_pNbr hT y1; rw [hy1_m.2] at hc7; omega
        refine ⟨s5, mem_inter.mpr ⟨hs5_in_y1, hs5S0⟩, hs5_ne.2.1, hs5_ne.2.2.1, hs5_ne.2.2.2, ?_⟩
        rintro ⟨heq12, _⟩
        have hin : s1_0 ∈ (pNbr T y1) \ {x, s5} :=
          mem_sdiff.mpr ⟨(mem_inter.mp hs1_0).1, by simp [hs5_ne.1.symm, hs1_x]⟩
        rw [heq12] at hin; exact hs1_not_y2 (mem_sdiff.mp hin).1
      · exact ⟨s1_0, hs1_0, h12_0, h13_0, h14_0, heq_all⟩
    obtain ⟨s1, hs1, h12s, h13s, h14s, hUneq⟩ := hgood_s
    have hs1_out := hS0_disj s1 (mem_inter.mp hs1).2
    have hs2_out := hS0_disj s2 (mem_inter.mp hs2).2
    have hs3_out := hS0_disj s3 (mem_inter.mp hs3).2
    have hs4_out := hS0_disj s4 (mem_inter.mp hs4).2
    have he4 : ({y1, s1} : Blk) ∉ usedEdges N3 := hs_not_N3 y1 s1 hs1_out
    let N4 := addEdge N3 c0 y1 s1
    have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3
      (fun h => hs1_out (by simp [h.symm])) (mem_inter.mp hs1).1 hy10 (mem_sdiff.mp (mem_inter.mp hs1).2).1
      (by rw [hused3_c0]; simp) (by rw [hused3_c0]; simp) he4
    have he5 : ({y2, s2} : Blk) ∉ usedEdges N4 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs2_out (by simp [h]), h12s.symm⟩ (hs_not_N3 y2 s2 hs2_out)
    let N5 := addEdge N4 c0 y2 s2
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4
      (fun h => hs2_out (by simp [h.symm])) (mem_inter.mp hs2).1 hy20 (mem_sdiff.mp (mem_inter.mp hs2).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨h12.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused3_c0]; simp))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs2_out (by simp [h]), h12s.symm⟩) (by rw [hused3_c0]; simp)) he5
    have he6 : ({y3, s3} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), h23s.symm⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), h13s.symm⟩ (hs_not_N3 y3 s3 hs3_out))
    let N6 := addEdge N5 c0 y3 s3
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5
      (fun h => hs3_out (by simp [h.symm])) (mem_inter.mp hs3).1 hy30 (mem_sdiff.mp (mem_inter.mp hs3).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨h23.symm, fun h => hs2_out (by simp [h])⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨h13.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused3_c0]; simp)))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), h23s.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), h13s.symm⟩) (by rw [hused3_c0]; simp))) he6
    have he7 : ({x, s4} : Blk) ∉ usedEdges N6 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs4_out (by simp [h]), h34s.symm⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs4_out (by simp [h]), h24s.symm⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs4_out (by simp [h]), h14s.symm⟩ (hs_not_N3 x s4 hs4_out)))
    let N7 := addEdge N6 c0 x s4
    have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6
      (fun h => hs4_out (by simp [h.symm])) (mem_inter.mp hs4).1 hx0 (mem_sdiff.mp (mem_inter.mp hs4).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hy3_m.1.symm, fun h => hs3_out (by simp [h])⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1.symm, fun h => hs2_out (by simp [h])⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused3_c0]; simp))))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs4_out (by simp [h]), h34s.symm⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs4_out (by simp [h]), h24s.symm⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs4_out (by simp [h]), h14s.symm⟩) (by rw [hused3_c0]; simp)))) he7
    have hi4 : degN N4 y1 = degN N3 y1 + 1 ∧ degN N4 s1 = degN N3 s1 + 1 := degN_addEdge_inc N3 c0 he4
    have hi5 : degN N5 y2 = degN N4 y2 + 1 ∧ degN N5 s2 = degN N4 s2 + 1 := degN_addEdge_inc N4 c0 he5
    have hi6 : degN N6 y3 = degN N5 y3 + 1 ∧ degN N6 s3 = degN N5 s3 + 1 := degN_addEdge_inc N5 c0 he6
    have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 s4 = degN N6 s4 + 1 := degN_addEdge_inc N6 c0 he7
    let F1' := (freeC c y1) \ {c0, cx1}
    let F2' := (freeC c y2) \ {c0, cx2}
    let F3' := (freeC c y3) \ {c0, cx3}
    have hF1' : F1'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, hy10⟩; exact (mem_inter.mp hcx1_in).2),
        card_pair hcx1_0.symm, hF1]
    have hF2' : F2'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, hy20⟩; exact (mem_inter.mp hcx2_in).2),
        card_pair hcx2_0.symm, hF2]
    have hF3' : F3'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, hy30⟩; exact (mem_inter.mp hcx3_in).2),
        card_pair hcx3_0.symm, hF3]
    let U1' := (pNbr T y1) \ {x, s1}
    let U2' := (pNbr T y2) \ {x, s2}
    let U3' := (pNbr T y3) \ {x, s3}
    have hU1' : U1'.card = 5 := by
      have h7 := card_pNbr hT y1; rw [hy1_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hy1x; exact (mem_inter.mp hs1).1),
        card_pair (fun h => hs1_out (by simp [h.symm]))]; omega
    have hU2' : U2'.card = 5 := by
      have h7 := card_pNbr hT y2; rw [hy2_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hy2x; exact (mem_inter.mp hs2).1),
        card_pair (fun h => hs2_out (by simp [h.symm]))]; omega
    have hU3' : U3'.card = 5 := by
      have h7 := card_pNbr hT y3; rw [hy3_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hy3x; exact (mem_inter.mp hs3).1),
        card_pair (fun h => hs3_out (by simp [h.symm]))]; omega
    obtain ⟨i1, i2, i3, v1, v2, v3, hi1', hv1, hi2', hv2, hi3', hv3, hp12, hp13, hp23⟩ :=
      three_miss_pairs_of_unequal_5 hT hc hpair hF1' hF2' hF3' hU1' hU2' hU3' hUneq
    have hv1_U : v1 ∈ U1' := (mem_sdiff.mp hv1).1
    have hv2_U : v2 ∈ U2' := (mem_sdiff.mp hv2).1
    have hv3_U : v3 ∈ U3' := (mem_sdiff.mp hv3).1
    have hv1_unc : v1 ∈ uncV c i1 := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv1).2⟩
    have hv2_unc : v2 ∈ uncV c i2 := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv2).2⟩
    have hv3_unc : v3 ∈ uncV c i3 := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv3).2⟩
    have hv1_out : v1 ∉ ({x, y1, y2, y3} : Blk) := by
      have h1 := (mem_sdiff.mp hv1_U).1; have h2 := (mem_sdiff.mp hv1_U).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact (mem_filter.mp h1).2.1 rfl; exact h12p h1; exact h13p h1
    have hv2_out : v2 ∉ ({x, y1, y2, y3} : Blk) := by
      have h1 := (mem_sdiff.mp hv2_U).1; have h2 := (mem_sdiff.mp hv2_U).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact h21p h1; exact (mem_filter.mp h1).2.1 rfl; exact h23p h1
    have hv3_out : v3 ∉ ({x, y1, y2, y3} : Blk) := by
      have h1 := (mem_sdiff.mp hv3_U).1; have h2 := (mem_sdiff.mp hv3_U).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact h31p h1; exact h32p h1; exact (mem_filter.mp h1).2.1 rfl
    have hused7_ne0 : ∀ i : Col7, i ≠ c0 → usedV N7 i = usedV N3 i := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0]
    have hi1_0 : i1 ≠ c0 := fun h => (mem_sdiff.mp hi1').2 (by simp [h])
    have hi1_x : i1 ≠ cx1 := fun h => (mem_sdiff.mp hi1').2 (by simp [h])
    have hi2_0 : i2 ≠ c0 := fun h => (mem_sdiff.mp hi2').2 (by simp [h])
    have hi2_x : i2 ≠ cx2 := fun h => (mem_sdiff.mp hi2').2 (by simp [h])
    have hi3_0 : i3 ≠ c0 := fun h => (mem_sdiff.mp hi3').2 (by simp [h])
    have hi3_x : i3 ≠ cx3 := fun h => (mem_sdiff.mp hi3').2 (by simp [h])
    have he8 : ({y1, v1} : Blk) ∉ usedEdges N7 :=
      not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, fun h => hs4_out (by simp [h])⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h13, fun h => hs3_out (by simp [h])⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h12, fun h => hs2_out (by simp [h])⟩
            (not_mem_usedEdges_addEdge (pair_ne_of_not_eq (fun h => hv1_out (by simp [h.symm]))
              (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact (mem_sdiff.mp hv1_U).2 (by simp [h]); exact hs1_out (by simp [h.symm])))
              (hs_not_N3 y1 v1 hv1_out))))
    let N8 := addEdge N7 i1 y1 v1
    have hN8 : Compat7 T c N8 := compat7_addEdge hT hN7
      (fun h => hv1_out (by simp [h.symm])) (mem_sdiff.mp hv1_U).1
      (mem_filter.mp (mem_sdiff.mp hi1').1).2 hv1_unc
      (by rw [hused7_ne0 i1 hi1_0]
          exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, h13⟩) (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, h12⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hi1_x) (not_mem_usedV_empty _ _))))
      (by rw [hused7_ne0 i1 hi1_0]; exact fun h => hv1_out (hused3_sub i1 h)) he8
    have he9 : ({y2, v2} : Blk) ∉ usedEdges N8 :=
      not_mem_usedEdges_addEdge_of_left_not_mem ⟨h12.symm, fun h => hv1_out (by simp [h])⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy2_m.1, fun h => hs4_out (by simp [h])⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h23, fun h => hs3_out (by simp [h])⟩
            (not_mem_usedEdges_addEdge (pair_ne_of_not_eq (fun h => hv2_out (by simp [h.symm]))
              (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact (mem_sdiff.mp hv2_U).2 (by simp [h]); exact hs2_out (by simp [h.symm])))
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h12.symm, fun h => hs1_out (by simp [h])⟩ (hs_not_N3 y2 v2 hv2_out)))))
    let N9 := addEdge N8 i2 y2 v2
    have hN9 : Compat7 T c N9 := compat7_addEdge hT hN8
      (fun h => hv2_out (by simp [h.symm])) (mem_sdiff.mp hv2_U).1
      (mem_filter.mp (mem_sdiff.mp hi2').1).2 hv2_unc
      (not_mem_usedV_addEdge (fun _ => ⟨h12.symm, fun h => hv1_out (by simp [h])⟩) (by
        rw [hused7_ne0 i2 hi2_0]
        exact not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1, h23⟩) (not_mem_usedV_addEdge (fun h => absurd h hi2_x)
          (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1, h12.symm⟩) (not_mem_usedV_empty _ _)))))
      (not_mem_usedV_addEdge (fun h => ⟨fun h' => hv2_out (by simp [h']), fun h' => hp12 (Prod.ext h.symm h'.symm)⟩)
        (by rw [hused7_ne0 i2 hi2_0]; exact fun h => hv2_out (hused3_sub i2 h))) he9
    have he10 : ({y3, v3} : Blk) ∉ usedEdges N9 :=
      not_mem_usedEdges_addEdge_of_left_not_mem ⟨h23.symm, fun h => hv2_out (by simp [h])⟩
        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h13.symm, fun h => hv1_out (by simp [h])⟩
          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy3_m.1, fun h => hs4_out (by simp [h])⟩
            (not_mem_usedEdges_addEdge (pair_ne_of_not_eq (fun h => hv3_out (by simp [h.symm]))
              (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact (mem_sdiff.mp hv3_U).2 (by simp [h]); exact hs3_out (by simp [h.symm])))
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h23.symm, fun h => hs2_out (by simp [h])⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h13.symm, fun h => hs1_out (by simp [h])⟩ (hs_not_N3 y3 v3 hv3_out))))))
    let N10 := addEdge N9 i3 y3 v3
    have hN10 : Compat7 T c N10 := compat7_addEdge hT hN9
      (fun h => hv3_out (by simp [h.symm])) (mem_sdiff.mp hv3_U).1
      (mem_filter.mp (mem_sdiff.mp hi3').1).2 hv3_unc
      (not_mem_usedV_addEdge (fun _ => ⟨h23.symm, fun h => hv2_out (by simp [h])⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨h13.symm, fun h => hv1_out (by simp [h])⟩) (by
          rw [hused7_ne0 i3 hi3_0]
          exact not_mem_usedV_addEdge (fun h => absurd h hi3_x) (not_mem_usedV_addEdge (fun _ => ⟨hy3_m.1, h23.symm⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hy3_m.1, h13.symm⟩) (not_mem_usedV_empty _ _))))))
      (not_mem_usedV_addEdge (fun h => ⟨fun h' => hv3_out (by simp [h']), fun h' => hp23 (Prod.ext h.symm h'.symm)⟩)
        (not_mem_usedV_addEdge (fun h => ⟨fun h' => hv3_out (by simp [h']), fun h' => hp13 (Prod.ext h.symm h'.symm)⟩)
          (by rw [hused7_ne0 i3 hi3_0]; exact fun h => hv3_out (hused3_sub i3 h)))) he10
    have hi8 : degN N8 y1 = degN N7 y1 + 1 ∧ degN N8 v1 = degN N7 v1 + 1 := degN_addEdge_inc N7 i1 he8
    have hi9 : degN N9 y2 = degN N8 y2 + 1 ∧ degN N9 v2 = degN N8 v2 + 1 := degN_addEdge_inc N8 i2 he9
    have hi10 : degN N10 y3 = degN N9 y3 + 1 ∧ degN N10 v3 = degN N9 v3 + 1 := degN_addEdge_inc N9 i3 he10
    have hd7_x : 4 ≤ degN N7 x := by
      have g4 : degN N3 x ≤ degN N4 x := degN_addEdge_ge N3 c0 y1 s1 x; have g5 : degN N4 x ≤ degN N5 x := degN_addEdge_ge N4 c0 y2 s2 x
      have g6 : degN N5 x ≤ degN N6 x := degN_addEdge_ge N5 c0 y3 s3 x; omega
    have hd7_y1 : 2 ≤ degN N7 y1 := by
      have g5 : degN N4 y1 ≤ degN N5 y1 := degN_addEdge_ge N4 c0 y2 s2 y1; have g6 : degN N5 y1 ≤ degN N6 y1 := degN_addEdge_ge N5 c0 y3 s3 y1
      have g7 : degN N6 y1 ≤ degN N7 y1 := degN_addEdge_ge N6 c0 x s4 y1; omega
    have hd7_y2 : 2 ≤ degN N7 y2 := by
      have g4 : degN N3 y2 ≤ degN N4 y2 := degN_addEdge_ge N3 c0 y1 s1 y2; have g6 : degN N5 y2 ≤ degN N6 y2 := degN_addEdge_ge N5 c0 y3 s3 y2
      have g7 : degN N6 y2 ≤ degN N7 y2 := degN_addEdge_ge N6 c0 x s4 y2; omega
    have hd7_y3 : 2 ≤ degN N7 y3 := by
      have g4 : degN N3 y3 ≤ degN N4 y3 := degN_addEdge_ge N3 c0 y1 s1 y3; have g5 : degN N4 y3 ≤ degN N5 y3 := degN_addEdge_ge N4 c0 y2 s2 y3
      have g7 : degN N6 y3 ≤ degN N7 y3 := degN_addEdge_ge N6 c0 x s4 y3; omega
    refine recovery_of_compat7 hT hx huniq hc hN10 (by
      have g8 : degN N7 x ≤ degN N8 x := degN_addEdge_ge N7 i1 y1 v1 x; have g9 : degN N8 x ≤ degN N9 x := degN_addEdge_ge N8 i2 y2 v2 x
      have g10 : degN N9 x ≤ degN N10 x := degN_addEdge_ge N9 i3 y3 v3 x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({y1, y2, y3} : Blk) := hR_eq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · have g9 : degN N8 y1 ≤ degN N9 y1 := degN_addEdge_ge N8 i2 y2 v2 y1
      have g10 : degN N9 y1 ≤ degN N10 y1 := degN_addEdge_ge N9 i3 y3 v3 y1; omega
    · have g8 : degN N7 y2 ≤ degN N8 y2 := degN_addEdge_ge N7 i1 y1 v1 y2
      have g10 : degN N9 y2 ≤ degN N10 y2 := degN_addEdge_ge N9 i3 y3 v3 y2; omega
    · have g8 : degN N7 y3 ≤ degN N8 y3 := degN_addEdge_ge N7 i1 y1 v1 y3
      have g9 : degN N8 y3 ≤ degN N9 y3 := degN_addEdge_ge N8 i2 y2 v2 y3; omega
  · -- Subcase e_R = 0 with y3 not in uncV c c0!
    obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T y1 ∩ S0).card)
    obtain ⟨s2, hs2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T y2 ∩ S0) (a := s1); omega : 0 < ((pNbr T y2 ∩ S0).erase s1).card)
    have hs21 : s2 ≠ s1 := (mem_erase.mp hs2).1
    have hs2_in : s2 ∈ pNbr T y2 ∩ S0 := mem_of_mem_erase hs2
    obtain ⟨s3, hs3⟩ := card_pos.mp (by
      have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s1, s2}
      have hi : ((pNbr T x ∩ S0) ∩ {s1, s2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega : 0 < ((pNbr T x ∩ S0) \ {s1, s2}).card)
    have hs3_in : s3 ∈ pNbr T x ∩ S0 := (mem_sdiff.mp hs3).1
    have hs31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
    have hs32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3).2 (by simp [h])
    have hs1_out := hS0_disj s1 (mem_inter.mp hs1).2
    have hs2_out := hS0_disj s2 (mem_inter.mp hs2_in).2
    have hs3_out := hS0_disj s3 (mem_inter.mp hs3_in).2
    have he4 : ({y1, s1} : Blk) ∉ usedEdges N3 := hs_not_N3 y1 s1 hs1_out
    let N4 := addEdge N3 c0 y1 s1
    have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3
      (fun h => hs1_out (by simp [h.symm])) (mem_inter.mp hs1).1 hy10 (mem_sdiff.mp (mem_inter.mp hs1).2).1
      (by rw [hused3_c0]; simp) (by rw [hused3_c0]; simp) he4
    have he5 : ({y2, s2} : Blk) ∉ usedEdges N4 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs2_out (by simp [h]), hs21⟩ (hs_not_N3 y2 s2 hs2_out)
    let N5 := addEdge N4 c0 y2 s2
    have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4
      (fun h => hs2_out (by simp [h.symm])) (mem_inter.mp hs2_in).1 hy20 (mem_sdiff.mp (mem_inter.mp hs2_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨h12.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused3_c0]; simp))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs2_out (by simp [h]), hs21⟩) (by rw [hused3_c0]; simp)) he5
    have he6 : ({x, s3} : Blk) ∉ usedEdges N5 :=
      not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), hs32⟩
        (not_mem_usedEdges_addEdge_of_not_mem ⟨fun h => hs3_out (by simp [h]), hs31⟩ (hs_not_N3 x s3 hs3_out))
    let N6 := addEdge N5 c0 x s3
    have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5
      (fun h => hs3_out (by simp [h.symm])) (mem_inter.mp hs3_in).1 hx0 (mem_sdiff.mp (mem_inter.mp hs3_in).2).1
      (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1.symm, fun h => hs2_out (by simp [h])⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1.symm, fun h => hs1_out (by simp [h])⟩) (by rw [hused3_c0]; simp)))
      (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), hs32⟩)
        (not_mem_usedV_addEdge (fun _ => ⟨fun h => hs3_out (by simp [h]), hs31⟩) (by rw [hused3_c0]; simp))) he6
    have hi4 : degN N4 y1 = degN N3 y1 + 1 ∧ degN N4 s1 = degN N3 s1 + 1 := degN_addEdge_inc N3 c0 he4
    have hi5 : degN N5 y2 = degN N4 y2 + 1 ∧ degN N5 s2 = degN N4 s2 + 1 := degN_addEdge_inc N4 c0 he5
    have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 s3 = degN N5 s3 + 1 := degN_addEdge_inc N5 c0 he6
    have hused6_ne0 : ∀ i : Col7, i ≠ c0 → usedV N6 i = usedV N3 i := fun i hi0 => by
      rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0]
    -- y1 (5_3_1, M = 0)
    let F1' := (freeC c y1) \ {c0, cx1}
    have hF1' : F1'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, hy10⟩; exact (mem_inter.mp hcx1_in).2),
        card_pair hcx1_0.symm, hF1]
    let U1' := (pNbr T y1) \ {x, s1}
    have hU1' : U1'.card = 5 := by
      have h7 := card_pNbr hT y1; rw [hy1_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hy1x; exact (mem_inter.mp hs1).1),
        card_pair (fun h => hs1_out (by simp [h.symm]))]; omega
    have hU1_disj : ∀ v ∈ U1', v ∉ ({x, y1, y2, y3} : Blk) := fun v hv => by
      have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact (mem_filter.mp h1).2.1 rfl; exact h12p h1; exact h13p h1
    have hM1 : ∑ i ∈ F1', (U1' ∩ usedV N6 i).card ≤ 1 := by
      have h0 : ∑ i ∈ F1', (U1' ∩ usedV N6 i).card = 0 := sum_eq_zero fun i hi => by
        have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        rw [hused6_ne0 i hi0, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv; exact hU1_disj v (mem_inter.mp hv).1 (hused3_sub i (mem_inter.mp hv).2)
      omega
    obtain ⟨K1, f1, _, hK1_1, hf1U, _, hN7, hd7_y1, hd7_le⟩ :=
      hall_star_5_3_1 hT hc hpair hN6 hF1' hU1'.ge hM1
        (fun i hi => by
          have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hix1 : i ≠ cx1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          refine ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, ?_⟩
          rw [hused6_ne0 i hi0]
          exact not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, h13⟩) (not_mem_usedV_addEdge (fun _ => ⟨hy1_m.1, h12⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hix1) (not_mem_usedV_empty _ _))))
        sdiff_subset
        (fun v hv =>
          not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy1_m.1, fun h => hs3_out (by simp [h])⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h12, fun h => hs2_out (by simp [h])⟩
              (not_mem_usedEdges_addEdge (pair_ne_of_not_eq (fun h => hU1_disj v hv (by simp [h.symm]))
                (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact (mem_sdiff.mp hv).2 (by simp [h]); exact hs1_out (by simp [h.symm])))
                (hs_not_N3 y1 v (hU1_disj v hv)))))
    let N7 := addStar N6 y1 K1 f1
    change degN N7 y1 = degN N6 y1 + 1 at hd7_y1
    change ∀ w, degN N6 w ≤ degN N7 w at hd7_le
    -- y2 (5_3_1, M <= 1)
    let F2' := (freeC c y2) \ {c0, cx2}
    have hF2' : F2'.card = 3 := by
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, hy20⟩; exact (mem_inter.mp hcx2_in).2),
        card_pair hcx2_0.symm, hF2]
    let U2' := (pNbr T y2) \ {x, s2}
    have hU2' : U2'.card = 5 := by
      have h7 := card_pNbr hT y2; rw [hy2_m.2] at h7
      rw [card_sdiff_of_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hy2x; exact (mem_inter.mp hs2_in).1),
        card_pair (fun h => hs2_out (by simp [h.symm]))]; omega
    have hU2_disj : ∀ v ∈ U2', v ∉ ({x, y1, y2, y3} : Blk) := fun v hv => by
      have h1 := (mem_sdiff.mp hv).1; have h2 := (mem_sdiff.mp hv).2
      simp only [mem_insert, mem_singleton] at h2 ⊢; push Not at h2
      rintro (rfl | rfl | rfl | rfl); exact h2.1 rfl; exact h21p h1; exact (mem_filter.mp h1).2.1 rfl; exact h23p h1
    have hM2 : ∑ i ∈ F2', (U2' ∩ usedV N7 i).card ≤ 1 := by
      have h1 : ∑ i ∈ F2', (U2' ∩ usedV N7 i).card ≤ (∑ i ∈ F2', (U2' ∩ usedV N6 i).card) + K1.card := sum_inter_usedV_addStar_le N6 (fun h => hU2_disj y1 h (by simp)) K1 f1 F2'
      have h0 : ∑ i ∈ F2', (U2' ∩ usedV N6 i).card = 0 := sum_eq_zero fun i hi => by
        have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
        rw [hused6_ne0 i hi0, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv; exact hU2_disj v (mem_inter.mp hv).1 (hused3_sub i (mem_inter.mp hv).2)
      omega
    obtain ⟨K2, f2, _, hK2_1, hf2U, _, hN8, hd8_y2, hd8_le⟩ :=
      hall_star_5_3_1 hT hc hpair hN7 hF2' hU2'.ge hM2
        (fun i hi => by
          have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          have hix2 : i ≠ cx2 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
          refine ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, ?_⟩
          have hnot6 : y2 ∉ usedV N6 i := by
            rw [hused6_ne0 i hi0]
            exact not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1, h23⟩) (not_mem_usedV_addEdge (fun h => absurd h hix2)
              (not_mem_usedV_addEdge (fun _ => ⟨hy2_m.1, h12.symm⟩) (not_mem_usedV_empty _ _)))
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨h12.symm, fun h => hU1_disj y2 (h ▸ (hf1U i hiK).1) (by simp), hnot6⟩
          · exact hnot6)
        sdiff_subset
        (fun v hv he => by
          have hnot6 : ({y2, v} : Blk) ∉ usedEdges N6 :=
            not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy2_m.1, fun h => hs3_out (by simp [h])⟩
              (not_mem_usedEdges_addEdge (pair_ne_of_not_eq (fun h => hU2_disj v hv (by simp [h.symm]))
                (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact (mem_sdiff.mp hv).2 (by simp [h]); exact hs2_out (by simp [h.symm])))
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h12.symm, fun h => hs1_out (by simp [h])⟩ (hs_not_N3 y2 v (hU2_disj v hv))))
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
          change ({y2, v} : Blk) ∈ addStar N6 y1 K1 f1 j at hj
          rw [addStar] at hj; split_ifs at hj with hiK
          · rcases mem_insert.mp hj with heq | hj6
            · have : y2 ∈ ({y1, f1 j} : Blk) := heq ▸ by simp
              rcases mem_insert.mp this with h | h; exact h12 h.symm; exact hU1_disj y2 (mem_singleton.mp h ▸ (hf1U j hiK).1) (by simp)
            · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj6⟩)
          · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
    let N8 := addStar N7 y2 K2 f2
    change degN N8 y2 = degN N7 y2 + 1 at hd8_y2
    change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
    -- y3 (6_4_2, M <= 2)
    let F3' := (freeC c y3).erase cx3
    have hF3' : F3'.card = 4 := by rw [card_erase_of_mem (mem_inter.mp hcx3_in).2, hF3]
    let U3' := (pNbr T y3).erase x
    have hU3' : U3'.card = 6 := by
      have h7 := card_pNbr hT y3; rw [hy3_m.2] at h7; rw [card_erase_of_mem (pNbr_symm hy3x)]; omega
    have hU3_disj : ∀ v ∈ U3', v ∉ ({x, y1, y2, y3} : Blk) := fun v hv => by
      have hvx := (mem_erase.mp hv).1; have hvin := mem_of_mem_erase hv
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl); exact hvx rfl; exact h31p hvin; exact h32p hvin; exact (mem_filter.mp hvin).2.1 rfl
    have hM3 : ∑ i ∈ F3', (U3' ∩ usedV N8 i).card ≤ 2 := by
      have h2 : ∑ i ∈ F3', (U3' ∩ usedV N8 i).card ≤ (∑ i ∈ F3', (U3' ∩ usedV N7 i).card) + K2.card := sum_inter_usedV_addStar_le N7 (fun h => hU3_disj y2 h (by simp)) K2 f2 F3'
      have h1 : ∑ i ∈ F3', (U3' ∩ usedV N7 i).card ≤ (∑ i ∈ F3', (U3' ∩ usedV N6 i).card) + K1.card := sum_inter_usedV_addStar_le N6 (fun h => hU3_disj y1 h (by simp)) K1 f1 F3'
      have h0 : ∑ i ∈ F3', (U3' ∩ usedV N6 i).card = 0 := sum_eq_zero fun i hi => by
        have hi0 : i ≠ c0 := fun h => hy30 (h ▸ (mem_filter.mp (mem_of_mem_erase hi)).2)
        rw [hused6_ne0 i hi0, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv; exact hU3_disj v (mem_inter.mp hv).1 (hused3_sub i (mem_inter.mp hv).2)
      omega
    obtain ⟨_, _, _, _, _, _, hN9, hd9_y3, hd9_le⟩ :=
      hall_star_6_4_2 hT hc hpair hN8 hF3' hU3'.ge hM3
        (fun i hi => by
          have hi0 : i ≠ c0 := fun h => hy30 (h ▸ (mem_filter.mp (mem_of_mem_erase hi)).2)
          have hix3 : i ≠ cx3 := (mem_erase.mp hi).1
          refine ⟨(mem_filter.mp (mem_of_mem_erase hi)).2, ?_⟩
          have hnot6 : y3 ∉ usedV N6 i := by
            rw [hused6_ne0 i hi0]
            exact not_mem_usedV_addEdge (fun h => absurd h hix3) (not_mem_usedV_addEdge (fun _ => ⟨hy3_m.1, h23.symm⟩)
              (not_mem_usedV_addEdge (fun _ => ⟨hy3_m.1, h13.symm⟩) (not_mem_usedV_empty _ _)))
          have hnot7 : y3 ∉ usedV N7 i := by
            rw [usedV_addStar]; split_ifs with hiK
            · simp only [mem_insert, not_or]; exact ⟨h13.symm, fun h => hU1_disj y3 (h ▸ (hf1U i hiK).1) (by simp), hnot6⟩
            · exact hnot6
          rw [usedV_addStar]; split_ifs with hiK
          · simp only [mem_insert, not_or]; exact ⟨h23.symm, fun h => hU2_disj y3 (h ▸ (hf2U i hiK).1) (by simp), hnot7⟩
          · exact hnot7)
        (erase_subset x _)
        (fun v hv he => by
          have hnot6 : ({y3, v} : Blk) ∉ usedEdges N6 :=
            not_mem_usedEdges_addEdge_of_left_not_mem ⟨hy3_m.1, fun h => hs3_out (by simp [h])⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h23.symm, fun h => hs2_out (by simp [h])⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨h13.symm, fun h => hs1_out (by simp [h])⟩ (hs_not_N3 y3 v (hU3_disj v hv))))
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
          have hnot7 : ({y3, v} : Blk) ∉ N7 j := fun hj7 => by
            change ({y3, v} : Blk) ∈ addStar N6 y1 K1 f1 j at hj7
            rw [addStar] at hj7; split_ifs at hj7 with hiK
            · rcases mem_insert.mp hj7 with heq | hj6
              · have : y3 ∈ ({y1, f1 j} : Blk) := heq ▸ by simp
                rcases mem_insert.mp this with h | h; exact h13 h.symm; exact hU1_disj y3 (mem_singleton.mp h ▸ (hf1U j hiK).1) (by simp)
              · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj6⟩)
            · exact hnot6 (mem_biUnion.mpr ⟨j, mem_univ _, hj7⟩)
          change ({y3, v} : Blk) ∈ addStar N7 y2 K2 f2 j at hj
          rw [addStar] at hj; split_ifs at hj with hiK
          · rcases mem_insert.mp hj with heq | hj7
            · have : y3 ∈ ({y2, f2 j} : Blk) := heq ▸ by simp
              rcases mem_insert.mp this with h | h; exact h23 h.symm; exact hU2_disj y3 (mem_singleton.mp h ▸ (hf2U j hiK).1) (by simp)
            · exact hnot7 hj7
          · exact hnot7 hj)
    have hd6_x : 4 ≤ degN N6 x := by
      have g4 : degN N3 x ≤ degN N4 x := degN_addEdge_ge N3 c0 y1 s1 x; have g5 : degN N4 x ≤ degN N5 x := degN_addEdge_ge N4 c0 y2 s2 x; omega
    have hd6_y1 : 2 ≤ degN N6 y1 := by
      have g5 : degN N4 y1 ≤ degN N5 y1 := degN_addEdge_ge N4 c0 y2 s2 y1; have g6 : degN N5 y1 ≤ degN N6 y1 := degN_addEdge_ge N5 c0 x s3 y1; omega
    have hd6_y2 : 2 ≤ degN N6 y2 := by
      have g4 : degN N3 y2 ≤ degN N4 y2 := degN_addEdge_ge N3 c0 y1 s1 y2; have g6 : degN N5 y2 ≤ degN N6 y2 := degN_addEdge_ge N5 c0 x s3 y2; omega
    have hd6_y3 : 1 ≤ degN N6 y3 := by
      have g4 : degN N3 y3 ≤ degN N4 y3 := degN_addEdge_ge N3 c0 y1 s1 y3; have g5 : degN N4 y3 ≤ degN N5 y3 := degN_addEdge_ge N4 c0 y2 s2 y3
      have g6 : degN N5 y3 ≤ degN N6 y3 := degN_addEdge_ge N5 c0 x s3 y3; omega
    have hd8_y3 : 1 ≤ degN N8 y3 := by have := hd7_le y3; have := hd8_le y3; omega
    change degN _ y3 = degN N8 y3 + 2 at hd9_y3
    change ∀ w, degN N8 w ≤ degN _ w at hd9_le
    refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hd7_le x; have := hd8_le x; have := hd9_le x; omega) fun y hyd => ?_
    have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
    have hyR : y ∈ ({y1, y2, y3} : Blk) := hR_eq ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
    simp only [mem_insert, mem_singleton] at hyR
    rcases hyR with hy | hy | hy <;> rw [hy]
    · exact (by omega : 3 ≤ degN N7 y1).trans ((hd8_le y1).trans (hd9_le y1))
    · exact (by have := hd7_le y2; omega : 3 ≤ degN N8 y2).trans (hd9_le y2)
    · omega

set_option maxHeartbeats 400000 in
/-- Solves R = {y1, y2, y3} disjoint from tx given a color c0 with |colClass c c0| <= 1,
x in uncV c c0, and y1, y2 in uncV c c0. -/
theorem solve_03_with_singleton {T : Spc} (hT : Packing T) {x y1 y2 y3 : Pt}
    (hx : d T x = 1) (huniq : ∀ y, d T y = 1 → y = x)
    {c : ↑T → Col7}
    (hc : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ i : Col7, (colClass c i).card ≤ 2)
    (hR_eq : (univ.filter fun y => y ≠ x ∧ d T y = 2) = {y1, y2, y3})
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (hy1x : y1 ∈ pNbr T x) (hy2x : y2 ∈ pNbr T x) (hy3x : y3 ∈ pNbr T x)
    {c0 : Col7} (hc0_sing : (colClass c c0).card ≤ 1)
    (hx0 : x ∈ uncV c c0) (hy10 : y1 ∈ uncV c c0) (hy20 : y2 ∈ uncV c c0) :
    SaturatedRecovery T := by
  by_cases h12p : y2 ∈ pNbr T y1
  · by_cases h13p : y3 ∈ pNbr T y1
    · by_cases h23p : y3 ∈ pNbr T y2
      · exact solve_03_K3 hT hx huniq hc hpair hR_eq h12 h13 h23 hy1x hy2x hy3x h12p h13p h23p
      · exact solve_03_P3 hT hx huniq hc hpair hR_eq h12 h13 h23 hy1x hy2x hy3x h12p h13p h23p
    · by_cases h23p : y3 ∈ pNbr T y2
      · exact solve_03_P3 hT hx huniq hc hpair (by rw [hR_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h12.symm h23 h13 hy2x hy1x hy3x (pNbr_symm h12p) h23p h13p
      · exact solve_03_e1 hT hx huniq hc hpair hR_eq h12 h13 h23 hy1x hy2x hy3x h12p h13p h23p hc0_sing hx0 (Or.inl ⟨hy10, hy20⟩)
  · by_cases h13p : y3 ∈ pNbr T y1
    · by_cases h23p : y3 ∈ pNbr T y2
      · exact solve_03_P3 hT hx huniq hc hpair (by rw [hR_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h13.symm h23.symm h12 hy3x hy1x hy2x (pNbr_symm h13p) (pNbr_symm h23p) h12p
      · by_cases hy30 : y3 ∈ uncV c c0
        · exact solve_03_e1 hT hx huniq hc hpair (by rw [hR_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h13 h12 h23.symm hy1x hy3x hy2x h13p h12p (fun h => h23p (pNbr_symm h)) hc0_sing hx0 (Or.inl ⟨hy10, hy30⟩)
        · exact solve_03_e1 hT hx huniq hc hpair (by rw [hR_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h13.symm h23.symm h12 hy3x hy1x hy2x (pNbr_symm h13p) (fun h => h23p (pNbr_symm h)) h12p hc0_sing hx0 (Or.inr ⟨hy30, hy10, hy20⟩)
    · by_cases h23p : y3 ∈ pNbr T y2
      · by_cases hy30 : y3 ∈ uncV c c0
        · exact solve_03_e1 hT hx huniq hc hpair (by rw [hR_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h23 h12.symm h13.symm hy2x hy3x hy1x h23p (fun h => h12p (pNbr_symm h)) (fun h => h13p (pNbr_symm h)) hc0_sing hx0 (Or.inl ⟨hy20, hy30⟩)
        · exact solve_03_e1 hT hx huniq hc hpair (by rw [hR_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h23.symm h13.symm h12.symm hy3x hy2x hy1x (pNbr_symm h23p) (fun h => h13p (pNbr_symm h)) (fun h => h12p (pNbr_symm h)) hc0_sing hx0 (Or.inr ⟨hy30, hy20, hy10⟩)
      · exact solve_03_e0 hT hx huniq hc hpair hR_eq h12 h13 h23 hy1x hy2x hy3x h12p h13p h23p hc0_sing hx0 hy10 hy20

end E19M14Shared

namespace E19M14H2
open E19NineStar E19K7Core E19M15Balanced E19M14Core E19M14Shared
private lemma deg_le_five {T : Spc} (hT : Packing T) (v : Pt) : d T v ≤ 5 := by
  have := card_pNbr hT v; omega

/-- Universal triple b at |T| = 12: solves SaturatedRecovery T. -/
private lemma solve_universal_12 {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x) (h12 : T.card = 12)
    (b : Blk) (hb : b ∈ T) (hmeet : ∀ a ∈ T, (b ∩ a).Nonempty) :
    SaturatedRecovery T := by
  obtain ⟨c, hc, hpair0⟩ := E19M14Color.paired7_of_le14 hT (by omega) huniq
  have hpair : ∀ i : Col7, (colClass c i).card ≤ 2 := fun i => (card_colClass c i).le.trans (hpair0 i)
  let c0 : Col7 := c ⟨b, hb⟩
  have hcol0_sub : colClass c c0 ⊆ {b} := fun a ha => by
    obtain ⟨haT, hca⟩ := mem_colClass.mp ha
    by_contra hab
    exact hc ⟨a, haT⟩ ⟨b, hb⟩ (fun h => hab (mem_singleton.mpr (congrArg Subtype.val h)))
      (by rw [inter_comm]; exact hmeet a haT) hca
  have hc0_cl : (colClass c c0).card ≤ 1 := (card_le_card hcol0_sub).trans (by simp)
  let V9 := univ \ b
  have hV9_9 : V9.card = 9 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Packing.size hT b hb]
  have hV9_unc : V9 ⊆ uncV c c0 := fun v hv => by
    refine mem_uncV.mpr fun A hA => ?_
    have ht_eq : A.1 = b := mem_singleton.mp (hcol0_sub (mem_colClass.mpr ⟨A.2, hA⟩))
    exact ht_eq ▸ (mem_sdiff.mp hv).2
  -- Every v in b has d T v >= 4
  have hb_deg_ge4 : ∀ v ∈ b, 4 ≤ d T v := fun v hv => by
    have hsub : T.erase b ⊆ b.biUnion fun w => (T.filter fun t => w ∈ t).erase b := fun a ha => by
      obtain ⟨w, hw⟩ := hmeet a (mem_of_mem_erase ha)
      exact mem_biUnion.mpr ⟨w, (mem_inter.mp hw).1, mem_erase.mpr ⟨(mem_erase.mp ha).1,
        mem_filter.mpr ⟨mem_of_mem_erase ha, (mem_inter.mp hw).2⟩⟩⟩
    have h11 : 11 ≤ ∑ w ∈ b, (d T w - 1) := by
      have h1 := (card_le_card hsub).trans card_biUnion_le
      rw [card_erase_of_mem hb, h12] at h1
      exact h1.trans_eq (sum_congr rfl fun w hw => card_erase_of_mem (mem_filter.mpr ⟨hb, hw⟩))
    have hle8 : ∑ w ∈ b.erase v, (d T w - 1) ≤ 8 := by
      calc ∑ w ∈ b.erase v, (d T w - 1)
          ≤ ∑ _w ∈ b.erase v, 4 := sum_le_sum fun w _ => by have := deg_le_five hT w; omega
        _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, Packing.size hT b hb]
    have hsp := add_sum_erase b (fun w => d T w - 1) hv
    omega
  -- Every v in V9 has d T v <= 3
  have hV9_deg_le3 : ∀ v ∈ V9, d T v ≤ 3 := fun v hv => by
    have hvb : v ∉ b := (mem_sdiff.mp hv).2
    let Tv := T.filter fun t => v ∈ t
    have hhit : ∀ t ∈ Tv, ∃ w ∈ b, w ∈ t := fun t ht => by
      obtain ⟨w, hw⟩ := hmeet t (mem_filter.mp ht).1
      exact ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
    choose f hf using hhit
    have hinj : ∀ (t1 : Blk) (ht1 : t1 ∈ Tv) (t2 : Blk) (ht2 : t2 ∈ Tv), f t1 ht1 = f t2 ht2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      by_contra hne
      have hw_ne : f t1 ht1 ≠ v := fun h => hvb (h ▸ (hf t1 ht1).1)
      have hsub : ({v, f t1 ht1} : Blk) ⊆ t1 ∩ t2 := fun u hu => by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩
        · exact mem_inter.mpr ⟨(hf t1 ht1).2, heq ▸ (hf t2 ht2).2⟩
      have h2 := card_le_card hsub; rw [card_pair hw_ne.symm] at h2
      have h1 := Packing.linear hT t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne
      omega
    have hle : Tv.card ≤ b.card := by
      have hsub : Tv.attach.image (fun t => f t.1 t.2) ⊆ b := fun w hw => by
        obtain ⟨t, _, rfl⟩ := mem_image.mp hw; exact (hf t.1 t.2).1
      have hci : (Tv.attach.image fun t => f t.1 t.2).card = Tv.card := by
        rw [card_image_of_injective _ (fun t1 t2 h => Subtype.ext (hinj t1.1 t1.2 t2.1 t2.2 h)), card_attach]
      rw [← hci]; exact card_le_card hsub
    rw [Packing.size hT b hb] at hle; exact hle
  -- Every t in T.erase b has (t cap V9).card = 2
  have hhit2 : ∀ t ∈ T.erase b, (t ∩ V9).card = 2 := fun t ht => by
    have htT := mem_of_mem_erase ht
    have htb := (mem_erase.mp ht).1
    have h1_le : 1 ≤ (b ∩ t).card := card_pos.mpr (hmeet t htT)
    have hle_1 : (b ∩ t).card ≤ 1 := Packing.linear hT b hb t htT htb.symm
    have hsp : (t ∩ V9).card + (t ∩ b).card = t.card := by
      have hdisj : Disjoint (t ∩ V9) (t ∩ b) := disjoint_iff.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
        (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hv).1).2).2 (mem_inter.mp (mem_inter.mp hv).2).2)
      rw [← card_union_of_disjoint hdisj]
      congr 1; ext v; simp only [V9, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hv : v ∈ b <;> simp [hv]
    rw [inter_comm t b, Packing.size hT t htT] at hsp; omega
  have hxV9 : x ∈ V9 := mem_sdiff.mpr ⟨mem_univ _, fun h => by have := hb_deg_ge4 x h; omega⟩
  set R := univ.filter fun y => y ≠ x ∧ d T y = 2
  have hRV9 : R ⊆ V9 := fun y hy => mem_sdiff.mpr ⟨mem_univ _, fun h => by
    have := hb_deg_ge4 y h; have := (mem_filter.mp hy).2.2; omega⟩
  let S0 := (V9.erase x) \ R
  have hR_sub : R ⊆ V9.erase x := fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.1, hRV9 hy⟩
  have hS0_deg : ∀ v ∈ S0, d T v = 3 := fun v hv => by
    have hvV9 : v ∈ V9 := mem_of_mem_erase (mem_sdiff.mp hv).1
    have hvx : v ≠ x := (mem_erase.mp (mem_sdiff.mp hv).1).1
    have hvnR : v ∉ R := (mem_sdiff.mp hv).2
    have hfull := Packing.full hT v
    have hne1 : d T v ≠ 1 := fun h => hvx (huniq v h)
    have hne2 : d T v ≠ 2 := fun h => hvnR (mem_filter.mpr ⟨mem_univ _, hvx, h⟩)
    have hle3 := hV9_deg_le3 v hvV9; omega
  -- Double count sum_{v in V9} d T v = 22 => R.card = 3, S0.card = 5!
  have hsum_V9 : ∑ v ∈ V9, d T v = 22 := by
    have hdc : ∑ v ∈ V9, d T v = ∑ t ∈ T.erase b, (t ∩ V9).card := by
      have h1 : ∀ v ∈ V9, d T v = ((T.erase b).filter fun t => v ∈ t).card := fun v hv => by
        unfold d; congr 1; ext t; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨htT, hvt⟩ => ⟨⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hvt), htT⟩, hvt⟩,
          fun ⟨⟨_, htT⟩, hvt⟩ => ⟨htT, hvt⟩⟩
      rw [sum_congr rfl h1]
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    rw [hdc, sum_congr rfl hhit2, sum_const, smul_eq_mul, card_erase_of_mem hb, h12]
  have hR3 : R.card = 3 := by
    have h1 := add_sum_erase V9 (fun v => d T v) hxV9
    have h2 : ∑ v ∈ S0, d T v + ∑ v ∈ R, d T v = ∑ v ∈ V9.erase x, d T v := sum_sdiff hR_sub
    have hRsum : ∑ v ∈ R, d T v = 2 * R.card := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2.2, sum_const, smul_eq_mul, mul_comm]
    have hS0sum : ∑ v ∈ S0, d T v = 3 * S0.card := by
      rw [sum_congr rfl hS0_deg, sum_const, smul_eq_mul, mul_comm]
    have hS0card : S0.card = 8 - R.card := by rw [card_sdiff_of_subset hR_sub, card_erase_of_mem hxV9, hV9_9]
    have hRle8 : R.card ≤ 8 := (card_le_card hR_sub).trans (by rw [card_erase_of_mem hxV9, hV9_9])
    omega
  have hS0_5 : S0.card = 5 := by rw [card_sdiff_of_subset hR_sub, card_erase_of_mem hxV9, hV9_9, hR3]
  obtain ⟨y1, y2, y3, h12, h13, h23, hReq⟩ := card_eq_three.mp hR3
  by_cases hall_x : y1 ∈ pNbr T x ∧ y2 ∈ pNbr T x ∧ y3 ∈ pNbr T x
  · exact solve_03_with_singleton hT hx huniq hc hpair hReq h12 h13 h23 hall_x.1 hall_x.2.1 hall_x.2.2
      hc0_cl (hV9_unc hxV9) (hV9_unc (hRV9 (by rw [hReq]; simp))) (hV9_unc (hRV9 (by rw [hReq]; simp)))
  · -- WLOG a in R is not in pNbr T x (so tx cap V9 = {x, a}), b1, b2 in pNbr T x, and b1 in pNbr T a!
    have solve_ordered : ∀ {a b1 b2 : Pt},
        R = {a, b1, b2} → a ≠ b1 → a ≠ b2 → b1 ≠ b2 →
        a ∉ pNbr T x → b1 ∈ pNbr T x → b2 ∈ pNbr T x → b1 ∈ pNbr T a → SaturatedRecovery T := by
      intro a b1 b2 hRabe hab1 hab2 hb12 hax_np hb1x hb2x hb1a
      have ha_m : a ≠ x ∧ d T a = 2 := (mem_filter.mp (show a ∈ R by rw [hRabe]; simp)).2
      have hb1_m : b1 ≠ x ∧ d T b1 = 2 := (mem_filter.mp (show b1 ∈ R by rw [hRabe]; simp)).2
      have hb2_m : b2 ≠ x ∧ d T b2 = 2 := (mem_filter.mp (show b2 ∈ R by rw [hRabe]; simp)).2
      have haV9 : a ∈ V9 := hRV9 (by rw [hRabe]; simp)
      have hb1V9 : b1 ∈ V9 := hRV9 (by rw [hRabe]; simp)
      have hb2V9 : b2 ∈ V9 := hRV9 (by rw [hRabe]; simp)
      have hFx : (freeC c x).card = 6 := by have := card_freeC hc x; omega
      have hFa : (freeC c a).card = 5 := by have := card_freeC hc a; omega
      have hFb1 : (freeC c b1).card = 5 := by have := card_freeC hc b1; omega
      have hFb2 : (freeC c b2).card = 5 := by have := card_freeC hc b2; omega
      have hc0_fx : c0 ∈ freeC c x := mem_filter.mpr ⟨mem_univ _, hV9_unc hxV9⟩
      have hc0_fa : c0 ∈ freeC c a := mem_filter.mpr ⟨mem_univ _, hV9_unc haV9⟩
      have hc0_fb1 : c0 ∈ freeC c b1 := mem_filter.mpr ⟨mem_univ _, hV9_unc hb1V9⟩
      have hc0_fb2 : c0 ∈ freeC c b2 := mem_filter.mpr ⟨mem_univ _, hV9_unc hb2V9⟩
      -- S0-neighborhood bounds: each triple of T.erase b through v hits V9.erase v in 1 vertex!
      have hS0_miss' : ∀ v ∈ V9, v ∉ S0 → S0.card - d T v ≤ (pNbr T v ∩ S0).card := fun v hvV9 hvS0 => by
        let Tv := T.filter fun t => v ∈ t
        have hsub : S0 \ pNbr T v ⊆ Tv.biUnion fun t => (t ∩ V9).erase v := fun w hw => by
          obtain ⟨hwS0, hwnp⟩ := mem_sdiff.mp hw
          have hwV9 : w ∈ V9 := mem_of_mem_erase (mem_sdiff.mp hwS0).1
          have hwv : w ≠ v := fun h => hvS0 (h ▸ hwS0)
          have hex : ∃ t ∈ T, v ∈ t ∧ w ∈ t := by
            by_contra hnone; push Not at hnone
            exact hwnp (mem_filter.mpr ⟨mem_univ _, hwv, fun t ht ⟨hv', hw'⟩ => hnone t ht hv' hw'⟩)
          obtain ⟨t, htT, hvt, hwt⟩ := hex
          exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htT, hvt⟩, mem_erase.mpr ⟨hwv, mem_inter.mpr ⟨hwt, hwV9⟩⟩⟩
        have hle : (S0 \ pNbr T v).card ≤ d T v := by
          calc (S0 \ pNbr T v).card
              ≤ (Tv.biUnion fun t => (t ∩ V9).erase v).card := card_le_card hsub
            _ ≤ ∑ t ∈ Tv, ((t ∩ V9).erase v).card := card_biUnion_le
            _ ≤ ∑ _t ∈ Tv, 1 := sum_le_sum fun t ht => by
                have htT := (mem_filter.mp ht).1
                have hvt := (mem_filter.mp ht).2
                have htb : t ≠ b := fun h => (mem_sdiff.mp hvV9).2 (h ▸ hvt)
                rw [card_erase_of_mem (mem_inter.mpr ⟨hvt, hvV9⟩), hhit2 t (mem_erase.mpr ⟨htb, htT⟩)]
            _ = d T v := by rw [sum_const, smul_eq_mul, mul_one]
        have hsp := card_sdiff_add_card_inter S0 (pNbr T v); rw [inter_comm] at hsp; omega
      have hx_nS0 : x ∉ S0 := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      have ha_nS0 : a ∉ S0 := fun h => (mem_sdiff.mp h).2 (by rw [hRabe]; simp)
      have hb1_nS0 : b1 ∉ S0 := fun h => (mem_sdiff.mp h).2 (by rw [hRabe]; simp)
      have hb2_nS0 : b2 ∉ S0 := fun h => (mem_sdiff.mp h).2 (by rw [hRabe]; simp)
      -- Even without refined miss for a: S0.card = 5, d T x = 1 (4), d T a = 2 (3), d T b1 = 2 (3), d T b2 = 2 (3)!
      -- Wait: greedy order b1 (3), b2 (2), a (1), x (1) ALREADY WORKS with (3, 3, 3, 4)!
      have hb1_S0 : 3 ≤ (pNbr T b1 ∩ S0).card := by have := hS0_miss' b1 hb1V9 hb1_nS0; omega
      have hb2_S0 : 3 ≤ (pNbr T b2 ∩ S0).card := by have := hS0_miss' b2 hb2V9 hb2_nS0; omega
      have ha_S0 : 3 ≤ (pNbr T a ∩ S0).card := by have := hS0_miss' a haV9 ha_nS0; omega
      have hx_S0 : 4 ≤ (pNbr T x ∩ S0).card := by have := hS0_miss' x hxV9 hx_nS0; omega
      obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (pNbr T b1 ∩ S0).card)
      obtain ⟨s2, hs2⟩ := card_pos.mp (by have := pred_card_le_card_erase (s := pNbr T b2 ∩ S0) (a := s1); omega : 0 < ((pNbr T b2 ∩ S0).erase s1).card)
      have hs21 : s2 ≠ s1 := (mem_erase.mp hs2).1; have hs2_in := mem_of_mem_erase hs2
      obtain ⟨sa, hsa⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (pNbr T a ∩ S0) {s1, s2}
        have hi : ((pNbr T a ∩ S0) ∩ {s1, s2}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
        omega : 0 < ((pNbr T a ∩ S0) \ {s1, s2}).card)
      have hsa_in := (mem_sdiff.mp hsa).1
      have hsa1 : sa ≠ s1 := fun h => (mem_sdiff.mp hsa).2 (by simp [h])
      have hsa2 : sa ≠ s2 := fun h => (mem_sdiff.mp hsa).2 (by simp [h])
      obtain ⟨sx, hsx⟩ := card_pos.mp (by
        have hs := card_sdiff_add_card_inter (pNbr T x ∩ S0) {s1, s2, sa}
        have h3 : ({s1, s2, sa} : Blk).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
        have hi : ((pNbr T x ∩ S0) ∩ {s1, s2, sa}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
        omega : 0 < ((pNbr T x ∩ S0) \ {s1, s2, sa}).card)
      have hsx_in := (mem_sdiff.mp hsx).1
      have hsx1 : sx ≠ s1 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
      have hsx2 : sx ≠ s2 := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
      have hsxa : sx ≠ sa := fun h => (mem_sdiff.mp hsx).2 (by simp [h])
      have hS0_ne : ∀ z ∈ S0, z ≠ x ∧ z ≠ a ∧ z ≠ b1 ∧ z ≠ b2 := fun z hz =>
        ⟨fun h => hx_nS0 (h ▸ hz), fun h => ha_nS0 (h ▸ hz), fun h => hb1_nS0 (h ▸ hz), fun h => hb2_nS0 (h ▸ hz)⟩
      have hs1_ne := hS0_ne s1 (mem_inter.mp hs1).2
      have hs2_ne := hS0_ne s2 (mem_inter.mp hs2_in).2
      have hsa_ne := hS0_ne sa (mem_inter.mp hsa_in).2
      have hsx_ne := hS0_ne sx (mem_inter.mp hsx_in).2
      have hs1_u0 : s1 ∈ uncV c c0 := hV9_unc (mem_of_mem_erase (mem_sdiff.mp (mem_inter.mp hs1).2).1)
      have hs2_u0 : s2 ∈ uncV c c0 := hV9_unc (mem_of_mem_erase (mem_sdiff.mp (mem_inter.mp hs2_in).2).1)
      have hsa_u0 : sa ∈ uncV c c0 := hV9_unc (mem_of_mem_erase (mem_sdiff.mp (mem_inter.mp hsa_in).2).1)
      have hsx_u0 : sx ∈ uncV c c0 := hV9_unc (mem_of_mem_erase (mem_sdiff.mp (mem_inter.mp hsx_in).2).1)
      -- Start with the 4 c0-edges: N4 = {b1,s1}, {b2,s2}, {a,sa}, {x,sx} in c0!
      let N0 : Col7 → Spc := fun _ => ∅
      have he1 : ({b1, s1} : Blk) ∉ usedEdges N0 := not_mem_usedEdges_empty _
      let N1 := addEdge N0 c0 b1 s1
      have hN1 : Compat7 T c N1 := compat7_addEdge hT (compat7_empty c) hs1_ne.2.2.1.symm (mem_inter.mp hs1).1
        (hV9_unc hb1V9) hs1_u0 (not_mem_usedV_empty _ _) (not_mem_usedV_empty _ _) he1
      have he2 : ({b2, s2} : Blk) ∉ usedEdges N1 :=
        not_mem_usedEdges_addEdge_of_not_mem ⟨hs2_ne.2.2.1, hs21⟩ (not_mem_usedEdges_empty _)
      let N2 := addEdge N1 c0 b2 s2
      have hN2 : Compat7 T c N2 := compat7_addEdge hT hN1 hs2_ne.2.2.2.symm (mem_inter.mp hs2_in).1
        (hV9_unc hb2V9) hs2_u0
        (not_mem_usedV_addEdge (fun _ => ⟨hb12.symm, hs1_ne.2.2.2.symm⟩) (not_mem_usedV_empty _ _))
        (not_mem_usedV_addEdge (fun _ => ⟨hs2_ne.2.2.1, hs21⟩) (not_mem_usedV_empty _ _)) he2
      have he3 : ({a, sa} : Blk) ∉ usedEdges N2 :=
        not_mem_usedEdges_addEdge_of_not_mem ⟨hsa_ne.2.2.2, hsa2⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨hsa_ne.2.2.1, hsa1⟩ (not_mem_usedEdges_empty _))
      let N3 := addEdge N2 c0 a sa
      have hN3 : Compat7 T c N3 := compat7_addEdge hT hN2 hsa_ne.2.1.symm (mem_inter.mp hsa_in).1
        (hV9_unc haV9) hsa_u0
        (not_mem_usedV_addEdge (fun _ => ⟨hab2, hs2_ne.2.1.symm⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hab1, hs1_ne.2.1.symm⟩) (not_mem_usedV_empty _ _)))
        (not_mem_usedV_addEdge (fun _ => ⟨hsa_ne.2.2.2, hsa2⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hsa_ne.2.2.1, hsa1⟩) (not_mem_usedV_empty _ _))) he3
      have he4 : ({x, sx} : Blk) ∉ usedEdges N3 :=
        not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.1, hsxa⟩
          (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.2, hsx2⟩
            (not_mem_usedEdges_addEdge_of_not_mem ⟨hsx_ne.2.2.1, hsx1⟩ (not_mem_usedEdges_empty _)))
      let N4 := addEdge N3 c0 x sx
      have hN4 : Compat7 T c N4 := compat7_addEdge hT hN3 hsx_ne.1.symm (mem_inter.mp hsx_in).1
        (hV9_unc hxV9) hsx_u0
        (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hsa_ne.1.symm⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hb2_m.1.symm, hs2_ne.1.symm⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hb1_m.1.symm, hs1_ne.1.symm⟩) (not_mem_usedV_empty _ _))))
        (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.1, hsxa⟩)
          (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.2, hsx2⟩)
            (not_mem_usedV_addEdge (fun _ => ⟨hsx_ne.2.2.1, hsx1⟩) (not_mem_usedV_empty _ _)))) he4
      have hN4_ne0 : ∀ i : Col7, i ≠ c0 → usedV N4 i = ∅ := fun i hi0 => by
        rw [usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0,
          usedV_addEdge, if_neg hi0, usedV_addEdge, if_neg hi0, usedV_empty]
      have hi1 : degN N1 b1 = degN N0 b1 + 1 ∧ degN N1 s1 = degN N0 s1 + 1 := degN_addEdge_inc N0 c0 he1
      have hi2 : degN N2 b2 = degN N1 b2 + 1 ∧ degN N2 s2 = degN N1 s2 + 1 := degN_addEdge_inc N1 c0 he2
      have hi3 : degN N3 a = degN N2 a + 1 ∧ degN N3 sa = degN N2 sa + 1 := degN_addEdge_inc N2 c0 he3
      have hi4 : degN N4 x = degN N3 x + 1 ∧ degN N4 sx = degN N3 sx + 1 := degN_addEdge_inc N3 c0 he4
      have hdeg4 : 1 ≤ degN N4 x ∧ 1 ≤ degN N4 a ∧ 1 ≤ degN N4 b1 ∧ 1 ≤ degN N4 b2 := by
        have g1 : ∀ v, degN N1 v ≤ degN N2 v := fun v => degN_addEdge_ge N1 c0 b2 s2 v
        have g2 : ∀ v, degN N2 v ≤ degN N3 v := fun v => degN_addEdge_ge N2 c0 a sa v
        have g3 : ∀ v, degN N3 v ≤ degN N4 v := fun v => degN_addEdge_ge N3 c0 x sx v
        exact ⟨by omega, by have := g3 a; omega, by have := g1 b1; have := g2 b1; have := g3 b1; omega,
          by have := g2 b2; have := g3 b2; omega⟩
      -- Helper: any edge inside {x, a, b1, b2} is not in usedEdges N4 (all N4 edges contain an S0 vertex!)
      have hnot_N4_R : ∀ u v : Pt, u ∉ S0 → v ∉ S0 → ({u, v} : Blk) ∉ usedEdges N4 := fun u v hu hv =>
        not_mem_usedEdges_addEdge (fun h => by
          have : sx ∈ ({u, v} : Blk) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact hu (mem_inter.mp hsx_in).2; exact hv (mem_inter.mp hsx_in).2)
          (not_mem_usedEdges_addEdge (fun h => by
            have : sa ∈ ({u, v} : Blk) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact hu (mem_inter.mp hsa_in).2; exact hv (mem_inter.mp hsa_in).2)
            (not_mem_usedEdges_addEdge (fun h => by
              have : s2 ∈ ({u, v} : Blk) := h ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact hu (mem_inter.mp hs2_in).2; exact hv (mem_inter.mp hs2_in).2)
              (not_mem_usedEdges_addEdge (fun h => by
                have : s1 ∈ ({u, v} : Blk) := h ▸ by simp
                simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact hu (mem_inter.mp hs1).2; exact hv (mem_inter.mp hs1).2)
                (not_mem_usedEdges_empty _))))
      -- Common intersection bounds
      have hc_ab1 : 3 ≤ (freeC c a ∩ freeC c b1).card := by have := inter_card_ge_of_univ7 (A := freeC c a) (B := freeC c b1); omega
      have hc_ab2 : 3 ≤ (freeC c a ∩ freeC c b2).card := by have := inter_card_ge_of_univ7 (A := freeC c a) (B := freeC c b2); omega
      have hc_b12 : 3 ≤ (freeC c b1 ∩ freeC c b2).card := by have := inter_card_ge_of_univ7 (A := freeC c b1) (B := freeC c b2); omega
      have hc_xb1 : 4 ≤ (freeC c x ∩ freeC c b1).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c b1); omega
      have hc_xb2 : 4 ≤ (freeC c x ∩ freeC c b2).card := by have := inter_card_ge_of_univ7 (A := freeC c x) (B := freeC c b2); omega
      -- Always pick c1 in (freeC a cap freeC b1) \ {c0} and add {a, b1}
      obtain ⟨c1, hc1⟩ := card_pos.mp (by
        have := pred_card_le_card_erase (s := freeC c a ∩ freeC c b1) (a := c0); omega : 0 < ((freeC c a ∩ freeC c b1).erase c0).card)
      have hc1_0 : c1 ≠ c0 := (mem_erase.mp hc1).1
      have hc1_in := mem_of_mem_erase hc1
      have he5 : ({a, b1} : Blk) ∉ usedEdges N4 := hnot_N4_R a b1 ha_nS0 hb1_nS0
      let N5 := addEdge N4 c1 a b1
      have hN5 : Compat7 T c N5 := compat7_addEdge hT hN4 hab1 hb1a
        (mem_filter.mp (mem_inter.mp hc1_in).1).2 (mem_filter.mp (mem_inter.mp hc1_in).2).2
        (by rw [hN4_ne0 c1 hc1_0]; simp) (by rw [hN4_ne0 c1 hc1_0]; simp) he5
      have hi5 : degN N5 a = degN N4 a + 1 ∧ degN N5 b1 = degN N4 b1 + 1 := degN_addEdge_inc N4 c1 he5
      -- Subcase 2a: b2 in pNbr T a
      by_cases hb2a : b2 ∈ pNbr T a
      · obtain ⟨c2, hc2⟩ := card_pos.mp (by
          have hs := card_sdiff_add_card_inter (freeC c a ∩ freeC c b2) {c0, c1}
          have hi : ((freeC c a ∩ freeC c b2) ∩ {c0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
          omega : 0 < ((freeC c a ∩ freeC c b2) \ {c0, c1}).card)
        have hc2_in := (mem_sdiff.mp hc2).1
        have hc2_0 : c2 ≠ c0 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
        have hc2_1 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
        obtain ⟨c3, hc3⟩ := card_pos.mp (by
          have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b1) {c0, c1}
          have hi : ((freeC c x ∩ freeC c b1) ∩ {c0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
          omega : 0 < ((freeC c x ∩ freeC c b1) \ {c0, c1}).card)
        have hc3_in := (mem_sdiff.mp hc3).1
        have hc3_0 : c3 ≠ c0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
        have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
        obtain ⟨c4, hc4⟩ := card_pos.mp (by
          have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b2) {c0, c2, c3}
          have h3 : ({c0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
          have hi : ((freeC c x ∩ freeC c b2) ∩ {c0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
          omega : 0 < ((freeC c x ∩ freeC c b2) \ {c0, c2, c3}).card)
        have hc4_in := (mem_sdiff.mp hc4).1
        have hc4_0 : c4 ≠ c0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
        have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
        have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
        have he6 : ({a, b2} : Blk) ∉ usedEdges N5 :=
          not_mem_usedEdges_addEdge (pair_ne_left_eq hab2 hb12.symm hab1) (hnot_N4_R a b2 ha_nS0 hb2_nS0)
        let N6 := addEdge N5 c2 a b2
        have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hab2 hb2a
          (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
          (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN4_ne0 c2 hc2_0]; simp))
          (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN4_ne0 c2 hc2_0]; simp)) he6
        have he7 : ({x, b1} : Blk) ∉ usedEdges N6 :=
          not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb2_m.1.symm⟩
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩ (hnot_N4_R x b1 hx_nS0 hb1_nS0))
        let N7 := addEdge N6 c3 x b1
        have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hb1_m.1.symm hb1x
          (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
          (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb2_m.1.symm⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp)))
          (not_mem_usedV_addEdge (fun _ => ⟨hab1.symm, hb12⟩)
            (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp))) he7
        have he8 : ({x, b2} : Blk) ∉ usedEdges N7 :=
          not_mem_usedEdges_addEdge (pair_ne_left_eq hb2_m.1.symm hb12.symm hb1_m.1.symm)
            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb2_m.1.symm⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩ (hnot_N4_R x b2 hx_nS0 hb2_nS0)))
        let N8 := addEdge N7 c4 x b2
        have hN8 : Compat7 T c N8 := compat7_addEdge hT hN7 hb2_m.1.symm hb2x
          (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
          (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
            (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
              (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb1_m.1.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp))))
          (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
            (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
              (not_mem_usedV_addEdge (fun _ => ⟨hab2.symm, hb12.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp)))) he8
        -- Finish x via hall_star_6_3_1 with M = 0!
        let Fx' := (freeC c x) \ {c0, c3, c4}
        have hFx' : Fx'.card = 3 := by
          have hsub : ({c0, c3, c4} : Finset Col7) ⊆ freeC c x := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
            · exact hc0_fx
            · exact (mem_inter.mp hc3_in).1
            · exact (mem_inter.mp hc4_in).1
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
        let Ux' := (pNbr T x) \ {b1, b2, sx}
        have hUx' : 6 ≤ Ux'.card := by
          have hpx : (pNbr T x).card = 9 := by have := card_pNbr hT x; omega
          have hsub : ({b1, b2, sx} : Blk) ⊆ pNbr T x := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
            · exact hb1x
            · exact hb2x
            · exact (mem_inter.mp hsx_in).1
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hb12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm, hpx]
        have hMx0 : ∑ i ∈ Fx', (Ux' ∩ usedV N8 i).card ≤ 2 := by
          have h0 : ∀ i ∈ Fx', (Ux' ∩ usedV N8 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
            obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
            have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
            have hv_ne : v ≠ a ∧ v ≠ b1 ∧ v ≠ b2 :=
              ⟨fun h => hax_np (h ▸ (mem_sdiff.mp hvU).1), fun h => (mem_sdiff.mp hvU).2 (by simp [h]), fun h => (mem_sdiff.mp hvU).2 (by simp [h])⟩
            exact not_mem_usedV_addEdge (fun h => absurd h hi4)
              (not_mem_usedV_addEdge (fun h => absurd h hi3)
                (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.2⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.1⟩) (by rw [hN4_ne0 i hi0]; simp)))) hvu)
          rw [sum_congr rfl h0, sum_const_zero]; omega
        obtain ⟨Kx, fx, _, _, _, _, hN9, hd9x, hd9_le⟩ :=
          hall_star_6_3_1 hT hc hpair hN8 hFx' hUx' hMx0
            (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
              have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              exact not_mem_usedV_addEdge (fun h => absurd h hi4)
                (not_mem_usedV_addEdge (fun h => absurd h hi3)
                  (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb2_m.1.symm⟩)
                    (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb1_m.1.symm⟩) (by rw [hN4_ne0 i hi0]; simp))))⟩)
            sdiff_subset
            (fun v hv => by
              have hvp := (mem_sdiff.mp hv).1
              have hvx : v ≠ x := (mem_filter.mp hvp).2.1
              have hvn : v ≠ b1 ∧ v ≠ b2 ∧ v ≠ sx := by
                have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
              exact not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hb2_m.1.symm)
                (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hb1_m.1.symm)
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb2_m.1.symm⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hsa_ne.1.symm⟩
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1.symm, hs2_ne.1.symm⟩
                            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _)))))))))
        have hi6 : degN N6 a = degN N5 a + 1 ∧ degN N6 b2 = degN N5 b2 + 1 := degN_addEdge_inc N5 c2 he6
        have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 b1 = degN N6 b1 + 1 := degN_addEdge_inc N6 c3 he7
        have hi8 : degN N8 x = degN N7 x + 1 ∧ degN N8 b2 = degN N7 b2 + 1 := degN_addEdge_inc N7 c4 he8
        have hle8 : ∀ v, degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v ∧ degN N7 v ≤ degN N8 v := fun v =>
          ⟨degN_addEdge_ge N4 c1 a b1 v, degN_addEdge_ge N5 c2 a b2 v, degN_addEdge_ge N6 c3 x b1 v, degN_addEdge_ge N7 c4 x b2 v⟩
        refine recovery_of_compat7 hT hx huniq hc hN9 (by have := hle8 x; omega) fun y hyd => ?_
        have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
        have hyR : y ∈ ({a, b1, b2} : Blk) := hRabe ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
        simp only [mem_insert, mem_singleton] at hyR
        rcases hyR with hy | hy | hy <;> rw [hy]
        · have := hle8 a; have := hd9_le a; omega
        · have := hle8 b1; have := hd9_le b1; omega
        · have := hle8 b2; have := hd9_le b2; omega
      · -- b2 not in pNbr T a! Split on b2 in pNbr T b1 vs not.
        by_cases hb21 : b2 ∈ pNbr T b1
        · -- Subcase 2b: b2 in pNbr T b1
          obtain ⟨c2, hc2⟩ := card_pos.mp (by
            have hs := card_sdiff_add_card_inter (freeC c b1 ∩ freeC c b2) {c0, c1}
            have hi : ((freeC c b1 ∩ freeC c b2) ∩ {c0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
            omega : 0 < ((freeC c b1 ∩ freeC c b2) \ {c0, c1}).card)
          have hc2_in := (mem_sdiff.mp hc2).1
          have hc2_0 : c2 ≠ c0 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
          have hc2_1 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2).2 (by simp [h])
          obtain ⟨c3, hc3⟩ := card_pos.mp (by
            have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b1) {c0, c1, c2}
            have h3 : ({c0, c1, c2} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
            have hi : ((freeC c x ∩ freeC c b1) ∩ {c0, c1, c2}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
            omega : 0 < ((freeC c x ∩ freeC c b1) \ {c0, c1, c2}).card)
          have hc3_in := (mem_sdiff.mp hc3).1
          have hc3_0 : c3 ≠ c0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
          have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
          have hc3_2 : c3 ≠ c2 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
          obtain ⟨c4, hc4⟩ := card_pos.mp (by
            have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b2) {c0, c2, c3}
            have h3 : ({c0, c2, c3} : Finset Col7).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
            have hi : ((freeC c x ∩ freeC c b2) ∩ {c0, c2, c3}).card ≤ 3 := (card_le_card inter_subset_right).trans h3
            omega : 0 < ((freeC c x ∩ freeC c b2) \ {c0, c2, c3}).card)
          have hc4_in := (mem_sdiff.mp hc4).1
          have hc4_0 : c4 ≠ c0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
          have hc4_2 : c4 ≠ c2 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
          have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
          have he6 : ({b1, b2} : Blk) ∉ usedEdges N5 :=
            not_mem_usedEdges_addEdge_of_not_mem ⟨hab2.symm, hb12.symm⟩ (hnot_N4_R b1 b2 hb1_nS0 hb2_nS0)
          let N6 := addEdge N5 c2 b1 b2
          have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hb12 hb21
            (mem_filter.mp (mem_inter.mp hc2_in).1).2 (mem_filter.mp (mem_inter.mp hc2_in).2).2
            (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN4_ne0 c2 hc2_0]; simp))
            (not_mem_usedV_addEdge (fun h => absurd h hc2_1) (by rw [hN4_ne0 c2 hc2_0]; simp)) he6
          have he7 : ({x, b1} : Blk) ∉ usedEdges N6 :=
            not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hb2_m.1.symm⟩
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩ (hnot_N4_R x b1 hx_nS0 hb1_nS0))
          let N7 := addEdge N6 c3 x b1
          have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hb1_m.1.symm hb1x
            (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
            (not_mem_usedV_addEdge (fun h => absurd h hc3_2)
              (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp)))
            (not_mem_usedV_addEdge (fun h => absurd h hc3_2)
              (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp))) he7
          have he8 : ({x, b2} : Blk) ∉ usedEdges N7 :=
            not_mem_usedEdges_addEdge (pair_ne_left_eq hb2_m.1.symm hb12.symm hb1_m.1.symm)
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hb2_m.1.symm⟩
                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩ (hnot_N4_R x b2 hx_nS0 hb2_nS0)))
          let N8 := addEdge N7 c4 x b2
          have hN8 : Compat7 T c N8 := compat7_addEdge hT hN7 hb2_m.1.symm hb2x
            (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
            (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
              (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
                (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb1_m.1.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp))))
            (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
              (not_mem_usedV_addEdge (fun h => absurd h hc4_2)
                (not_mem_usedV_addEdge (fun _ => ⟨hab2.symm, hb12.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp)))) he8
          -- Step 1: finish a via hall_star_5_3_1 (M = 0)
          let Fa' := (freeC c a) \ {c0, c1}
          have hFa' : Fa'.card = 3 := by
            have hsub : ({c0, c1} : Finset Col7) ⊆ freeC c a := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hc0_fa; exact (mem_inter.mp hc1_in).1
            rw [card_sdiff_of_subset hsub, card_pair hc1_0.symm, hFa]
          let Ua' := (pNbr T a) \ {b1, sa}
          have hUa' : 5 ≤ Ua'.card := by
            have hpa : (pNbr T a).card = 7 := by have := card_pNbr hT a; omega
            have hsub : ({b1, sa} : Blk) ⊆ pNbr T a := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hb1a; exact (mem_inter.mp hsa_in).1
            rw [card_sdiff_of_subset hsub, card_pair hsa_ne.2.2.1.symm, hpa]
          have hxa_np : x ∉ pNbr T a := fun h => hax_np (pNbr_symm h)
          have hMa0 : ∑ i ∈ Fa', (Ua' ∩ usedV N8 i).card ≤ 1 := by
            have h0 : ∀ i ∈ Fa', (Ua' ∩ usedV N8 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
              have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hvp := (mem_sdiff.mp hvU).1
              have hv_ne : v ≠ x ∧ v ≠ b1 ∧ v ≠ b2 :=
                ⟨fun h => hxa_np (h ▸ hvp), fun h => (mem_sdiff.mp hvU).2 (by simp [h]), fun h => hb2a (h ▸ hvp)⟩
              exact not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.2⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.1⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.2.1, hv_ne.2.2⟩)
                    (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN4_ne0 i hi0]; simp)))) hvu)
            rw [sum_congr rfl h0, sum_const_zero]; omega
          obtain ⟨Ka, fa, _, hKa1, hfaU, _, hN9, hd9a, hd9_le⟩ :=
            hall_star_5_3_1 hT hc hpair hN8 hFa' hUa' hMa0
              (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
                have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                exact not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, hab2⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, hab1⟩)
                    (not_mem_usedV_addEdge (fun _ => ⟨hab1, hab2⟩)
                      (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN4_ne0 i hi0]; simp))))⟩)
              sdiff_subset
              (fun v hv => by
                have hvp := (mem_sdiff.mp hv).1
                have hva : v ≠ a := (mem_filter.mp hvp).2.1
                have hvn : v ≠ b1 ∧ v ≠ sa := by
                  have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hab2⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hab1⟩
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab1, hab2⟩
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hva.symm hvn.1 hab1)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hsx_ne.2.1.symm⟩
                          (not_mem_usedEdges_addEdge (pair_ne_left_eq hva.symm hvn.2 hsa_ne.2.1.symm)
                            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab2, hs2_ne.2.1.symm⟩
                              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab1, hs1_ne.2.1.symm⟩ (not_mem_usedEdges_empty _)))))))))
          let N9 := addStar N8 a Ka fa
          change degN N9 a = degN N8 a + 1 at hd9a
          change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
          -- Step 2: finish x via hall_star_6_3_1 (M <= 1)
          let Fx' := (freeC c x) \ {c0, c3, c4}
          have hFx' : Fx'.card = 3 := by
            have hsub : ({c0, c3, c4} : Finset Col7) ⊆ freeC c x := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
              · exact hc0_fx
              · exact (mem_inter.mp hc3_in).1
              · exact (mem_inter.mp hc4_in).1
            rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
          let Ux' := (pNbr T x) \ {b1, b2, sx}
          have hUx' : 6 ≤ Ux'.card := by
            have hpx : (pNbr T x).card = 9 := by have := card_pNbr hT x; omega
            have hsub : ({b1, b2, sx} : Blk) ⊆ pNbr T x := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
              · exact hb1x
              · exact hb2x
              · exact (mem_inter.mp hsx_in).1
            rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hb12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm, hpx]
          have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N9 i).card ≤ 2 := by
            calc ∑ i ∈ Fx', (Ux' ∩ usedV N9 i).card
                ≤ ∑ i ∈ Fx', (if i ∈ Ka then 1 else 0) := sum_le_sum fun i hi => by
                  have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hsub : Ux' ∩ usedV N9 i ⊆ if i ∈ Ka then {fa i} else ∅ := fun v hv => by
                    obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                    have hv_ne : v ≠ a ∧ v ≠ b1 ∧ v ≠ b2 :=
                      ⟨fun h => hax_np (h ▸ (mem_sdiff.mp hvU).1), fun h => (mem_sdiff.mp hvU).2 (by simp [h]), fun h => (mem_sdiff.mp hvU).2 (by simp [h])⟩
                    have hnot8 : v ∉ usedV N8 i :=
                      not_mem_usedV_addEdge (fun h => absurd h hi4)
                        (not_mem_usedV_addEdge (fun h => absurd h hi3)
                          (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.2.1, hv_ne.2.2⟩)
                            (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.1⟩) (by rw [hN4_ne0 i hi0]; simp))))
                    rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
                    · simp only [mem_insert] at hvu
                      rcases hvu with rfl | rfl | h8; exact absurd rfl hv_ne.1; exact mem_singleton.mpr rfl; exact absurd h8 hnot8
                    · exact absurd hvu hnot8
                  exact (card_le_card hsub).trans (by split_ifs <;> simp)
              _ ≤ Ka.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
              _ ≤ 2 := by omega
          obtain ⟨Kx, fx, _, _, _, _, hN10, hd10x, hd10_le⟩ :=
            hall_star_6_3_1 hT hc hpair hN9 hFx' hUx' hMx
              (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
                have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hnot8 : x ∉ usedV N8 i :=
                  not_mem_usedV_addEdge (fun h => absurd h hi4)
                    (not_mem_usedV_addEdge (fun h => absurd h hi3)
                      (not_mem_usedV_addEdge (fun _ => ⟨hb1_m.1.symm, hb2_m.1.symm⟩)
                        (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb1_m.1.symm⟩) (by rw [hN4_ne0 i hi0]; simp))))
                rw [usedV_addStar]; split_ifs with hiK
                · simp only [mem_insert, not_or]
                  exact ⟨ha_m.1.symm, fun h => hxa_np (h ▸ (mem_sdiff.mp (hfaU i hiK).1).1), hnot8⟩
                · exact hnot8⟩)
              sdiff_subset
              (fun v hv he => by
                obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
                change ({x, v} : Blk) ∈ addStar N8 a Ka fa j at hj
                rw [addStar] at hj; split_ifs at hj with hjK
                · rcases mem_insert.mp hj with heq | hj8
                  · have hx_in : x ∈ ({a, fa j} : Blk) := heq ▸ by simp
                    simp only [mem_insert, mem_singleton] at hx_in
                    rcases hx_in with h | h; exact ha_m.1 h.symm; exact hxa_np (h ▸ (mem_sdiff.mp (hfaU j hjK).1).1)
                  · have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
                    have hvn : v ≠ b1 ∧ v ≠ b2 ∧ v ≠ sx := by
                      have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                    exact not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hb2_m.1.symm)
                      (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hb1_m.1.symm)
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hb2_m.1.symm⟩
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩
                            (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hsa_ne.1.symm⟩
                                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1.symm, hs2_ne.1.symm⟩
                                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _))))))))
                      (mem_biUnion.mpr ⟨j, mem_univ _, hj8⟩)
                · have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
                  have hvn : v ≠ b1 ∧ v ≠ b2 ∧ v ≠ sx := by
                    have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                  exact not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hb2_m.1.symm)
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hb1_m.1.symm)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hb2_m.1.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩
                          (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hsa_ne.1.symm⟩
                              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1.symm, hs2_ne.1.symm⟩
                                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _))))))))
                    (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
          let N10 := addStar N9 x Kx fx
          change Compat7 T c N10 at hN10
          change degN N10 x = degN N9 x + 1 at hd10x
          change ∀ w, degN N9 w ≤ degN N10 w at hd10_le
          have hi6 : degN N6 b1 = degN N5 b1 + 1 ∧ degN N6 b2 = degN N5 b2 + 1 := degN_addEdge_inc N5 c2 he6
          have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 b1 = degN N6 b1 + 1 := degN_addEdge_inc N6 c3 he7
          have hi8 : degN N8 x = degN N7 x + 1 ∧ degN N8 b2 = degN N7 b2 + 1 := degN_addEdge_inc N7 c4 he8
          have hle8 : ∀ v, degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v ∧ degN N7 v ≤ degN N8 v := fun v =>
            ⟨degN_addEdge_ge N4 c1 a b1 v, degN_addEdge_ge N5 c2 b1 b2 v, degN_addEdge_ge N6 c3 x b1 v, degN_addEdge_ge N7 c4 x b2 v⟩
          refine recovery_of_compat7 hT hx huniq hc hN10 (by have := hle8 x; have := hd9_le x; omega) fun y hyd => ?_
          have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
          have hyR : y ∈ ({a, b1, b2} : Blk) := hRabe ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
          simp only [mem_insert, mem_singleton] at hyR
          rcases hyR with hy | hy | hy <;> rw [hy]
          · have := hle8 a; have := hd10_le a; omega
          · have := hle8 b1; have := hd9_le b1; have := hd10_le b1; omega
          · have := hle8 b2; have := hd9_le b2; have := hd10_le b2; omega
        · -- Subcase 2c: b2 not in pNbr T a AND b2 not in pNbr T b1!
          obtain ⟨c3, hc3⟩ := card_pos.mp (by
            have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b1) {c0, c1}
            have hi : ((freeC c x ∩ freeC c b1) ∩ {c0, c1}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
            omega : 0 < ((freeC c x ∩ freeC c b1) \ {c0, c1}).card)
          have hc3_in := (mem_sdiff.mp hc3).1
          have hc3_0 : c3 ≠ c0 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
          have hc3_1 : c3 ≠ c1 := fun h => (mem_sdiff.mp hc3).2 (by simp [h])
          obtain ⟨c4, hc4⟩ := card_pos.mp (by
            have hs := card_sdiff_add_card_inter (freeC c x ∩ freeC c b2) {c0, c3}
            have hi : ((freeC c x ∩ freeC c b2) ∩ {c0, c3}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
            omega : 0 < ((freeC c x ∩ freeC c b2) \ {c0, c3}).card)
          have hc4_in := (mem_sdiff.mp hc4).1
          have hc4_0 : c4 ≠ c0 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
          have hc4_3 : c4 ≠ c3 := fun h => (mem_sdiff.mp hc4).2 (by simp [h])
          have he6 : ({x, b1} : Blk) ∉ usedEdges N5 :=
            not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩ (hnot_N4_R x b1 hx_nS0 hb1_nS0)
          let N6 := addEdge N5 c3 x b1
          have hN6 : Compat7 T c N6 := compat7_addEdge hT hN5 hb1_m.1.symm hb1x
            (mem_filter.mp (mem_inter.mp hc3_in).1).2 (mem_filter.mp (mem_inter.mp hc3_in).2).2
            (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp))
            (not_mem_usedV_addEdge (fun h => absurd h hc3_1) (by rw [hN4_ne0 c3 hc3_0]; simp)) he6
          have he7 : ({x, b2} : Blk) ∉ usedEdges N6 :=
            not_mem_usedEdges_addEdge (pair_ne_left_eq hb2_m.1.symm hb12.symm hb1_m.1.symm)
              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩ (hnot_N4_R x b2 hx_nS0 hb2_nS0))
          let N7 := addEdge N6 c4 x b2
          have hN7 : Compat7 T c N7 := compat7_addEdge hT hN6 hb2_m.1.symm hb2x
            (mem_filter.mp (mem_inter.mp hc4_in).1).2 (mem_filter.mp (mem_inter.mp hc4_in).2).2
            (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
              (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb1_m.1.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp)))
            (not_mem_usedV_addEdge (fun h => absurd h hc4_3)
              (not_mem_usedV_addEdge (fun _ => ⟨hab2.symm, hb12.symm⟩) (by rw [hN4_ne0 c4 hc4_0]; simp))) he7
          -- Step 1: finish a via hall_star_5_3_1 (M = 0)
          let Fa' := (freeC c a) \ {c0, c1}
          have hFa' : Fa'.card = 3 := by
            have hsub : ({c0, c1} : Finset Col7) ⊆ freeC c a := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hc0_fa; exact (mem_inter.mp hc1_in).1
            rw [card_sdiff_of_subset hsub, card_pair hc1_0.symm, hFa]
          let Ua' := (pNbr T a) \ {b1, sa}
          have hUa' : 5 ≤ Ua'.card := by
            have hpa : (pNbr T a).card = 7 := by have := card_pNbr hT a; omega
            have hsub : ({b1, sa} : Blk) ⊆ pNbr T a := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hb1a; exact (mem_inter.mp hsa_in).1
            rw [card_sdiff_of_subset hsub, card_pair hsa_ne.2.2.1.symm, hpa]
          have hxa_np : x ∉ pNbr T a := fun h => hax_np (pNbr_symm h)
          have hMa0 : ∑ i ∈ Fa', (Ua' ∩ usedV N7 i).card ≤ 1 := by
            have h0 : ∀ i ∈ Fa', (Ua' ∩ usedV N7 i).card = 0 := fun i hi => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
              have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
              have hvp := (mem_sdiff.mp hvU).1
              have hv_ne : v ≠ x ∧ v ≠ b1 ∧ v ≠ b2 :=
                ⟨fun h => hxa_np (h ▸ hvp), fun h => (mem_sdiff.mp hvU).2 (by simp [h]), fun h => hb2a (h ▸ hvp)⟩
              exact not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.2⟩)
                (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.1⟩)
                  (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN4_ne0 i hi0]; simp))) hvu)
            rw [sum_congr rfl h0, sum_const_zero]; omega
          obtain ⟨Ka, fa, _, hKa1, hfaU, _, hN8, hd8a, hd8_le⟩ :=
            hall_star_5_3_1 hT hc hpair hN7 hFa' hUa' hMa0
              (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
                have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi1 : i ≠ c1 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                exact not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, hab2⟩)
                  (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1, hab1⟩)
                    (not_mem_usedV_addEdge (fun h => absurd h hi1) (by rw [hN4_ne0 i hi0]; simp)))⟩)
              sdiff_subset
              (fun v hv => by
                have hvp := (mem_sdiff.mp hv).1; have hva : v ≠ a := (mem_filter.mp hvp).2.1
                have hvn : v ≠ b1 ∧ v ≠ sa := by
                  have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                exact not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hab2⟩
                  (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hab1⟩
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hva.symm hvn.1 hab1)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1, hsx_ne.2.1.symm⟩
                        (not_mem_usedEdges_addEdge (pair_ne_left_eq hva.symm hvn.2 hsa_ne.2.1.symm)
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab2, hs2_ne.2.1.symm⟩
                            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab1, hs1_ne.2.1.symm⟩ (not_mem_usedEdges_empty _))))))))
          let N8 := addStar N7 a Ka fa
          change degN N8 a = degN N7 a + 1 at hd8a
          change ∀ w, degN N7 w ≤ degN N8 w at hd8_le
          -- Step 2: finish b2 via hall_star_5_3_1 (M <= 1)
          let Fb2' := (freeC c b2) \ {c0, c4}
          have hFb2' : Fb2'.card = 3 := by
            have hsub : ({c0, c4} : Finset Col7) ⊆ freeC c b2 := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hc0_fb2; exact (mem_inter.mp hc4_in).2
            rw [card_sdiff_of_subset hsub, card_pair hc4_0.symm, hFb2]
          let Ub2' := (pNbr T b2) \ {x, s2}
          have hUb2' : 5 ≤ Ub2'.card := by
            have hpb2 : (pNbr T b2).card = 7 := by have := card_pNbr hT b2; omega
            have hsub : ({x, s2} : Blk) ⊆ pNbr T b2 := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact pNbr_symm hb2x; exact (mem_inter.mp hs2_in).1
            rw [card_sdiff_of_subset hsub, card_pair hs2_ne.1.symm, hpb2]
          have hab2_np : a ∉ pNbr T b2 := fun h => hb2a (pNbr_symm h)
          have hb1b2_np : b1 ∉ pNbr T b2 := fun h => hb21 (pNbr_symm h)
          have hMb2 : ∑ i ∈ Fb2', (Ub2' ∩ usedV N8 i).card ≤ 1 := by
            calc ∑ i ∈ Fb2', (Ub2' ∩ usedV N8 i).card
                ≤ ∑ i ∈ Fb2', (if i ∈ Ka then 1 else 0) := sum_le_sum fun i hi => by
                  have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hsub : Ub2' ∩ usedV N8 i ⊆ if i ∈ Ka then {fa i} else ∅ := fun v hv => by
                    obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                    have hvp := (mem_sdiff.mp hvU).1
                    have hv_ne : v ≠ x ∧ v ≠ a ∧ v ≠ b1 :=
                      ⟨fun h => (mem_sdiff.mp hvU).2 (by simp [h]), fun h => hab2_np (h ▸ hvp), fun h => hb1b2_np (h ▸ hvp)⟩
                    have hnot7 : v ∉ usedV N7 i :=
                      not_mem_usedV_addEdge (fun h => absurd h hi4)
                        (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.2⟩)
                          (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.2.1, hv_ne.2.2⟩) (by rw [hN4_ne0 i hi0]; simp)))
                    rw [usedV_addStar] at hvu; split_ifs at hvu ⊢ with hiK
                    · simp only [mem_insert] at hvu
                      rcases hvu with rfl | rfl | h7; exact absurd rfl hv_ne.2.1; exact mem_singleton.mpr rfl; exact absurd h7 hnot7
                    · exact absurd hvu hnot7
                  exact (card_le_card hsub).trans (by split_ifs <;> simp)
              _ ≤ Ka.card := by rw [sum_boole, Nat.cast_id]; exact card_le_card fun z hz => (mem_filter.mp hz).2
              _ = 1 := hKa1
          obtain ⟨Kb2, fb2, _, hKb21, hfb2U, _, hN9, hd9b2, hd9_le⟩ :=
            hall_star_5_3_1 hT hc hpair hN8 hFb2' hUb2' hMb2
              (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
                have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hnot7 : b2 ∉ usedV N7 i :=
                  not_mem_usedV_addEdge (fun h => absurd h hi4)
                    (not_mem_usedV_addEdge (fun _ => ⟨hb2_m.1, hb12.symm⟩)
                      (not_mem_usedV_addEdge (fun _ => ⟨hab2.symm, hb12.symm⟩) (by rw [hN4_ne0 i hi0]; simp)))
                rw [usedV_addStar]; split_ifs with hiK
                · simp only [mem_insert, not_or]
                  exact ⟨hab2.symm, fun h => hb2a (h ▸ (mem_sdiff.mp (hfaU i hiK).1).1), hnot7⟩
                · exact hnot7⟩)
              sdiff_subset
              (fun v hv he => by
                obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
                change ({b2, v} : Blk) ∈ addStar N7 a Ka fa j at hj
                rw [addStar] at hj; split_ifs at hj with hjK
                · rcases mem_insert.mp hj with heq | hj7
                  · have hb2_in : b2 ∈ ({a, fa j} : Blk) := heq ▸ by simp
                    simp only [mem_insert, mem_singleton] at hb2_in
                    rcases hb2_in with h | h; exact hab2 h.symm; exact hb2a (h ▸ (mem_sdiff.mp (hfaU j hjK).1).1)
                  · have hvp := (mem_sdiff.mp hv).1; have hvb2 : v ≠ b2 := (mem_filter.mp hvp).2.1
                    have hvn : v ≠ x ∧ v ≠ s2 := by
                      have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                    exact not_mem_usedEdges_addEdge (fun h => hvn.1 (by
                        have : x ∈ ({b2, v} : Blk) := h ▸ by simp
                        simp only [mem_insert, mem_singleton] at this
                        rcases this with h' | h'; exact absurd h'.symm hb2_m.1; exact h'.symm))
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1, hb12.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab2.symm, hb12.symm⟩
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1, hsx_ne.2.2.2.symm⟩
                            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab2.symm, hsa_ne.2.2.2.symm⟩
                              (not_mem_usedEdges_addEdge (pair_ne_left_eq hvb2.symm hvn.2 hs2_ne.2.2.2.symm)
                                (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb12.symm, hs1_ne.2.2.2.symm⟩ (not_mem_usedEdges_empty _)))))))
                      (mem_biUnion.mpr ⟨j, mem_univ _, hj7⟩)
                · have hvp := (mem_sdiff.mp hv).1; have hvb2 : v ≠ b2 := (mem_filter.mp hvp).2.1
                  have hvn : v ≠ x ∧ v ≠ s2 := by
                    have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                  exact not_mem_usedEdges_addEdge (fun h => hvn.1 (by
                      have : x ∈ ({b2, v} : Blk) := h ▸ by simp
                      simp only [mem_insert, mem_singleton] at this
                      rcases this with h' | h'; exact absurd h'.symm hb2_m.1; exact h'.symm))
                    (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1, hb12.symm⟩
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab2.symm, hb12.symm⟩
                        (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1, hsx_ne.2.2.2.symm⟩
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hab2.symm, hsa_ne.2.2.2.symm⟩
                            (not_mem_usedEdges_addEdge (pair_ne_left_eq hvb2.symm hvn.2 hs2_ne.2.2.2.symm)
                              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb12.symm, hs1_ne.2.2.2.symm⟩ (not_mem_usedEdges_empty _)))))))
                    (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))
          let N9 := addStar N8 b2 Kb2 fb2
          change degN N9 b2 = degN N8 b2 + 1 at hd9b2
          change ∀ w, degN N8 w ≤ degN N9 w at hd9_le
          -- Step 3: finish x via hall_star_6_3_1 (M <= 2)
          let Fx' := (freeC c x) \ {c0, c3, c4}
          have hFx' : Fx'.card = 3 := by
            have hsub : ({c0, c3, c4} : Finset Col7) ⊆ freeC c x := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
              · exact hc0_fx
              · exact (mem_inter.mp hc3_in).1
              · exact (mem_inter.mp hc4_in).1
            rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hc3_0.symm, hc4_0.symm]), card_pair hc4_3.symm, hFx]
          let Ux' := (pNbr T x) \ {b1, b2, sx}
          have hUx' : 6 ≤ Ux'.card := by
            have hpx : (pNbr T x).card = 9 := by have := card_pNbr hT x; omega
            have hsub : ({b1, b2, sx} : Blk) ⊆ pNbr T x := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
              · exact hb1x
              · exact hb2x
              · exact (mem_inter.mp hsx_in).1
            rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hb12, hsx_ne.2.2.1.symm]), card_pair hsx_ne.2.2.2.symm, hpx]
          have hMx : ∑ i ∈ Fx', (Ux' ∩ usedV N9 i).card ≤ 2 := by
            calc ∑ i ∈ Fx', (Ux' ∩ usedV N9 i).card
                ≤ ∑ i ∈ Fx', ((if i ∈ Ka then 1 else 0) + (if i ∈ Kb2 then 1 else 0)) := sum_le_sum fun i hi => by
                  have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                  have hsub : Ux' ∩ usedV N9 i ⊆ (if i ∈ Ka then {fa i} else ∅) ∪ (if i ∈ Kb2 then {fb2 i} else ∅) := fun v hv => by
                    obtain ⟨hvU, hvu⟩ := mem_inter.mp hv
                    have hv_ne : v ≠ a ∧ v ≠ b1 ∧ v ≠ b2 :=
                      ⟨fun h => hax_np (h ▸ (mem_sdiff.mp hvU).1), fun h => (mem_sdiff.mp hvU).2 (by simp [h]), fun h => (mem_sdiff.mp hvU).2 (by simp [h])⟩
                    have hnot7 : v ∉ usedV N7 i :=
                      not_mem_usedV_addEdge (fun h => absurd h hi4)
                        (not_mem_usedV_addEdge (fun h => absurd h hi3)
                          (not_mem_usedV_addEdge (fun _ => ⟨hv_ne.1, hv_ne.2.1⟩) (by rw [hN4_ne0 i hi0]; simp)))
                    rw [usedV_addStar] at hvu
                    by_cases hiKb : i ∈ Kb2
                    · rw [if_pos hiKb] at hvu; simp only [mem_insert] at hvu
                      rcases hvu with rfl | rfl | h8
                      · exact absurd rfl hv_ne.2.2
                      · exact mem_union.mpr (Or.inr (by rw [if_pos hiKb]; exact mem_singleton.mpr rfl))
                      · rw [usedV_addStar] at h8; split_ifs at h8 with hiKa
                        · simp only [mem_insert] at h8
                          rcases h8 with rfl | rfl | h7; exact absurd rfl hv_ne.1
                          exact mem_union.mpr (Or.inl (by rw [if_pos hiKa]; exact mem_singleton.mpr rfl))
                          exact absurd h7 hnot7
                        · exact absurd h8 hnot7
                    · rw [if_neg hiKb] at hvu
                      rw [usedV_addStar] at hvu; split_ifs at hvu with hiKa
                      · simp only [mem_insert] at hvu
                        rcases hvu with rfl | rfl | h7; exact absurd rfl hv_ne.1
                        exact mem_union.mpr (Or.inl (by rw [if_pos hiKa]; exact mem_singleton.mpr rfl))
                        exact absurd h7 hnot7
                      · exact absurd hvu hnot7
                  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)))
              _ = (∑ i ∈ Fx', if i ∈ Ka then 1 else 0) + (∑ i ∈ Fx', if i ∈ Kb2 then 1 else 0) := sum_add_distrib
              _ ≤ Ka.card + Kb2.card := by
                  rw [sum_boole, sum_boole, Nat.cast_id, Nat.cast_id]
                  exact Nat.add_le_add (card_le_card fun z hz => (mem_filter.mp hz).2) (card_le_card fun z hz => (mem_filter.mp hz).2)
              _ = 2 := by omega
          obtain ⟨Kx, fx, _, _, _, _, hN10, hd10x, hd10_le⟩ :=
            hall_star_6_3_1 hT hc hpair hN9 hFx' hUx' hMx
              (fun i hi => ⟨(mem_filter.mp (mem_sdiff.mp hi).1).2, by
                have hi0 : i ≠ c0 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi3 : i ≠ c3 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hi4 : i ≠ c4 := fun h => (mem_sdiff.mp hi).2 (by simp [h])
                have hnot7 : x ∉ usedV N7 i :=
                  not_mem_usedV_addEdge (fun h => absurd h hi4)
                    (not_mem_usedV_addEdge (fun h => absurd h hi3)
                      (not_mem_usedV_addEdge (fun _ => ⟨ha_m.1.symm, hb1_m.1.symm⟩) (by rw [hN4_ne0 i hi0]; simp)))
                have hnot8 : x ∉ usedV N8 i := by
                  rw [usedV_addStar]; split_ifs with hiKa
                  · simp only [mem_insert, not_or]; exact ⟨ha_m.1.symm, fun h => hxa_np (h ▸ (mem_sdiff.mp (hfaU i hiKa).1).1), hnot7⟩
                  · exact hnot7
                rw [usedV_addStar]; split_ifs with hiKb
                · simp only [mem_insert, not_or]; exact ⟨hb2_m.1.symm, fun h => (mem_sdiff.mp (hfb2U i hiKb).1).2 (by simp [h]), hnot8⟩
                · exact hnot8⟩)
              sdiff_subset
              (fun v hv he => by
                obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
                change ({x, v} : Blk) ∈ addStar N8 b2 Kb2 fb2 j at hj
                have hnot7 : ({x, v} : Blk) ∉ usedEdges N7 := by
                  have hvp := (mem_sdiff.mp hv).1; have hvx : v ≠ x := (mem_filter.mp hvp).2.1
                  have hvn : v ≠ b1 ∧ v ≠ b2 ∧ v ≠ sx := by
                    have h := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton] at h; push Not at h; exact h
                  exact not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.1 hb2_m.1.symm)
                    (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.1 hb1_m.1.symm)
                      (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hb1_m.1.symm⟩
                        (not_mem_usedEdges_addEdge (pair_ne_left_eq hvx.symm hvn.2.2 hsx_ne.1.symm)
                          (not_mem_usedEdges_addEdge_of_left_not_mem ⟨ha_m.1.symm, hsa_ne.1.symm⟩
                            (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb2_m.1.symm, hs2_ne.1.symm⟩
                              (not_mem_usedEdges_addEdge_of_left_not_mem ⟨hb1_m.1.symm, hs1_ne.1.symm⟩ (not_mem_usedEdges_empty _)))))))
                have hnot8 : ({x, v} : Blk) ∉ N8 j := fun h8 => by
                  change ({x, v} : Blk) ∈ addStar N7 a Ka fa j at h8
                  rw [addStar] at h8; split_ifs at h8 with hjKa
                  · rcases mem_insert.mp h8 with heq | h7
                    · have hx_in : x ∈ ({a, fa j} : Blk) := heq ▸ by simp
                      simp only [mem_insert, mem_singleton] at hx_in
                      rcases hx_in with h | h; exact ha_m.1 h.symm; exact hxa_np (h ▸ (mem_sdiff.mp (hfaU j hjKa).1).1)
                    · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h7⟩)
                  · exact hnot7 (mem_biUnion.mpr ⟨j, mem_univ _, h8⟩)
                rw [addStar] at hj; split_ifs at hj with hjKb
                · rcases mem_insert.mp hj with heq | h8
                  · have hx_in : x ∈ ({b2, fb2 j} : Blk) := heq ▸ by simp
                    simp only [mem_insert, mem_singleton] at hx_in
                    rcases hx_in with h | h; exact hb2_m.1 h.symm; exact (mem_sdiff.mp (hfb2U j hjKb).1).2 (by simp [h])
                  · exact hnot8 h8
                · exact hnot8 hj)
          let N10 := addStar N9 x Kx fx
          change Compat7 T c N10 at hN10
          change degN N10 x = degN N9 x + 1 at hd10x
          change ∀ w, degN N9 w ≤ degN N10 w at hd10_le
          have hi6 : degN N6 x = degN N5 x + 1 ∧ degN N6 b1 = degN N5 b1 + 1 := degN_addEdge_inc N5 c3 he6
          have hi7 : degN N7 x = degN N6 x + 1 ∧ degN N7 b2 = degN N6 b2 + 1 := degN_addEdge_inc N6 c4 he7
          have hle7 : ∀ v, degN N4 v ≤ degN N5 v ∧ degN N5 v ≤ degN N6 v ∧ degN N6 v ≤ degN N7 v := fun v =>
            ⟨degN_addEdge_ge N4 c1 a b1 v, degN_addEdge_ge N5 c3 x b1 v, degN_addEdge_ge N6 c4 x b2 v⟩
          refine recovery_of_compat7 hT hx huniq hc hN10 (by have := hle7 x; have := hd8_le x; have := hd9_le x; omega) fun y hyd => ?_
          have hyx : y ≠ x := fun h => by rw [h] at hyd; omega
          have hyR : y ∈ ({a, b1, b2} : Blk) := hRabe ▸ mem_filter.mpr ⟨mem_univ _, hyx, hyd⟩
          simp only [mem_insert, mem_singleton] at hyR
          rcases hyR with hy | hy | hy <;> rw [hy]
          · have := hle7 a; have := hd9_le a; have := hd10_le a; omega
          · have := hle7 b1; have := hd8_le b1; have := hd9_le b1; have := hd10_le b1; omega
          · have := hle7 b2; have := hd8_le b2; have := hd10_le b2; omega
    -- Symmetric wrapper: given a not in pNbr T x, prove b1, b2 in pNbr T x and one of b1, b2 in pNbr T a!
    have solve_hit : ∀ {a b1 b2 : Pt},
        R = {a, b1, b2} → a ≠ b1 → a ≠ b2 → b1 ≠ b2 → a ∉ pNbr T x → SaturatedRecovery T := by
      intro a b1 b2 hRabe hab1 hab2 hb12 hax_np
      have ha_m : a ≠ x ∧ d T a = 2 := (mem_filter.mp (show a ∈ R by rw [hRabe]; simp)).2
      have hb1_m : b1 ≠ x ∧ d T b1 = 2 := (mem_filter.mp (show b1 ∈ R by rw [hRabe]; simp)).2
      have hb2_m : b2 ≠ x ∧ d T b2 = 2 := (mem_filter.mp (show b2 ∈ R by rw [hRabe]; simp)).2
      have haV9 : a ∈ V9 := hRV9 (by rw [hRabe]; simp)
      have hb1V9 : b1 ∈ V9 := hRV9 (by rw [hRabe]; simp)
      have hb2V9 : b2 ∈ V9 := hRV9 (by rw [hRabe]; simp)
      obtain ⟨tx, htx_eq⟩ := card_eq_one.mp hx
      have htxT : tx ∈ T := (mem_filter.mp (show tx ∈ T.filter (fun t => x ∈ t) by rw [htx_eq]; simp)).1
      have hxtx : x ∈ tx := (mem_filter.mp (show tx ∈ T.filter (fun t => x ∈ t) by rw [htx_eq]; simp)).2
      have hatx : a ∈ tx := by by_contra h; exact hax_np (mem_pNbr_x hx htxT hxtx h)
      have htx_nb : tx ≠ b := fun h => (mem_sdiff.mp hxV9).2 (h ▸ hxtx)
      have htx_V9 : tx ∩ V9 = {x, a} := (eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨hxtx, hxV9⟩
        · exact mem_inter.mpr ⟨hatx, haV9⟩) (by rw [hhit2 tx (mem_erase.mpr ⟨htx_nb, htxT⟩), card_pair ha_m.1.symm])).symm
      have hb1x : b1 ∈ pNbr T x := mem_pNbr_x hx htxT hxtx fun h => by
        have : b1 ∈ ({x, a} : Blk) := htx_V9 ▸ mem_inter.mpr ⟨h, hb1V9⟩
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hb1_m.1 h'; exact hab1 h'.symm
      have hb2x : b2 ∈ pNbr T x := mem_pNbr_x hx htxT hxtx fun h => by
        have : b2 ∈ ({x, a} : Blk) := htx_V9 ▸ mem_inter.mpr ⟨h, hb2V9⟩
        simp only [mem_insert, mem_singleton] at this; rcases this with h' | h'; exact hb2_m.1 h'; exact hab2 h'.symm
      -- a has 1 other triple ta != tx, which hits V9.erase a in 1 vertex, so at least one of b1, b2 is in pNbr T a!
      have ha_other : ((T.filter fun t => a ∈ t).erase tx).card = 1 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨htxT, hatx⟩)]; change d T a - 1 = 1; omega
      obtain ⟨ta, hta_eq⟩ := card_eq_one.mp ha_other
      have hta_in : ta ∈ (T.filter fun t => a ∈ t).erase tx := by rw [hta_eq]; simp
      have htaT : ta ∈ T := (mem_filter.mp (mem_of_mem_erase hta_in)).1
      have hata : a ∈ ta := (mem_filter.mp (mem_of_mem_erase hta_in)).2
      have hta_netx : ta ≠ tx := (mem_erase.mp hta_in).1
      have hta_nb : ta ≠ b := fun h => (mem_sdiff.mp haV9).2 (h ▸ hata)
      have hfilt_a : (T.filter fun t => a ∈ t) = {tx, ta} :=
        (eq_of_subset_of_card_le (fun t ht => by
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          · exact mem_filter.mpr ⟨htxT, hatx⟩
          · exact mem_filter.mpr ⟨htaT, hata⟩) (by rw [card_pair hta_netx.symm]; exact ha_m.2.le)).symm
      by_cases hb1a : b1 ∈ pNbr T a
      · exact solve_ordered hRabe hab1 hab2 hb12 hax_np hb1x hb2x hb1a
      · have hb1ta : b1 ∈ ta := by
          by_contra hnb1
          exact hb1a (mem_filter.mpr ⟨mem_univ _, hab1.symm, fun t ht ⟨hat, hb1t⟩ => by
            rcases mem_insert.mp (hfilt_a ▸ mem_filter.mpr ⟨ht, hat⟩) with rfl | h'
            · exact not_mem_pNbr_of_triple htxT hxtx hb1t hb1x
            · exact hnb1 (mem_singleton.mp h' ▸ hb1t)⟩)
        have hta_V9 : ta ∩ V9 = {a, b1} := (eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          · exact mem_inter.mpr ⟨hata, haV9⟩
          · exact mem_inter.mpr ⟨hb1ta, hb1V9⟩) (by rw [hhit2 ta (mem_erase.mpr ⟨hta_nb, htaT⟩), card_pair hab1])).symm
        have hb2a : b2 ∈ pNbr T a := mem_filter.mpr ⟨mem_univ _, hab2.symm, fun t ht ⟨hat, hb2t⟩ => by
          rcases mem_insert.mp (hfilt_a ▸ mem_filter.mpr ⟨ht, hat⟩) with rfl | h'
          · exact not_mem_pNbr_of_triple htxT hxtx hb2t hb2x
          · have : b2 ∈ ({a, b1} : Blk) := hta_V9 ▸ mem_inter.mpr ⟨mem_singleton.mp h' ▸ hb2t, hb2V9⟩
            simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''; exact hab2 h''.symm; exact hb12 h''.symm⟩
        exact solve_ordered (by rw [hRabe]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
          hab2 hab1 hb12.symm hax_np hb2x hb1x hb2a
    by_cases h1x : y1 ∈ pNbr T x
    · by_cases h2x : y2 ∈ pNbr T x
      · have h3x : y3 ∉ pNbr T x := fun h => hall_x ⟨h1x, h2x, h⟩
        exact solve_hit (by rw [hReq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) h13.symm h23.symm h12 h3x
      · exact solve_hit (by rw [hReq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) h12.symm h23 h13 h2x
    · exact solve_hit hReq h12 h13 h23 h1x
theorem solve_H2_univ {T : Spc} (hT : Packing T) {x : Pt} (hx : d T x = 1)
    (huniq : ∀ y, d T y = 1 → y = x) (hT12 : T.card = 12)
    (hb : ∃ b ∈ T, ∀ a ∈ T, (b ∩ a).Nonempty) :
    SaturatedRecovery T := by
  obtain ⟨b, hbT, hmeet⟩ := hb
  exact solve_universal_12 hT hx huniq hT12 b hbT hmeet
end E19M14H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro T hT x hx huniq hT12 _ hb
  exact E19M14H2.solve_H2_univ hT hx huniq hT12 hb

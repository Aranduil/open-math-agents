import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1_H2_R1

/-!
Vizing's inequality when the first factor has at most ten vertices
and domination number at least five.

Credit: @MonMothma1ABY

We pass to smaller induced graphs along cuts with no crossing edges.
In a graph without isolates, when the domination number is at least
half the order, private neighbors give a partition into pairs. A version
allowing a redundant vertex takes care of an extra vertex next to the support of a leaf.
-/

open SimpleGraph Finset
open OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1

namespace VzTen

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private def Covers (G : SimpleGraph α) (U S : Finset α) : Prop :=
  ∀ x ∈ U, x ∈ S ∨ ∃ y ∈ S, G.Adj x y

private def Hard (G : SimpleGraph α) (U : Finset α) : Prop :=
  ∀ S, Covers G U S → G.dominationNumber ≤ S.card

omit [DecidableEq α] in
private lemma hard_univ (G : SimpleGraph α) : Hard G univ := by
  intro S hS
  exact dominationNumber_le_of_isDominating G S fun x => hS x (mem_univ _)

-- Extension of the projection argument of @mht77, vz_bg_key in the imported
-- reduction R3.H2.R2.H2.R1. Only a subset of rows needs to be covered.
private lemma pair_bound (G : SimpleGraph α) (H : SimpleGraph β) (U I : Finset α)
    (hU : Hard G U) (hi : I.card = G.dominationNumber)
    (f : α → α) (hf : ∀ i ∈ I, G.Adj i (f i))
    (hc : ∀ x ∈ U, ∃ i ∈ I, x = i ∨ x = f i) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D, hD, hd⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let P (i : α) (y : β) := (i, y) ∈ D ∨ (f i, y) ∈ D
  let R (i : α) (y : β) := P i y ∨ ¬ ∃ z, P i z ∧ H.Adj y z
  have col (i : α) : H.dominationNumber ≤ (univ.filter (R i)).card := by
    refine dominationNumber_le_of_isDominating H _ fun y => ?_
    by_cases hy : R i y
    · exact .inl (mem_filter.mpr ⟨mem_univ _, hy⟩)
    · have hz : ∃ z, P i z ∧ H.Adj y z := by
        by_contra h
        exact hy (.inr h)
      obtain ⟨z, hp, ha⟩ := hz
      exact .inr ⟨z, mem_filter.mpr ⟨mem_univ _, .inl hp⟩, ha⟩
  have row (y : β) :
      (I.filter fun i => R i y).card ≤ (D.filter fun p => p.2 = y).card := by
    let W := I.filter fun i => R i y
    let F := D.filter fun p => p.2 = y
    let S := F.image Prod.fst ∪ (I \ W)
    have lift (x : α) (hx : (x, y) ∈ D) : x ∈ S :=
      mem_union_left _ (mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)
    have hcov : Covers G U S := by
      intro x hx
      obtain ⟨i, hI, he⟩ := hc x hx
      by_cases hw : i ∈ W
      · rcases (mem_filter.mp hw).2 with hp | hn
        · rcases hp with h | h
          · rcases he with rfl | rfl
            · exact .inl (lift _ h)
            · exact .inr ⟨_, lift _ h, (hf i hI).symm⟩
          · rcases he with rfl | rfl
            · exact .inr ⟨_, lift _ h, hf _ hI⟩
            · exact .inl (lift _ h)
        · rcases hD (x, y) with h | ⟨⟨u, z⟩, hu, ha⟩
          · exact .inl (lift _ h)
          rcases boxProd_adj.mp ha with ⟨ha, hy⟩ | ⟨ha, hx'⟩
          · change y = z at hy
            subst z
            exact .inr ⟨u, lift _ hu, ha⟩
          · change x = u at hx'
            subst u
            exfalso
            apply hn
            refine ⟨z, ?_, ha⟩
            rcases he with rfl | rfl
            · exact .inl hu
            · exact .inr hu
      · have hiS : i ∈ S := mem_union_right _ (mem_sdiff.mpr ⟨hI, hw⟩)
        rcases he with rfl | rfl
        · exact .inl hiS
        · exact .inr ⟨_, hiS, (hf i hI).symm⟩
    have h₁ := (hU S hcov).trans (card_union_le _ _)
    have h₂ : (F.image Prod.fst).card ≤ F.card := card_image_le
    have h₃ := card_sdiff_add_card_eq_card (show W ⊆ I from filter_subset _ _)
    change W.card ≤ F.card
    omega
  have hs := sum_le_sum (s := I) fun i _ => col i
  rw [sum_const, hi, smul_eq_mul] at hs
  refine hs.trans ((sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).trans_le ?_)
  rw [← hd]
  exact (sum_le_sum fun y _ => row y).trans
    (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).ge

-- A minimum dominating set in U, chosen to have as many non-isolated
-- members as possible, has an external private neighbor for each member.
private lemma private_neighbors (G : SimpleGraph α) (U : Finset α)
    (hn : ∀ x ∈ U, ∃ y ∈ U, G.Adj x y) :
    ∃ S : Finset α, S ⊆ U ∧ Covers G U S ∧
      ∀ x ∈ S, ∃ y ∈ U \ S, G.Adj x y ∧ ∀ z ∈ S, G.Adj y z → z = x := by
  classical
  let A := U.powerset.filter (Covers G U)
  have ua : U ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun _ hx => .inl hx⟩
  obtain ⟨M, hM, hmin⟩ := exists_min_image A card ⟨U, ua⟩
  let B := A.filter fun S => S.card ≤ M.card
  let active (S : Finset α) := S.filter fun x => ∃ z ∈ S, G.Adj x z
  obtain ⟨S, hs, hmax⟩ := exists_max_image B (fun S => (active S).card)
    ⟨M, mem_filter.mpr ⟨hM, le_rfl⟩⟩
  obtain ⟨hsA, hsize⟩ := mem_filter.mp hs
  obtain ⟨hSU, hsC⟩ := mem_filter.mp hsA
  have hsub : S ⊆ U := mem_powerset.mp hSU
  refine ⟨S, hsub, hsC, ?_⟩
  intro x hx
  by_contra bad
  have ext (y : α) (hy : y ∈ U) (hyS : y ∉ S) :
      ∃ z ∈ S.erase x, G.Adj y z := by
    obtain ⟨z, hz, ha⟩ := (hsC y hy).resolve_left hyS
    by_cases he : z = x
    · subst z
      by_contra h
      exact bad ⟨y, mem_sdiff.mpr ⟨hy, hyS⟩, ha.symm, fun t ht hadj =>
        Classical.byContradiction fun ne => h ⟨t, mem_erase.mpr ⟨ne, ht⟩, hadj⟩⟩
    · exact ⟨z, mem_erase.mpr ⟨he, hz⟩, ha⟩
  have iso (z : α) (hz : z ∈ S) (ha : G.Adj x z) : False := by
    have cv : Covers G U (S.erase x) := by
      intro y hy
      by_cases hyS : y ∈ S
      · by_cases he : y = x
        · subst y
          exact .inr ⟨z, mem_erase.mpr ⟨ha.ne.symm, hz⟩, ha⟩
        · exact .inl (mem_erase.mpr ⟨he, hyS⟩)
      · exact .inr (ext y hy hyS)
    have hlt := card_erase_lt_of_mem hx
    exact (not_lt_of_ge (hsize.trans (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub), cv⟩)))) hlt
  obtain ⟨y, hy, ha⟩ := hn x (hsub hx)
  have hyS : y ∉ S := fun hyS => iso y hyS ha
  let T := insert y (S.erase x)
  have incl (z : α) (hz : z ∈ S.erase x) : z ∈ T := mem_insert_of_mem hz
  have ht : T ∈ B := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hy ((erase_subset _ _).trans hsub)), ?_⟩, ?_⟩
    · intro z hz
      by_cases h : z ∈ S
      · by_cases he : z = x
        · subst z
          exact .inr ⟨_, mem_insert_self _ _, ha⟩
        · exact .inl (incl _ (mem_erase.mpr ⟨he, h⟩))
      · obtain ⟨t, htm, hadj⟩ := ext z hz h
        exact .inr ⟨t, incl _ htm, hadj⟩
    · have := card_erase_lt_of_mem hx
      exact (card_insert_le _ _).trans (by omega)
  have inc : active S ⊆ active T := by
    intro z hz
    obtain ⟨hzS, t, htS, hzt⟩ := mem_filter.mp hz
    have ne : z ≠ x := fun h => iso t htS (h ▸ hzt)
    have ne' : t ≠ x := fun h => iso z hzS (h ▸ hzt.symm)
    exact mem_filter.mpr ⟨incl _ (mem_erase.mpr ⟨ne, hzS⟩),
      t, incl _ (mem_erase.mpr ⟨ne', htS⟩), hzt⟩
  obtain ⟨z, hz, hyz⟩ := ext y hy hyS
  have hyT : y ∈ active T := mem_filter.mpr ⟨mem_insert_self _ _, z, incl _ hz, hyz⟩
  rw [← eq_of_subset_of_card_le inc (hmax T ht)] at hyT
  exact hyS (mem_filter.mp hyT).1

private lemma tight (G : SimpleGraph α) (H : SimpleGraph β) (U : Finset α)
    (hn : ∀ x ∈ U, ∃ y ∈ U, G.Adj x y) (hU : Hard G U)
    (hs : U.card ≤ 2 * G.dominationNumber) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨I, hIU, hc, hpriv⟩ := private_neighbors G U hn
  choose! f hf ha huniq using hpriv
  have sub : I.image f ⊆ U \ I := image_subset_iff.mpr hf
  have inj : Set.InjOn f I := by
    intro x hx y hy h
    exact huniq y hy x hx (h ▸ (ha x hx).symm)
  have ce := card_image_iff.mpr inj
  have c₁ := card_le_card sub
  have c₂ := card_sdiff_add_card_eq_card hIU
  have c₃ := hU I hc
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine pair_bound G H U I hU (by omega) f ha ?_
  intro x hx
  by_cases hi : x ∈ I
  · exact ⟨x, hi, .inl rfl⟩
  have h : x ∈ I.image f := eq.symm ▸ mem_sdiff.mpr ⟨hx, hi⟩
  obtain ⟨i, hi', he⟩ := mem_image.mp h
  exact ⟨i, hi', .inr he.symm⟩

-- Split at an arbitrary cut with no crossing edge, including a singleton isolate.
private def Joined (G : SimpleGraph α) : Prop :=
  ∀ S : Finset α, S.Nonempty → S ≠ univ → ∃ x ∈ S, ∃ y ∉ S, G.Adj x y

private def Good (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

omit [Fintype α] in
private lemma lift_cover (G : SimpleGraph α) (S : Finset α) :
    ∃ T, Covers G S T ∧ T.card ≤ (G.induce (S : Set α)).dominationNumber := by
  obtain ⟨D, hD, hd⟩ := exists_isNDominatingSet_dominationNumber (G.induce (S : Set α))
  refine ⟨D.image Subtype.val, ?_, card_image_le.trans hd.le⟩
  intro x hx
  rcases hD ⟨x, hx⟩ with h | ⟨y, hy, ha⟩
  · exact .inl (mem_image.mpr ⟨⟨x, hx⟩, h, rfl⟩)
  · exact .inr ⟨y.val, mem_image_of_mem _ (mem_coe.mp hy), ha⟩

omit [Fintype α] [Fintype β] in
private lemma cut_side (G : SimpleGraph α) (H : SimpleGraph β) (S : Finset α)
    (hc : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) (hg : Good (G.induce (S : Set α)) H)
    (D : Finset (α × β)) (hd : (G □ H).IsDominating D) :
    (G.induce (S : Set α)).dominationNumber * H.dominationNumber ≤
      (D.filter fun p => p.1 ∈ S).card := by
  let F := D.filter fun p => p.1 ∈ S
  let f : F → ↥(S : Set α) × β := fun p =>
    ((⟨p.val.1, (mem_filter.mp p.property).2⟩ : ↥(S : Set α)), p.val.2)
  have lift (x : (S : Set α)) (y : β) (h : (x.val, y) ∈ D) :
      (x, y) ∈ F.attach.image f := by
    let p : F := ⟨(x.val, y), mem_filter.mpr ⟨h, x.property⟩⟩
    exact mem_image.mpr ⟨p, mem_attach _ _, rfl⟩
  refine le_trans hg ((dominationNumber_le_of_isDominating _ (F.attach.image f) ?_).trans
    (card_image_le.trans (card_attach (s := F)).le))
  rintro ⟨x, y⟩
  rcases hd (x.val, y) with h | ⟨⟨u, z⟩, hu, ha⟩
  · exact .inl (lift _ _ h)
  rcases boxProd_adj.mp ha with ⟨ha, hy⟩ | ⟨ha, hx⟩
  · let v : (S : Set α) := ⟨u, hc x.val x.property u ha⟩
    exact .inr ⟨(v, z), lift v z hu, boxProd_adj.mpr (.inl ⟨ha, hy⟩)⟩
  · change x.val = u at hx
    subst u
    exact .inr ⟨(x, z), lift x z hu, boxProd_adj.mpr (.inr ⟨ha, rfl⟩)⟩

private lemma combine (G : SimpleGraph α) (H : SimpleGraph β) (S : Finset α)
    (hc : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    (h₁ : Good (G.induce (S : Set α)) H) (h₂ : Good (G.induce (↑(Sᶜ : Finset α) : Set α)) H) :
    Good G H := by
  have hc' : ∀ x ∈ Sᶜ, ∀ y, G.Adj x y → y ∈ Sᶜ := by
    intro x hx y hy
    exact mem_compl.mpr fun h => mem_compl.mp hx (hc y h x hy.symm)
  obtain ⟨T, hT, ht⟩ := lift_cover G S
  obtain ⟨U, hU, hu⟩ := lift_cover G Sᶜ
  have hle : G.dominationNumber ≤ (G.induce (S : Set α)).dominationNumber +
      (G.induce (↑(Sᶜ : Finset α) : Set α)).dominationNumber := by
    refine (hard_univ G (T ∪ U) ?_).trans ((card_union_le _ _).trans (Nat.add_le_add ht hu))
    intro x _
    by_cases hx : x ∈ S
    · rcases hT x hx with h | ⟨y, hy, ha⟩
      · exact .inl (mem_union_left _ h)
      · exact .inr ⟨y, mem_union_left _ hy, ha⟩
    · rcases hU x (mem_compl.mpr hx) with h | ⟨y, hy, ha⟩
      · exact .inl (mem_union_right _ h)
      · exact .inr ⟨y, mem_union_right _ hy, ha⟩
  obtain ⟨D, hd, he⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  unfold Good
  refine (Nat.mul_le_mul_right _ hle).trans ?_
  rw [add_mul, ← he]
  refine (Nat.add_le_add (cut_side G H S hc h₁ D hd) (cut_side G H Sᶜ hc' h₂ D hd)).trans ?_
  simp only [mem_compl]
  exact (card_filter_add_card_filter_not _).le

private lemma small (G : SimpleGraph α) (H : SimpleGraph β)
    (h : G.dominationNumber ≤ 3) : Good G H := by
  by_cases h₃ : G.dominationNumber = 3
  · exact vz_sun G H h₃
  by_cases h₂ : G.dominationNumber = 2
  · exact vz_bg G H h₂
  unfold Good
  by_cases h₀ : G.dominationNumber = 0
  · simp [h₀]
  have h₁ : G.dominationNumber = 1 := by omega
  rw [h₁, one_mul]
  obtain ⟨D, hd, he⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  have hn : Nonempty α := by
    by_contra hnone
    exact h₀ (Nat.eq_zero_of_le_zero (dominationNumber_le_of_isDominating G ∅
      fun x => (hnone ⟨x⟩).elim))
  obtain ⟨x⟩ := hn
  refine (dominationNumber_le_of_isDominating H (D.image Prod.snd) ?_).trans
    (card_image_le.trans he.le)
  intro y
  rcases hd (x, y) with h | ⟨⟨u, z⟩, h, ha⟩
  · exact .inl (mem_image.mpr ⟨(x, y), h, rfl⟩)
  rcases boxProd_adj.mp ha with ⟨_, hy⟩ | ⟨ha, _⟩
  · exact .inl (mem_image.mpr ⟨(u, z), h, hy.symm⟩)
  · exact .inr ⟨z, mem_image.mpr ⟨(u, z), h, rfl⟩, ha⟩

private def Sole (G : SimpleGraph α) (x y : α) : Prop :=
  G.Adj x y ∧ ∀ z, G.Adj x z → z = y

omit [DecidableEq α] in
private lemma neighbor (G : SimpleGraph α) (hc : Joined G)
    (hn : 1 < Fintype.card α) (x : α) : ∃ y, G.Adj x y := by
  have h : ({x} : Finset α) ≠ univ := by
    intro he
    have := congrArg card he
    simp only [card_singleton, card_univ] at this
    omega
  obtain ⟨z, hz, y, -, ha⟩ := hc _ (singleton_nonempty x) h
  rw [mem_singleton] at hz
  subst z
  exact ⟨y, ha⟩

-- If no such t existed, the supports and their chosen leaves would
-- form a union of components, of even cardinality.
private lemma spare (G : SimpleGraph α) (hc : Joined G) (hn : Fintype.card α = 9)
    (hl : ∃ x y, Sole G x y) :
    ∃ l s t, Sole G l s ∧ G.Adj s t ∧ t ≠ l ∧ ¬ ∃ x, Sole G x t := by
  classical
  let S := univ.filter fun s => ∃ l, Sole G l s
  have hs (s : α) : s ∈ S ↔ ∃ l, Sole G l s := by simp [S]
  have sel (s : α) (h : s ∈ S) : ∃ l, Sole G l s := (hs s).mp h
  choose! f hf using sel
  have dis : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨s, h, rfl⟩ := mem_image.mp hz'
    obtain ⟨u, hu⟩ := (hs _).mp hz
    have e := (hf s h).2 u hu.1.symm
    subst u
    have hp : ({s, f s} : Finset α) ≠ univ := by
      intro he
      have hle := card_insert_le s ({f s} : Finset α)
      rw [he, card_univ, hn, card_singleton] at hle
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := hc _ (insert_nonempty _ _) hp
    apply hb
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact .inr (hu.2 _ hab)
    · exact .inl ((hf s h).2 _ hab)
  have inj : Set.InjOn f S := by
    intro s h t ht he
    exact (hf t ht).2 s (he ▸ (hf s h).1)
  have odd : S ∪ S.image f ≠ univ := by
    intro he
    have hsize := card_union_of_disjoint dis
    rw [he, card_univ, hn, card_image_iff.mpr inj] at hsize
    omega
  obtain ⟨x, y, hxy⟩ := hl
  have hy := (hs y).mpr ⟨x, hxy⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hc _ ⟨y, mem_union_left _ hy⟩ odd
  rcases mem_union.mp ha with h | h
  · refine ⟨f a, a, b, hf a h, hab, ?_, ?_⟩
    · intro he
      exact hb (mem_union_right _ (mem_image.mpr ⟨a, h, he.symm⟩))
    · exact fun e => hb (mem_union_left _ ((hs b).mpr e))
  · obtain ⟨s, hmem, rfl⟩ := mem_image.mp h
    exact (hb (mem_union_left _ (((hf s hmem).2 b hab).symm ▸ hmem))).elim

private lemma hard_spare (G : SimpleGraph α) {l s t : α}
    (hl : Sole G l s) (ha : G.Adj s t) (hne : t ≠ l) :
    Hard G (univ.erase t) := by
  intro S hS
  have need : l ∈ S ∨ s ∈ S := by
    rcases hS l (mem_erase.mpr ⟨hne.symm, mem_univ _⟩) with h | ⟨z, hz, h⟩
    · exact .inl h
    · exact .inr (hl.2 z h ▸ hz)
  let T := insert s (S.erase l)
  have hcard : T.card ≤ S.card := by
    rcases need with h | h
    · have := card_erase_lt_of_mem h
      exact (card_insert_le _ _).trans this
    · exact card_le_card (insert_subset h (erase_subset _ _))
  refine (hard_univ G T ?_).trans hcard
  intro x _
  by_cases ht : x = t
  · subst x
    exact .inr ⟨s, mem_insert_self _ _, ha.symm⟩
  rcases hS x (mem_erase.mpr ⟨ht, mem_univ _⟩) with h | ⟨y, hy, h⟩
  · by_cases he : x = l
    · subst x
      exact .inr ⟨s, mem_insert_self _ _, hl.1⟩
    · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨he, h⟩))
  · by_cases he : y = l
    · subst y
      exact .inl (mem_insert.mpr (.inl (hl.2 x h.symm)))
    · exact .inr ⟨y, mem_insert_of_mem (mem_erase.mpr ⟨he, hy⟩), h⟩

private lemma leaf_case (G : SimpleGraph α) (H : SimpleGraph β)
    (hc : Joined G) (hn : Fintype.card α = 9) (hg : 4 ≤ G.dominationNumber)
    (hl : ∃ x y, Sole G x y) : Good G H := by
  obtain ⟨l, s, t, hls, ha, hne, ht⟩ := spare G hc hn hl
  refine tight G H (univ.erase t) ?_ (hard_spare G hls ha hne) ?_
  · intro x _
    obtain ⟨y, hy⟩ := neighbor G hc (by omega) x
    by_contra h
    have only (z : α) (hz : G.Adj x z) : z = t := by
      by_contra hzt
      exact h ⟨z, mem_erase.mpr ⟨hzt, mem_univ _⟩, hz⟩
    exact ht ⟨x, only y hy ▸ hy, only⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ, hn]
    omega


-- The letters a through d denote centers, e through h their respective
-- private neighbors, and z the remaining vertex (adjacent to a).
-- Seven local alternatives and three cuts suffice. Each forbidden
-- conjunction below will be justified by an explicit dominating triple.
set_option maxHeartbeats 3000000 in
private lemma incidence
    {ab ac ad bc bd bz cd cz dz ef eg eh ez fg fh fz gh gz hz : Prop}
    (p9 : ac ∨ ad ∨ bc ∨ bd ∨ cz ∨ dz ∨ eg ∨ eh ∨ fg ∨ fh ∨ gz ∨ hz)
    (p8 : ab ∨ ad ∨ bc ∨ bz ∨ cd ∨ dz ∨ ef ∨ eh ∨ fg ∨ fz ∨ gh ∨ hz)
    (p7 : ab ∨ ac ∨ bd ∨ bz ∨ cd ∨ cz ∨ ef ∨ eg ∨ fh ∨ fz ∨ gh ∨ gz)
    (p6 : eh ∨ fh ∨ gh ∨ hz)
    (p5 : eg ∨ fg ∨ gh ∨ gz)
    (p4 : ef ∨ fg ∨ fh ∨ fz)
    (p3 : ef ∨ eg ∨ eh ∨ ez)
    (p2 : ad ∨ bd ∨ cd ∨ dz)
    (p1 : ac ∨ bc ∨ cd ∨ cz)
    (p0 : ab ∨ bc ∨ bd ∨ bz)
    (q0 : ab → fg → False)
    (q1 : ac → gh → False)
    (q2 : ad → fh → False)
    (q3 : bc → gh → False)
    (q4 : bd → fg → False)
    (q5 : cd → fh → False)
    (q6 : ab → fh → False)
    (q7 : ac → fg → False)
    (q8 : ad → gh → False)
    (q9 : bc → eh → gz → False)
    (q10 : bd → eg → fz → False)
    (q11 : bz → eg → fz → False)
    (q12 : cd → ef → hz → False)
    (q13 : cz → ef → gz → False)
    (q14 : ac → ef → hz → False)
    (q15 : bz → ez → fz → False)
    (q16 : bc → fh → False)
    (q17 : bd → gh → False)
    (q18 : cd → fg → False)
    (q19 : ab → dz → eg → False)
    (q20 : ab → eh → gz → False)
    (q21 : bc → ef → hz → False)
    (q22 : cz → ez → gz → False)
    (q23 : ac → bz → eh → False)
    (q24 : bd → eh → gz → False)
    (q25 : ad → eg → fz → False)
    (q26 : ad → cz → ef → False)
    (q27 : bc → dz → eg → False)
    (q28 : bz → cd → eh → False)
    (q29 : cd → eg → fz → False)
    (q30 : bc → ez → fz → False)
    (q31 : bz → eg → fh → False)
    (q32 : bz → eh → fg → False)
    (q33 : bz → ez → fg → False)
    (q34 : cz → ef → gh → False)
    (q35 : bd → cz → ef → False)
    (q36 : bd → ez → fz → False)
    (q37 : bz → eg → fg → False)
    (q38 : bz → eh → fz → False)
    (q39 : bz → ez → fh → False)
    (q40 : ab → cz → fz → gh → False)
    (q41 : bc → eh → fz → False)
    (q42 : bd → eg → hz → False)
    (q43 : bz → eh → fh → False)
    (q44 : cd → ef → gz → False)
    (q45 : cd → ez → gz → False)
    (q46 : cz → ef → fg → False)
    (q47 : cz → eh → fg → False)
    (q48 : dz → ef → gh → False)
    (q49 : dz → eg → fh → False)
    (q50 : ab → cd → ef → eg → False)
    (q51 : ac → bd → ef → eg → False)
    (q52 : ac → dz → fh → gz → False)
    (q53 : ad → bc → ef → eh → False)
    (q54 : bz → cz → ef → eg → False)
    (q55 : bc → dz → ef → False)
    (q56 : bc → eg → hz → False)
    (q57 : bc → ez → gz → False)
    (q58 : bd → cz → eh → False)
    (q59 : bd → ef → gz → False)
    (q60 : bd → ez → hz → False)
    (q61 : bz → cd → eg → False)
    (q62 : cd → eh → fz → False)
    (q63 : cd → ez → hz → False)
    (q64 : cz → ez → fg → False)
    (q65 : dz → ez → gh → False)
    (q66 : ab → ac → ef → eg → False)
    (q67 : ab → ac → fz → gz → False)
    (q68 : ab → cd → ef → eh → False)
    (q69 : ac → bd → eg → eh → False)
    (q70 : ad → bc → eg → eh → False)
    (q71 : bc → bd → eg → eh → False)
    (q72 : bc → cd → ef → eh → False)
    (q73 : bd → cd → ef → eg → False)
    : False := by
  grind (splits := 40) only

private def Hit (G : SimpleGraph α) (i j k x : α) : Prop :=
  x = i ∨ x = j ∨ x = k ∨ G.Adj x i ∨ G.Adj x j ∨ G.Adj x k

-- Supply each of the 74 small witnesses to the incidence lemma.
omit [Fintype α] [DecidableEq α] in
set_option maxHeartbeats 3000000 in
private lemma triples
    (G : SimpleGraph α) (a b c d e f g h z : α)
    (hall : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g ∨ x = h ∨ x = z)
    (hae : G.Adj a e) (hbf : G.Adj b f) (hcg : G.Adj c g)
    (hdh : G.Adj d h) (haz : G.Adj a z)
    (p0 : G.Adj a b ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj b z)
    (p1 : G.Adj a c ∨ G.Adj b c ∨ G.Adj c d ∨ G.Adj c z)
    (p2 : G.Adj a d ∨ G.Adj b d ∨ G.Adj c d ∨ G.Adj d z)
    (p3 : G.Adj e f ∨ G.Adj e g ∨ G.Adj e h ∨ G.Adj e z)
    (p4 : G.Adj e f ∨ G.Adj f g ∨ G.Adj f h ∨ G.Adj f z)
    (p5 : G.Adj e g ∨ G.Adj f g ∨ G.Adj g h ∨ G.Adj g z)
    (p6 : G.Adj e h ∨ G.Adj f h ∨ G.Adj g h ∨ G.Adj h z)
    (p7 : G.Adj a b ∨ G.Adj a c ∨ G.Adj b d ∨ G.Adj b z ∨ G.Adj c d ∨ G.Adj c z ∨
        G.Adj e f ∨ G.Adj e g ∨ G.Adj f h ∨ G.Adj f z ∨ G.Adj g h ∨ G.Adj g z)
    (p8 : G.Adj a b ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b z ∨ G.Adj c d ∨ G.Adj d z ∨
        G.Adj e f ∨ G.Adj e h ∨ G.Adj f g ∨ G.Adj f z ∨ G.Adj g h ∨ G.Adj h z)
    (p9 : G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj c z ∨ G.Adj d z ∨
        G.Adj e g ∨ G.Adj e h ∨ G.Adj f g ∨ G.Adj f h ∨ G.Adj g z ∨ G.Adj h z)
    (bad : ∀ i j k, (∀ x, Hit G i j k x) → False) : False := by
  have X {i j k : α} : Hit G i j k i := .inl rfl
  have Y {i j k : α} : Hit G i j k j := .inr (.inl rfl)
  have Z {i j k : α} : Hit G i j k k := .inr (.inr (.inl rfl))
  have L {i j k x : α} (h : G.Adj x i) : Hit G i j k x := .inr (.inr (.inr (.inl h)))
  have M {i j k x : α} (h : G.Adj x j) : Hit G i j k x := .inr (.inr (.inr (.inr (.inl h))))
  have R {i j k x : α} (h : G.Adj x k) : Hit G i j k x := .inr (.inr (.inr (.inr (.inr h))))
  have win (i j k : α)
      (A : Hit G i j k a) (B : Hit G i j k b) (C : Hit G i j k c)
      (D : Hit G i j k d) (E : Hit G i j k e) (F : Hit G i j k f)
      (G' : Hit G i j k g) (H : Hit G i j k h) (Z' : Hit G i j k z) : False := by
    refine bad i j k ?_
    intro x
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  apply incidence p9 p8 p7 p6 p5 p4 p3 p2 p1 p0
  · exact fun hab hfg => win a d g X (L hab.symm) (R hcg) Y (L hae.symm) (R hfg) Z (M hdh.symm) (L haz.symm)
  · exact fun hac hgh => win a b h X Y (L hac.symm) (R hdh) (L hae.symm) (M hbf.symm) (R hgh) Z (L haz.symm)
  · exact fun had hfh => win a c f X (R hbf) Y (L had.symm) (L hae.symm) Z (M hcg.symm) (R hfh.symm) (L haz.symm)
  · exact fun hbc hgh => win a b h X Y (M hbc.symm) (R hdh) (L hae.symm) (M hbf.symm) (R hgh) Z (L haz.symm)
  · exact fun hbd hfg => win a d g X (M hbd) (R hcg) Y (L hae.symm) (R hfg) Z (M hdh.symm) (L haz.symm)
  · exact fun hcd hfh => win a c f X (R hbf) Y (M hcd.symm) (L hae.symm) Z (M hcg.symm) (R hfh.symm) (L haz.symm)
  · exact fun hab hfh => win a c h X (L hab.symm) Y (R hdh) (L hae.symm) (R hfh) (M hcg.symm) Z (L haz.symm)
  · exact fun hac hfg => win a d f X (R hbf) (L hac.symm) Y (L hae.symm) Z (R hfg.symm) (M hdh.symm) (L haz.symm)
  · exact fun had hgh => win a b g X Y (R hcg) (L had.symm) (L hae.symm) (M hbf.symm) Z (R hgh.symm) (L haz.symm)
  · exact fun hbc heh hgz => win b h z (R haz) X (L hbc.symm) (M hdh) (M heh) (L hbf.symm) (R hgz) Y Z
  · exact fun hbd heg hfz => win d g z (R haz) (L hbd) (M hcg) X (M heg) (R hfz) Y (L hdh.symm) Z
  · exact fun hbz heg hfz => win d g z (R haz) (R hbz) (M hcg) X (M heg) (R hfz) Y (L hdh.symm) Z
  · exact fun hcd hef hhz => win c f z (R haz) (M hbf) X (L hcd.symm) (M hef) Y (L hcg.symm) (R hhz) Z
  · exact fun hcz hef hgz => win d f z (R haz) (M hbf) (R hcz) X (M hef) Y (R hgz) (L hdh.symm) Z
  · exact fun hac hef hhz => win c f h (L hac) (M hbf) X (R hdh) (M hef) Y (L hcg.symm) Z (R hhz.symm)
  · exact fun hbz hez hfz => win c d z (R haz) (R hbz) X Y (R hez) (R hfz) (L hcg.symm) (M hdh.symm) Z
  · exact fun hbc hfh => win a c h X (M hbc) Y (R hdh) (L hae.symm) (R hfh) (M hcg.symm) Z (L haz.symm)
  · exact fun hbd hgh => win a b g X Y (R hcg) (M hbd.symm) (L hae.symm) (M hbf.symm) Z (R hgh.symm) (L haz.symm)
  · exact fun hcd hfg => win a d f X (R hbf) (M hcd) Y (L hae.symm) Z (R hfg.symm) (M hdh.symm) (L haz.symm)
  · exact fun hab hdz heg => win b d g (L hab) X (R hcg) Y (R heg) (L hbf.symm) Z (M hdh.symm) (M hdz.symm)
  · exact fun hab heh hgz => win b g h (L hab) X (M hcg) (R hdh) (R heh) (L hbf.symm) Y Z (M hgz.symm)
  · exact fun hbc hef hhz => win c e h (M hae) (L hbc) X (R hdh) Y (M hef.symm) (L hcg.symm) Z (R hhz.symm)
  · exact fun hcz hez hgz => win b d z (R haz) X (R hcz) Y (R hez) (L hbf.symm) (R hgz) (M hdh.symm) Z
  · exact fun hac hbz heh => win b c h (M hac) X Y (R hdh) (R heh) (L hbf.symm) (M hcg.symm) Z (L hbz.symm)
  · exact fun hbd heh hgz => win b e g (M hae) X (R hcg) (L hbd.symm) Y (L hbf.symm) Z (M heh.symm) (R hgz.symm)
  · exact fun had heg hfz => win d f g (L had) (M hbf) (R hcg) X (R heg) Y Z (L hdh.symm) (M hfz.symm)
  · exact fun had hcz hef => win c d f (M had) (R hbf) X Y (R hef) Z (L hcg.symm) (M hdh.symm) (L hcz.symm)
  · exact fun hbc hdz heg => win b d e (R hae) X (L hbc.symm) Y Z (L hbf.symm) (R heg.symm) (M hdh.symm) (M hdz.symm)
  · exact fun hbz hcd heh => win b c e (R hae) X Y (M hcd.symm) Z (L hbf.symm) (M hcg.symm) (R heh.symm) (L hbz.symm)
  · exact fun hcd heg hfz => win d e f (M hae) (R hbf) (L hcd) X Y Z (M heg.symm) (L hdh.symm) (R hfz.symm)
  · exact fun hbc hez hfz => win c d z (R haz) (L hbc) X Y (R hez) (R hfz) (L hcg.symm) (M hdh.symm) Z
  · exact fun hbz heg hfh => win g h z (R haz) (R hbz) (L hcg) (M hdh) (L heg) (M hfh) X Y Z
  · exact fun hbz heh hfg => win g h z (R haz) (R hbz) (L hcg) (M hdh) (M heh) (L hfg) X Y Z
  · exact fun hbz hez hfg => win d g z (R haz) (R hbz) (M hcg) X (R hez) (M hfg) Y (L hdh.symm) Z
  · exact fun hcz hef hgh => win f h z (R haz) (L hbf) (R hcz) (M hdh) (L hef) X (M hgh) Y Z
  · exact fun hbd hcz hef => win c d e (R hae) (M hbd) X Y Z (R hef.symm) (L hcg.symm) (M hdh.symm) (L hcz.symm)
  · exact fun hbd hez hfz => win c d z (R haz) (M hbd) X Y (R hez) (R hfz) (L hcg.symm) (M hdh.symm) Z
  · exact fun hbz heg hfg => win d g z (R haz) (R hbz) (M hcg) X (M heg) (M hfg) Y (L hdh.symm) Z
  · exact fun hbz heh hfz => win c h z (R haz) (R hbz) X (M hdh) (M heh) (R hfz) (L hcg.symm) Y Z
  · exact fun hbz hez hfh => win c h z (R haz) (R hbz) X (M hdh) (R hez) (M hfh) (L hcg.symm) Y Z
  · exact fun hab hcz hfz hgh => win a h z X (L hab.symm) (R hcz) (M hdh) (L hae.symm) (R hfz) (M hgh) Y Z
  · exact fun hbc heh hfz => win c h z (R haz) (L hbc) X (M hdh) (M heh) (R hfz) (L hcg.symm) Y Z
  · exact fun hbd heg hhz => win b g z (R haz) X (M hcg) (L hbd.symm) (M heg) (L hbf.symm) Y (R hhz) Z
  · exact fun hbz heh hfh => win c h z (R haz) (R hbz) X (M hdh) (M heh) (M hfh) (L hcg.symm) Y Z
  · exact fun hcd hef hgz => win d f z (R haz) (M hbf) (L hcd) X (M hef) Y (R hgz) (L hdh.symm) Z
  · exact fun hcd hez hgz => win b d z (R haz) X (M hcd) Y (R hez) (L hbf.symm) (R hgz) (M hdh.symm) Z
  · exact fun hcz hef hfg => win d f z (R haz) (M hbf) (R hcz) X (M hef) Y (M hfg.symm) (L hdh.symm) Z
  · exact fun hcz heh hfg => win f h z (R haz) (L hbf) (R hcz) (M hdh) (M heh) X (L hfg.symm) Y Z
  · exact fun hdz hef hgh => win f g z (R haz) (L hbf) (M hcg) (R hdz) (L hef) X Y (M hgh.symm) Z
  · exact fun hdz heg hfh => win f g z (R haz) (L hbf) (M hcg) (R hdz) (M heg) X Y (L hfh.symm) Z
  · exact fun hab hcd hef heg => win a d e X (L hab.symm) (M hcd) Y Z (R hef.symm) (R heg.symm) (M hdh.symm) (L haz.symm)
  · exact fun hac hbd hef heg => win a d e X (M hbd) (L hac.symm) Y Z (R hef.symm) (R heg.symm) (M hdh.symm) (L haz.symm)
  · exact fun hac hdz hfh hgz => win a f z X (M hbf) (L hac.symm) (R hdz) (L hae.symm) Y (R hgz) (M hfh.symm) Z
  · exact fun had hbc hef heh => win a c e X (M hbc) Y (L had.symm) Z (R hef.symm) (M hcg.symm) (R heh.symm) (L haz.symm)
  · exact fun hbz hcz hef heg => win d e z (M hae) (R hbz) (R hcz) X Y (M hef.symm) (M heg.symm) (L hdh.symm) Z
  · exact fun hbc hdz hef => win c d e (R hae) (L hbc) X Y Z (R hef.symm) (L hcg.symm) (M hdh.symm) (M hdz.symm)
  · exact fun hbc heg hhz => win b e h (M hae) X (L hbc.symm) (R hdh) Y (L hbf.symm) (M heg.symm) Z (R hhz.symm)
  · exact fun hbc hez hgz => win b d z (R haz) X (L hbc.symm) Y (R hez) (L hbf.symm) (R hgz) (M hdh.symm) Z
  · exact fun hbd hcz heh => win b c e (R hae) X Y (L hbd.symm) Z (L hbf.symm) (M hcg.symm) (R heh.symm) (M hcz.symm)
  · exact fun hbd hef hgz => win d e g (M hae) (L hbd) (R hcg) X Y (M hef.symm) Z (L hdh.symm) (R hgz.symm)
  · exact fun hbd hez hhz => win b c z (R haz) X Y (L hbd.symm) (R hez) (L hbf.symm) (M hcg.symm) (R hhz) Z
  · exact fun hbz hcd heg => win b d e (R hae) X (M hcd) Y Z (L hbf.symm) (R heg.symm) (M hdh.symm) (L hbz.symm)
  · exact fun hcd heh hfz => win c e f (M hae) (R hbf) X (L hcd.symm) Y Z (L hcg.symm) (M heh.symm) (R hfz.symm)
  · exact fun hcd hez hhz => win b c z (R haz) X Y (M hcd.symm) (R hez) (L hbf.symm) (M hcg.symm) (R hhz) Z
  · exact fun hcz hez hfg => win d f z (R haz) (M hbf) (R hcz) X (R hez) Y (M hfg.symm) (L hdh.symm) Z
  · exact fun hdz hez hgh => win b g z (R haz) X (M hcg) (R hdz) (R hez) (L hbf.symm) Y (M hgh.symm) Z
  · exact fun hab hac hef heg => win a d e X (L hab.symm) (L hac.symm) Y Z (R hef.symm) (R heg.symm) (M hdh.symm) (L haz.symm)
  · exact fun hab hac hfz hgz => win a d z X (L hab.symm) (L hac.symm) Y (L hae.symm) (R hfz) (R hgz) (M hdh.symm) Z
  · exact fun hab hcd hef heh => win a c e X (L hab.symm) Y (M hcd.symm) Z (R hef.symm) (M hcg.symm) (R heh.symm) (L haz.symm)
  · exact fun hac hbd heg heh => win a b e X Y (L hac.symm) (M hbd.symm) Z (M hbf.symm) (R heg.symm) (R heh.symm) (L haz.symm)
  · exact fun had hbc heg heh => win a b e X Y (M hbc.symm) (L had.symm) Z (M hbf.symm) (R heg.symm) (R heh.symm) (L haz.symm)
  · exact fun hbc hbd heg heh => win a b e X Y (M hbc.symm) (M hbd.symm) Z (M hbf.symm) (R heg.symm) (R heh.symm) (L haz.symm)
  · exact fun hbc hcd hef heh => win a c e X (M hbc) Y (M hcd.symm) Z (R hef.symm) (M hcg.symm) (R heh.symm) (L haz.symm)
  · exact fun hbd hcd hef heg => win a d e X (M hbd) (M hcd) Y Z (R hef.symm) (R heg.symm) (M hdh.symm) (L haz.symm)

-- Every vertex must have a second neighbor. Apply connectedness to
-- the unions of two pairs avoiding a, to rule out four-vertex components.
set_option maxHeartbeats 3000000 in
private lemma options
    (G : SimpleGraph α) (a b c d e f g h z : α)
    (hall : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g ∨ x = h ∨ x = z)
    (hae : G.Adj a e) (hbf : G.Adj b f) (hcg : G.Adj c g)
    (hdh : G.Adj d h) (haz : G.Adj a z)
    (naf : ¬ G.Adj a f) (nag : ¬ G.Adj a g) (nah : ¬ G.Adj a h)
    (nbe : ¬ G.Adj b e) (nbg : ¬ G.Adj b g) (nbh : ¬ G.Adj b h)
    (nce : ¬ G.Adj c e) (ncf : ¬ G.Adj c f) (nch : ¬ G.Adj c h)
    (nde : ¬ G.Adj d e) (ndf : ¬ G.Adj d f) (ndg : ¬ G.Adj d g)
    (hc : Joined G) (hn : Fintype.card α = 9) (hl : ¬ ∃ x y, Sole G x y)
    (bad : ∀ i j k, (∀ x, Hit G i j k x) → False) : False := by
  have other (x y : α) (ha : G.Adj x y) : ∃ w, G.Adj x w ∧ w ≠ y := by
    by_contra! h
    exact hl ⟨x, y, ha, h⟩
  have cross (i j k l : α) :
      ∃ u v, (u = i ∨ u = j ∨ u = k ∨ u = l) ∧
        (v ≠ i ∧ v ≠ j ∧ v ≠ k ∧ v ≠ l) ∧ G.Adj u v := by
    have hp : ({i, j, k, l} : Finset α) ≠ univ := by
      intro he
      have h₁ := card_insert_le i ({j, k, l} : Finset α)
      have h₂ := card_insert_le j ({k, l} : Finset α)
      have h₃ := card_insert_le k ({l} : Finset α)
      rw [he, card_univ, hn] at h₁
      rw [card_singleton] at h₃
      omega
    obtain ⟨u, hu, v, hv, ha⟩ := hc _ (insert_nonempty _ _) hp
    simp only [mem_insert, mem_singleton, not_or] at hu hv
    exact ⟨u, v, hu, hv, ha⟩
  refine triples G a b c d e f g h z hall hae hbf hcg hdh haz
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ bad
  · obtain ⟨u, hu, hne⟩ := other b f hbf
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, hu, hne⟩ := other c g hcg
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, hu, hne⟩ := other d h hdh
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, hu, hne⟩ := other e a hae.symm
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, hu, hne⟩ := other f b hbf.symm
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, hu, hne⟩ := other g c hcg.symm
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, hu, hne⟩ := other h d hdh.symm
    have hv := hall u
    have hr := hu.symm
    have hn' := hu.ne
    grind (splits := 20) only
  · obtain ⟨u, v, hu, hv, ha⟩ := cross b c f g
    have hv' := hall v
    have hr := ha.symm
    grind (splits := 25) only
  · obtain ⟨u, v, hu, hv, ha⟩ := cross b d f h
    have hv' := hall v
    have hr := ha.symm
    grind (splits := 25) only
  · obtain ⟨u, v, hu, hv, ha⟩ := cross c d g h
    have hv' := hall v
    have hr := ha.symm
    grind (splits := 25) only

private lemma nine (G : SimpleGraph α) (hc : Joined G) (hn : Fintype.card α = 9)
    (hg : 4 ≤ G.dominationNumber) (hl : ¬ ∃ x y, Sole G x y) : False := by
  classical
  have bad (i j k : α) (h : ∀ x, Hit G i j k x) : False := by
    have hcov : Covers G univ {i, j, k} := by
      intro x _
      rcases h x with rfl | rfl | rfl | ha | ha | ha
      · exact .inl (by simp)
      · exact .inl (by simp)
      · exact .inl (by simp)
      · exact .inr ⟨i, by simp, ha⟩
      · exact .inr ⟨j, by simp, ha⟩
      · exact .inr ⟨k, by simp, ha⟩
    have h₁ := hard_univ G _ hcov
    have h₂ := card_insert_le i ({j, k} : Finset α)
    have h₃ := card_insert_le j ({k} : Finset α)
    rw [card_singleton] at h₃
    omega
  have nn (x : α) (_ : x ∈ (univ : Finset α)) : ∃ y ∈ (univ : Finset α), G.Adj x y := by
    obtain ⟨y, hy⟩ := neighbor G hc (by omega) x
    exact ⟨y, mem_univ _, hy⟩
  obtain ⟨S, -, cov, hpriv⟩ := private_neighbors G univ nn
  choose! f hf ha hu using hpriv
  have inj : Set.InjOn f S := by
    intro x hx y hy he
    exact hu y hy x hx (he ▸ (ha x hx).symm)
  have dis : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro x hx him
    obtain ⟨y, hy, rfl⟩ := mem_image.mp him
    exact (mem_sdiff.mp (hf y hy)).2 hx
  have low := hg.trans (hard_univ G S cov)
  have size := card_union_of_disjoint dis
  rw [card_image_iff.mpr inj] at size
  have up := card_le_univ (S ∪ S.image f)
  have four : S.card = 4 := by omega
  obtain ⟨z, hz⟩ := card_eq_one.mp (show ((S ∪ S.image f)ᶜ).card = 1 by
    rw [card_compl]
    omega)
  have out : z ∉ S := by
    have hz' : z ∈ (S ∪ S.image f)ᶜ := hz.symm ▸ mem_singleton_self _
    exact fun h => mem_compl.mp hz' (mem_union_left _ h)
  obtain ⟨a, hA, hza⟩ := (cov z (mem_univ _)).resolve_left out
  obtain ⟨b, c, d, hbc, hbd, hcd, her⟩ :=
    card_eq_three.mp (show (S.erase a).card = 3 by rw [card_erase_of_mem hA, four])
  have hnA : a ∉ ({b, c, d} : Finset α) := by rw [← her]; exact notMem_erase _ _
  simp only [mem_insert, mem_singleton, not_or] at hnA
  change a ≠ b ∧ a ≠ c ∧ a ≠ d at hnA
  obtain ⟨hab, hac, had⟩ := hnA
  have hs : S = {a, b, c, d} := by rw [← her, insert_erase hA]
  have hB : b ∈ S := by rw [hs]; simp
  have hC : c ∈ S := by rw [hs]; simp
  have hD : d ∈ S := by rw [hs]; simp
  have allv (x : α) : x = a ∨ x = b ∨ x = c ∨ x = d ∨
      x = f a ∨ x = f b ∨ x = f c ∨ x = f d ∨ x = z := by
    by_cases hx : x ∈ S ∪ S.image f
    · rw [hs] at hx
      simp only [mem_union, mem_insert, mem_singleton, image_insert, image_singleton] at hx
      tauto
    · have h : x ∈ (S ∪ S.image f)ᶜ := mem_compl.mpr hx
      rw [hz, mem_singleton] at h
      simp [h]
  have miss {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : ¬ G.Adj x (f y) :=
    fun h => hne (hu y hy x hx h.symm)
  exact options G a b c d (f a) (f b) (f c) (f d) z allv
    (ha _ hA) (ha _ hB) (ha _ hC) (ha _ hD) hza.symm
    (miss hA hB hab) (miss hA hC hac) (miss hA hD had)
    (miss hB hA hab.symm) (miss hB hC hbc) (miss hB hD hbd)
    (miss hC hA hac.symm) (miss hC hB hbc.symm) (miss hC hD hcd)
    (miss hD hA had.symm) (miss hD hB hbd.symm) (miss hD hC hcd.symm)
    hc hn hl bad

private lemma bound (H : SimpleGraph β) (n : ℕ) :
    ∀ {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X),
      Fintype.card X = n → n ≤ 10 → (n ≤ 9 ∨ 5 ≤ G.dominationNumber) → Good G H := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ G he hn hlarge
    by_cases hsmall : G.dominationNumber ≤ 3
    · exact small G H hsmall
    by_cases hc : Joined G
    · have hs : G.dominationNumber ≤ Fintype.card X := by
        rw [← card_univ]
        exact hard_univ G _ fun _ hx => .inl hx
      by_cases h : n ≤ 2 * G.dominationNumber
      · refine tight G H univ ?_ (hard_univ G) (by rw [card_univ, he]; exact h)
        intro x _
        obtain ⟨y, hy⟩ := neighbor G hc (by omega) x
        exact ⟨y, mem_univ _, hy⟩
      have hnine : Fintype.card X = 9 := by omega
      by_cases hl : ∃ x y, Sole G x y
      · exact leaf_case G H hc hnine (by omega) hl
      exact (nine G hc hnine (by omega) hl).elim
    · unfold Joined at hc
      push Not at hc
      obtain ⟨S, hS, hne, noedge⟩ := hc
      have sub (T : Finset X) (ht : T.card < n) : Good (G.induce (T : Set X)) H := by
        apply ih T.card ht
        · exact Fintype.card_coe T
        · omega
        · exact .inl (by omega)
      refine combine G H S ?_ (sub S ?_) (sub Sᶜ ?_)
      · intro x hx y hxy
        by_contra hy
        exact noedge x hx y hy hxy
      · by_contra! h
        exact hne (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, he]; exact h))
      · rw [card_compl]
        have := card_pos.mpr hS
        have := card_le_univ S
        omega

end VzTen

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro α β _ _ _ _ G H hn _ _ _ _ _ _ hg
  exact VzTen.bound H _ G rfl hn (.inr hg)


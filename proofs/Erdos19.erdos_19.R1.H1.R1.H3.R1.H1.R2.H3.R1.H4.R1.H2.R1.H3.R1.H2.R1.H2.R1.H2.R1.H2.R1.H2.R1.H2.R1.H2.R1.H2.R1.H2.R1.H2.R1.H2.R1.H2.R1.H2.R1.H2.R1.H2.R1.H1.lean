import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`6 ≤ D_b`, `n ≤ q_CL` corner)
via Chang-Lawler++ (`color_LU_qCL_best`) and 1-stage Konig-Delta / 2-stage Konig-Galvin coloring. -/

open Finset
open scoped Classical


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2

private def directs {α β : Type*} (rank : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ rank f < rank e) ∨ (e.2 = f.2 ∧ rank e < rank f)

private theorem kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (rank : α × β → ℕ)
    (hr : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs rank e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs rank e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → rank e ≤ rank f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ rank f < rank e
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, hlt.trans h'⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          have hdiff := hr e (hTE (hA he)) f (hTE (hA hf)) hne hadj
          rcases hadj with h | h
          · have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S rank ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr e (hTE he) f (hTE hfT) hne (Or.inl hfe.symm)
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

private theorem color_from_rank {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (rank : α × β → ℕ) (defaultColor : γ)
    (hr : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs rank e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs rank e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel E rank hr W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        have hls : ∀ f ∈ R, (R.filter (directs rank f)).card < ((ls f).erase a).card := by
          intro f hf
          have hfT := hR hf
          have hsub := Finset.filter_subset_filter (directs rank f) hR
          have hle := Finset.card_le_card hsub
          by_cases hfa : a ∈ ls f
          · obtain ⟨g, hg, hd⟩ := hkd f (Finset.mem_filter.mpr ⟨hfT, hfa⟩)
              (Finset.mem_sdiff.mp hf).2
            have hgn : g ∉ R.filter (directs rank f) := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hg
            have hinc := Finset.card_le_card
              (Finset.insert_subset (Finset.mem_filter.mpr ⟨hKT hg, hd⟩) hsub)
            rw [Finset.card_insert_of_notMem hgn] at hinc
            rw [Finset.card_erase_of_mem hfa]
            have := hs f hfT
            omega
          · rw [Finset.erase_eq_of_notMem hfa]
            exact hle.trans_lt (hs f hfT)
        obtain ⟨c, hcl, hcp⟩ :=
          ih R (hR.trans hTE) hRc (fun f => (ls f).erase a) hls
        let c' (f : α × β) := if f ∈ K then a else c f
        refine ⟨c', ?_, ?_⟩
        · intro f hf
          by_cases hk : f ∈ K
          · simpa [c', hk] using (Finset.mem_filter.mp (hKW hk)).2
          · simpa [c', hk] using
              (Finset.mem_erase.mp (hcl f (Finset.mem_sdiff.mpr ⟨hf, hk⟩))).2
        · intro f hf g hg hne hadj
          by_cases hfK : f ∈ K <;> by_cases hgK : g ∈ K
          · exact (hki f hfK g hgK hne hadj).elim
          · simp only [c', if_pos hfK, if_neg hgK]
            exact (Finset.mem_erase.mp (hcl g (Finset.mem_sdiff.mpr ⟨hg, hgK⟩))).1.symm
          · simp only [c', if_neg hfK, if_pos hgK]
            exact (Finset.mem_erase.mp (hcl f (Finset.mem_sdiff.mpr ⟨hf, hfK⟩))).1
          · simp only [c', if_neg hfK, if_neg hgK]
            exact hcp f (Finset.mem_sdiff.mpr ⟨hf, hfK⟩)
              g (Finset.mem_sdiff.mpr ⟨hg, hgK⟩) hne hadj
      · have ht' := Finset.not_nonempty_iff_eq_empty.mp ht
        exact ⟨fun _ => defaultColor, by simp [ht'], by simp [ht']⟩
  exact aux E.card E (Finset.Subset.refl _) le_rfl lists hl

private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e => e.1 = x)

private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e => e.2 = y)

private def isMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f

private theorem card_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) (hmap : ∀ a ∈ S, f a ∈ T) :
    S.card ≤ T.card ∧ (S.card = T.card → ∀ b ∈ T, ∃ a ∈ S, f a = b) := by
  classical
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hmap a ha
  have hc := Finset.card_image_of_injOn hinj
  refine ⟨hc ▸ Finset.card_le_card hsub, ?_⟩
  intro he b hb
  have heq : S.image f = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Finset.mem_image.mp (heq.symm ▸ hb)

private theorem row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (x : α) :
    (row E x).card ≤ Y.card ∧
      ((row E x).card = Y.card → ∀ y ∈ Y, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (row E x) Y Prod.snd
    (fun a ha b hb h => Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).2)
  refine ⟨hle, fun hc y hy => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hw⟩ := hall hc y hy
  obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp

private theorem col_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (y : β) :
    (col E y).card ≤ X.card ∧
      ((col E y).card = X.card → ∀ x ∈ X, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (col E y) X Prod.fst
    (fun a ha b hb h => Prod.ext h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).1)
  refine ⟨hle, fun hc x hx => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hv⟩ := hall hc x hx
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp


end E19PairwiseBCollision


/- Part 3A: Linear-space setup, assembly bridge, grid helpers, and reserved matching lemmas. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def pairOf {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

private def U_of {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ B

private def LU_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase B).filter (fun e => 2 ≤ (e ∩ U_of B).card)

private def crossG {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ U_of B).filter (fun e => pairOf e ∈ L)

private def H2_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (LU_of L B).filter (fun a => a.card = 2)

private def T_of {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun a => v ∈ a)

private def Fhit_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun a => (a ∩ B).Nonempty)

private def hitB_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (y : Fin n) : ℕ :=
  (F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card

private def B0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 0)

private def B1_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 1)

private def B2_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 2)

private def D0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0)

private def C0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0 ∧ (T_of F y).card = (U_of B).card - 1)

private lemma mem_U_iff {n : ℕ} {B : Finset (Fin n)} {y : Fin n} : y ∈ U_of B ↔ y ∉ B := by
  simp [U_of]

private lemma card_U_add_card_B {n : ℕ} (B : Finset (Fin n)) : (U_of B).card + B.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma unique_block_of_two {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a c : Finset (Fin n)} (ha : a ∈ L) (hc : c ∈ L)
    {x y : Fin n} (hxy : x ≠ y) (hxa : x ∈ a) (hya : y ∈ a) (hxc : x ∈ c) (hyc : y ∈ c) :
    a = c := by
  by_contra hne
  have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ c := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr (by constructor <;> assumption)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h1
  have h2 := hlin a ha c hc hne
  omega

private lemma pair_mem_H2_disjoint {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (ha : a ∈ H2_of L B) : Disjoint a B := by
  obtain ⟨haLU, hacard⟩ := Finset.mem_filter.mp ha
  have h2 := (Finset.mem_filter.mp haLU).2
  have hsub : a ∩ U_of B ⊆ a := Finset.inter_subset_left
  have heq : a ∩ U_of B = a := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine Finset.disjoint_left.mpr fun x hxa hxB => ?_
  have := Finset.mem_inter.mp (heq.symm ▸ hxa)
  exact mem_U_iff.mp this.2 hxB

private lemma block_inter_B_add_inter_U {n : ℕ} (B a : Finset (Fin n)) :
    (a ∩ B).card + (a ∩ U_of B).card = a.card := by
  have hun : (a ∩ B) ∪ (a ∩ U_of B) = a := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, mem_U_iff]; tauto
  have hdisj : Disjoint (a ∩ B) (a ∩ U_of B) := Finset.disjoint_left.mpr fun x h1 h2 =>
    mem_U_iff.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma LU_inter_B_le_one {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (ha : a ∈ LU_of L B) : (a ∩ B).card ≤ 1 := by
  have haE := (Finset.mem_filter.mp ha).1
  exact hlin a (Finset.mem_erase.mp haE).2 B hB (Finset.mem_erase.mp haE).1

private lemma H2_mem_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z) :
    ({y, z} : Finset (Fin n)) ∈ H2_of L B ↔ ({y, z} : Finset (Fin n)) ∈ L := by
  constructor
  · intro h
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  · intro hL
    have hne : ({y, z} : Finset (Fin n)) ≠ B := fun h => mem_U_iff.mp hy (h ▸ Finset.mem_insert_self y {z})
    have hinter : ({y, z} : Finset (Fin n)) ∩ U_of B = {y, z} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl); exact ⟨Or.inl rfl, hy⟩; exact ⟨Or.inr rfl, hz⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hL⟩, ?_⟩, Finset.card_pair hyz⟩
    rw [hinter, Finset.card_pair hyz]

private lemma mem_LU_of_two_in_U {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (haL : a ∈ L) {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z)
    (hya : y ∈ a) (hza : z ∈ a) : a ∈ LU_of L B := by
  have hne : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ hya)
  have hsub : ({y, z} : Finset (Fin n)) ⊆ a ∩ U_of B := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hya, hy⟩
    · exact Finset.mem_inter.mpr ⟨hza, hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hyz] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, haL⟩, hc⟩

/-- Partition identity: for every `y ∈ U`, `∑_{a ∈ T(y)} (|a ∩ U| - 1) = |U| - 1`. -/
private lemma sum_T_card_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := by
  let F := LU_of L B
  let T := T_of F y
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U_of B).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2)
  have hbiu : T.biUnion (fun a => (a ∩ U_of B).erase y) = (U_of B).erase y := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨a, _, hwy, _, hwU⟩; exact ⟨hwy, hwU⟩
    · rintro ⟨hwy, hwU⟩
      obtain ⟨a, haL, hwa, hya⟩ := hcov w y hwy
      have haF : a ∈ F := mem_LU_of_two_in_U haL hwU hy hwy hwa hya
      exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya⟩, hwy, hwa, hwU⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiu, Finset.card_erase_of_mem hy] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hya : y ∈ a ∩ U_of B := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hy⟩
  exact (Finset.card_erase_of_mem hya).symm

private lemma deg_LU_u_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card ≤ (U_of B).card - 1 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  have hle : (T_of (LU_of L B) y).sum (fun _ => 1) ≤ (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) :=
    Finset.sum_le_sum fun a ha => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at hle
  exact hle

private lemma T_card_eq_u_sub_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card = (U_of B).card - 1 ↔
      ∀ a ∈ T_of (LU_of L B) y, (a ∩ U_of B).card = 2 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  constructor
  · intro heq a ha
    have hge : ∀ c ∈ T_of (LU_of L B) y, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
    have hlt : ¬ (2 ≤ (a ∩ U_of B).card - 1) := by
      intro h2
      have hsum_er : (T_of (LU_of L B) y).card - 1 ≤
          ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
        calc (T_of (LU_of L B) y).card - 1
            = ((T_of (LU_of L B) y).erase a).card := (Finset.card_erase_of_mem ha).symm
          _ = ((T_of (LU_of L B) y).erase a).sum (fun _ => 1) := by simp
          _ ≤ ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
              Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
      have hadd := Finset.add_sum_erase (T_of (LU_of L B) y) (fun c => (c ∩ U_of B).card - 1) ha
      omega
    have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    omega
  · intro hall
    have h1 : (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (T_of (LU_of L B) y).card := by
      calc (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1)
          = (T_of (LU_of L B) y).sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by rw [hall a ha]
        _ = (T_of (LU_of L B) y).card := by simp
    omega

/-- When `|T(y)| = u - 2`, there is a unique `a₀ ∈ T(y)` with `|a₀ ∩ U| = 3` and all other `a ∈ T(y)` have `|a ∩ U| = 2`. -/
private lemma T_card_eq_u_sub_two_structure {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) (hu2 : 2 ≤ (U_of B).card) (hT : (T_of (LU_of L B) y).card = (U_of B).card - 2) :
    ∃ a₀ ∈ T_of (LU_of L B) y, (a₀ ∩ U_of B).card = 3 ∧
      ∀ a ∈ T_of (LU_of L B) y, a ≠ a₀ → (a ∩ U_of B).card = 2 := by
  let T := T_of (LU_of L B) y
  have hsum : T.sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := sum_T_card_sub_one hlin hcov hy
  have hT' : T.card = (U_of B).card - 2 := hT
  have hge : ∀ c ∈ T, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
  have hex : ∃ a₀ ∈ T, 3 ≤ (a₀ ∩ U_of B).card := by
    by_contra hall
    push Not at hall
    have h1 : T.sum (fun a => (a ∩ U_of B).card - 1) = T.card := by
      calc T.sum (fun a => (a ∩ U_of B).card - 1)
          = T.sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by
            have := hall a ha; have := hge a ha; omega
        _ = T.card := by simp
    omega
  obtain ⟨a₀, ha₀, h3⟩ := hex
  have hadd := Finset.add_sum_erase T (fun c => (c ∩ U_of B).card - 1) ha₀
  have hsum_er : T.card - 1 ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc T.card - 1 = (T.erase a₀).card := (Finset.card_erase_of_mem ha₀).symm
      _ = (T.erase a₀).sum (fun _ => 1) := by simp
      _ ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have h3eq : (a₀ ∩ U_of B).card = 3 := by omega
  refine ⟨a₀, ha₀, h3eq, fun a ha hne => ?_⟩
  have ha_er : a ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hne, ha⟩
  have hadd2 := Finset.add_sum_erase (T.erase a₀) (fun c => (c ∩ U_of B).card - 1) ha_er
  have hsum_er2 : (T.erase a₀).card - 1 ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc (T.erase a₀).card - 1 = ((T.erase a₀).erase a).card := (Finset.card_erase_of_mem ha_er).symm
      _ = ((T.erase a₀).erase a).sum (fun _ => 1) := by simp
      _ ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  have hce : (T.erase a₀).card = T.card - 1 := Finset.card_erase_of_mem ha₀
  have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hce_pos : 1 ≤ (T.erase a₀).card := Finset.card_pos.mpr ⟨a, ha_er⟩
  omega

/-- Exact column degree in `G`: `|col G y| + hitB y = |B|`. -/
private lemma col_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (col (crossG L B) y).card + hitB_of (LU_of L B) B y = B.card := by
  let F := LU_of L B
  let G := crossG L B
  let B_miss := B.filter (fun x => (x, y) ∉ G)
  let B_hit := B.filter (fun x => (x, y) ∈ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun x => (x, y) ∈ G)
  have hcol_eq : (col G y).card = B_hit.card := by
    have himg : B_hit.image (fun x => (x, y)) = col G y := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, B_hit, col]
      constructor
      · rintro ⟨x, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hey⟩
        have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
        exact ⟨e.1, ⟨hxB, hey ▸ hG⟩, Prod.ext rfl hey.symm⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hmiss_eq : B_miss.card = hitB_of F B y := by
    let Fhit_y := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
    refine Finset.card_bij (fun x hx => (hcov x y (fun h => mem_U_iff.mp hy (h ▸ (Finset.mem_filter.mp hx).1))).choose)
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxB, hnG⟩ := Finset.mem_filter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have ha := (hcov x y hxy).choose_spec
      set a := (hcov x y hxy).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ ha.2.2)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a ha.1 B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨ha.2.2, hy⟩⟩
        by_contra hlt
        have hcB : (a ∩ B).card = 1 := by omega
        have hcU : (a ∩ U_of B).card = 1 := by omega
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact ha.2.1; exact ha.2.2
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hy⟩, hpair ▸ ha.1⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, ha.1⟩, h2U⟩,
        ha.2.2, ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁B := (Finset.mem_filter.mp hx₁).1
      have hx₂B := (Finset.mem_filter.mp hx₂).1
      have h1 := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose_spec
      have h2 := (hcov x₂ y (fun h => mem_U_iff.mp hy (h ▸ hx₂B))).choose_spec
      set a := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ h1.2.2)
      have hle1 := hlin a h1.1 B hB haB
      have h1m : x₁ ∈ a ∩ B := Finset.mem_inter.mpr ⟨h1.2.1, hx₁B⟩
      have h2m : x₂ ∈ a ∩ B := Finset.mem_inter.mpr ⟨heq ▸ h2.2.1, hx₂B⟩
      exact Finset.card_le_one.mp hle1 _ h1m _ h2m
    · intro a ha
      obtain ⟨haF, hya, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxa, hxB⟩ := Finset.mem_inter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      have hnG : (x, y) ∉ G := by
        intro hG
        have hpL := (Finset.mem_filter.mp hG).2
        have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
        have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hnG⟩, ?_⟩
      have hsp := (hcov x y hxy).choose_spec
      exact unique_block_of_two hlin hsp.1 haL hxy hsp.2.1 hsp.2.2 hxa hya
  rw [hcol_eq, ← hmiss_eq]
  exact hpart

/-- Exact row degree in `G`: `|row G x| + ∑_{a ∈ T(x)} |a ∩ U| = |U|`. -/
private lemma row_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) = (U_of B).card := by
  let F := LU_of L B
  let G := crossG L B
  let U_hit := (U_of B).filter (fun y => (x, y) ∈ G)
  let U_miss := (U_of B).filter (fun y => (x, y) ∉ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := U_of B) (fun y => (x, y) ∈ G)
  have hrow_eq : (row G x).card = U_hit.card := by
    have himg : U_hit.image (fun y => (x, y)) = row G x := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, U_hit, row]
      constructor
      · rintro ⟨y, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hex⟩
        have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).2
        exact ⟨e.2, ⟨hyU, hex ▸ hG⟩, Prod.ext hex.symm rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hdisj : (T_of F x : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U_of B) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun y hya hyc => ?_
    have hyU := (Finset.mem_inter.mp hya).2
    have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hxy (Finset.mem_filter.mp ha).2 (Finset.mem_inter.mp hya).1
      (Finset.mem_filter.mp hc).2 (Finset.mem_inter.mp hyc).1)
  have hbiu : (T_of F x).biUnion (fun a => a ∩ U_of B) = U_miss := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, U_miss]
    constructor
    · rintro ⟨a, haT, hya, hyU⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      have haF := (Finset.mem_filter.mp haT).1
      have hxa := (Finset.mem_filter.mp haT).2
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      refine ⟨hyU, fun hG => ?_⟩
      have hpL := (Finset.mem_filter.mp hG).2
      have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
        (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hadd := block_inter_B_add_inter_U B a
      have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
      have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
      omega
    · rintro ⟨hyU, hnG⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
      have haB : a ≠ B := fun h => mem_U_iff.mp hyU (h ▸ hya)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a haL B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyU⟩⟩
        by_contra hlt
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hxa; exact hya
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyU⟩, hpair ▸ haL⟩)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, hxa⟩, hya, hyU⟩
  have hsum_eq : (T_of F x).sum (fun a => (a ∩ U_of B).card) = U_miss.card := by
    rw [← hbiu, Finset.card_biUnion hdisj]
  rw [hrow_eq, hsum_eq]
  exact hpart

private lemma row_crossG_le_sub_two_mul {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + 2 * (T_of (LU_of L B) x).card ≤ (U_of B).card := by
  have h := row_crossG_card hB hlin hcov hx
  have hle : 2 * (T_of (LU_of L B) x).card ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) := by
    calc 2 * (T_of (LU_of L B) x).card
        = (T_of (LU_of L B) x).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  omega

private lemma B0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B0_of (LU_of L B) B) {y : Fin n} (hy : y ∈ U_of B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hxB, hx0⟩ := Finset.mem_filter.mp hx
  have h := row_crossG_card hB hlin hcov hxB
  have hTempty : T_of (LU_of L B) x = ∅ := Finset.card_eq_zero.mp hx0
  rw [hTempty, Finset.sum_empty, add_zero] at h
  exact (row_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) x).2 h y hy

private lemma D0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ D0_of (LU_of L B) B) {x : Fin n} (hx : x ∈ B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hyU, hy0⟩ := Finset.mem_filter.mp hy
  have h := col_crossG_card hB hsize hlin hcov hyU
  rw [hy0, add_zero] at h
  exact (col_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) y).2 h x hx

/-- Partition of `B` into `B0 ⊔ B1 ⊔ B2` when `deg_F(x) ≤ 2` for all `x ∈ B`. -/
private lemma card_B_partition {n : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hdb : ∀ x ∈ B, (T_of F x).card ≤ 2) :
    (B0_of F B).card + (B1_of F B).card + (B2_of F B).card = B.card := by
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hun]

/-- Double counting `F_hit` by `B`: `|F_hit| = ∑_{x ∈ B} |T(x)| = |B1| + 2 * |B2|`. -/
private lemma card_Fhit_eq_sum_B {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) :
    (Fhit_of (LU_of L B) B).card = B.sum (fun x => (T_of (LU_of L B) x).card) := by
  let F := LU_of L B
  have hdisj : (B : Set (Fin n)).PairwiseDisjoint (fun x => T_of F x) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
    have haF := (Finset.mem_filter.mp ha₁).1
    have hle1 := LU_inter_B_le_one hB hlin haF
    exact hne (Finset.card_le_one.mp hle1 _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, hx₁⟩) _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂).2, hx₂⟩))
  have hbiu : B.biUnion (fun x => T_of F x) = Fhit_of F B := by
    ext a
    simp only [Finset.mem_biUnion, T_of, Fhit_of, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxB, haF, hxa⟩; exact ⟨haF, x, hxa, hxB⟩
    · rintro ⟨haF, x, hxa, hxB⟩; exact ⟨x, hxB, haF, hxa⟩
  rw [← hbiu, Finset.card_biUnion hdisj]

private lemma card_Fhit_eq_B1_add_two_B2 {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2) :
    (Fhit_of (LU_of L B) B).card = (B1_of (LU_of L B) B).card + 2 * (B2_of (LU_of L B) B).card := by
  let F := LU_of L B
  rw [card_Fhit_eq_sum_B hB hlin]
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h : (T_of F x).card ≤ 2 := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  have s0 : (B0_of F B).sum (fun x => (T_of F x).card) = 0 :=
    Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
  have s1 : (B1_of F B).sum (fun x => (T_of F x).card) = (B1_of F B).card := by
    calc (B1_of F B).sum (fun x => (T_of F x).card)
        = (B1_of F B).sum (fun _ => 1) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = (B1_of F B).card := by simp
  have s2 : (B2_of F B).sum (fun x => (T_of F x).card) = 2 * (B2_of F B).card := by
    calc (B2_of F B).sum (fun x => (T_of F x).card)
        = (B2_of F B).sum (fun _ => 2) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = 2 * (B2_of F B).card := by simp [mul_comm]
  calc B.sum (fun x => (T_of F x).card)
      = ((B0_of F B ∪ B1_of F B) ∪ B2_of F B).sum (fun x => (T_of F x).card) := by rw [hun]
    _ = (B0_of F B).sum (fun x => (T_of F x).card) + (B1_of F B).sum (fun x => (T_of F x).card) +
          (B2_of F B).sum (fun x => (T_of F x).card) := by rw [Finset.sum_union h012, Finset.sum_union h01]
    _ = (B1_of F B).card + 2 * (B2_of F B).card := by rw [s0, s1, s2, zero_add]

/-- Double counting `hitB` on `U \ D0`: `2 * |F_hit| ≤ ∑_{y ∈ U \ D0} hitB y`. -/
private lemma two_mul_Fhit_le_sum_hitB {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    2 * (Fhit_of (LU_of L B) B).card ≤ (U_of B \ D0_of (LU_of L B) B).sum (hitB_of (LU_of L B) B) := by
  let F := LU_of L B
  let Fh := Fhit_of F B
  let U1 := U_of B \ D0_of F B
  have h1 : 2 * Fh.card ≤ Fh.sum (fun a => (a ∩ U1).card) := by
    calc 2 * Fh.card = Fh.sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ Fh.sum (fun a => (a ∩ U1).card) := Finset.sum_le_sum fun a ha => by
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩⟩
          have h0 := (Finset.mem_filter.mp hyD).2
          have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          omega
        exact (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
  have h2 : Fh.sum (fun a => (a ∩ U1).card) = U1.sum (hitB_of F B) := by
    have lhs : Fh.sum (fun a => (a ∩ U1).card) = ((Fh ×ˢ U1).filter (fun p => p.2 ∈ p.1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp [Finset.mem_inter, and_comm]
    have rhs : U1.sum (hitB_of F B) = ((U1 ×ˢ Fh).filter (fun p => p.1 ∈ p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold hitB_of; congr 1; ext a; simp only [Fh, Fhit_of, Finset.mem_filter]; tauto
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        obtain ⟨hpP, hmem⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩)
      (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => by
        obtain ⟨hqP, hmem⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩, rfl⟩)
  exact h1.trans (le_of_eq h2)

/-- Pair-counting bound: any family `S ⊆ F_hit` disjoint from `Y_skip ⊆ U` satisfies
`2 * |S| ≤ m * (m - 1)` where `m = |(U \ D0) \ Y_skip|`. -/
private lemma two_mul_card_Fhit_disj_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) := by
  intro F Urem
  let S := (Fhit_of F B).filter (fun a => Disjoint a Y_skip)
  -- Each block a ∈ S has at least 2 distinct elements in Urem, hence at least 2 ordered pairs in Urem × Urem off-diagonal,
  -- and by hlin these ordered pairs are pairwise disjoint across a ∈ S!
  let pairs (a : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    ((a ∩ Urem) ×ˢ (a ∩ Urem)).filter (fun p => p.1 ≠ p.2)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun p hpa hpc => ?_
    obtain ⟨hpaP, hpne⟩ := Finset.mem_filter.mp hpa
    obtain ⟨hpcP, _⟩ := Finset.mem_filter.mp hpc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hpne
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).2).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).2).1)
  have hsub : S.biUnion pairs ⊆ (Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpP, hpne⟩ := Finset.mem_filter.mp hpa
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hpP).1).2,
       (Finset.mem_inter.mp (Finset.mem_product.mp hpP).2).2⟩, hpne⟩
  have hcard_off : ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card = Urem.card * (Urem.card - 1) := by
    have hdiag : ((Urem ×ˢ Urem).filter (fun p => p.1 = p.2)).card = Urem.card := by
      have himg : Urem.image (fun x => (x, x)) = (Urem ×ˢ Urem).filter (fun p => p.1 = p.2) := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hpart := Finset.card_filter_add_card_filter_not (s := Urem ×ˢ Urem) (fun p => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hpart
    cases h : Urem.card with
    | zero => rw [h] at hpart; simp at hpart ⊢; omega
    | succ k => rw [h] at hpart; simp [Nat.mul_succ, Nat.succ_mul] at hpart ⊢; omega
  have hge2 : ∀ a ∈ S, 2 ≤ (pairs a).card := by
    intro a ha
    obtain ⟨haFh, hadisj⟩ := Finset.mem_filter.mp ha
    obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
    have hsubU : a ∩ U_of B ⊆ a ∩ Urem := by
      intro y hy
      obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩,
        fun hyS => Finset.disjoint_left.mp hadisj hya hyS⟩⟩
      have h0 := (Finset.mem_filter.mp hyD).2
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ Urem).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsubU)
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ Urem).card)
    have hp2 : ({(y₁, y₂), (y₂, y₁)} : Finset (Fin n × Fin n)) ⊆ pairs a := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₂, hy₁⟩, hne.symm⟩
    have hc := Finset.card_le_card hp2
    rw [Finset.card_pair (fun h => hne (Prod.mk.inj h).1)] at hc
    exact hc
  calc 2 * S.card = S.sum (fun _ => 2) := by simp [mul_comm]
    _ ≤ S.sum (fun a => (pairs a).card) := Finset.sum_le_sum hge2
    _ = (S.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card := Finset.card_le_card hsub
    _ = Urem.card * (Urem.card - 1) := hcard_off

/-- Corollary: `|F_hit| ≤ |Urem| * (|Urem| - 1) / 2 + ∑_{y ∈ Y_skip} hitB y`. -/
private lemma card_Fhit_le_rem_pairs_add_skip {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    (Fhit_of F B).card ≤ Urem.card * (Urem.card - 1) / 2 + Y_skip.sum (hitB_of F B) := by
  intro F Urem
  have h1 : 2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) :=
    two_mul_card_Fhit_disj_le (B := B) hlin Y_skip
  have hpart := Finset.card_filter_add_card_filter_not (s := Fhit_of F B) (fun a => Disjoint a Y_skip)
  have hhit : ((Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip)).card ≤ Y_skip.sum (hitB_of F B) := by
    have hsub : (Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip) ⊆
        Y_skip.biUnion (fun y => F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) := by
      intro a ha
      obtain ⟨haFh, hnd⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
      obtain ⟨y, hya, hyS⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  omega

/-- Every `y ∈ U \ D0` satisfies `hitB y ≤ |U \ D0| - 1`. -/
private lemma hitB_le_U_sdiff_D0_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B \ D0_of (LU_of L B) B) :
    hitB_of (LU_of L B) B y ≤ (U_of B \ D0_of (LU_of L B) B).card - 1 := by
  let F := LU_of L B
  let U1 := U_of B \ D0_of F B
  let S := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U1).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2.1
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2.1)
  have hge1 : ∀ a ∈ S, 1 ≤ ((a ∩ U1).erase y).card := by
    intro a ha
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
      intro w hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_inter.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨hwU, fun hwD => ?_⟩⟩
      have h0 := (Finset.mem_filter.mp hwD).2
      have hpos : 0 < hitB_of F B w := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hwa, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ U1).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
    have her : ((a ∩ U1).erase y).card = (a ∩ U1).card - 1 := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hy⟩)
    omega
  have hsubU : S.biUnion (fun a => (a ∩ U1).erase y) ⊆ U1.erase y := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwy, hwi⟩ := Finset.mem_erase.mp hwa
    exact Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hwi).2⟩
  calc hitB_of F B y = S.sum (fun _ => 1) := by simp [hitB_of, S]
    _ ≤ S.sum (fun a => ((a ∩ U1).erase y).card) := Finset.sum_le_sum hge1
    _ = (S.biUnion (fun a => (a ∩ U1).erase y)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U1.erase y).card := Finset.card_le_card hsubU
    _ = U1.card - 1 := Finset.card_erase_of_mem hy

/-- Assembly bridge: given pairwise-disjoint `M ⊆ LU` disjoint from `B`, proper `d` on `LU \ M`,
and proper `cG` on `crossG` avoiding `d(R(x)) ∪ d(R(y))`, produces a proper `n`-coloring of `L`. -/
private theorem extend_from_coloring {n : ℕ} (hn : 1 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (M : Finset (Finset (Fin n))) (hMF : M ⊆ LU_of L B)
    (hMd : ∀ a ∈ M, Disjoint a B)
    (hMM : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → Disjoint a c)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B \ M, ∀ c ∈ LU_of L B \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (cG : Fin n × Fin n → Fin (n - 1))
    (hcGlist : ∀ e ∈ crossG L B,
      cG e ∉ ((LU_of L B \ M).filter (fun a => e.1 ∈ a)).image d ∪
             ((LU_of L B \ M).filter (fun a => e.2 ∈ a)).image d)
    (hcG : ∀ e ∈ crossG L B, ∀ f ∈ crossG L B, e ≠ f → adjacent e f → cG e ≠ cG f) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  let U := U_of B
  let F := LU_of L B
  let G := crossG L B
  have hxy : ∀ {x y : Fin n}, x ∈ B → y ∈ U → x ≠ y := fun hx hy h => mem_U_iff.mp hy (h ▸ hx)
  have hpairF : ∀ x ∈ B, ∀ y ∈ U, pairOf (x, y) ∉ F := by
    intro x hx y hy h
    have h2 : 2 ≤ (pairOf (x, y) ∩ U).card := (Finset.mem_filter.mp h).2
    have hsub : pairOf (x, y) ∩ U ⊆ {y} := by
      intro w hw
      obtain ⟨hwp, hwU⟩ := Finset.mem_inter.mp hw
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact (mem_U_iff.mp hwU hx).elim
      · exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hpairB : ∀ e ∈ G, pairOf e ≠ B := by
    intro e he h
    have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact mem_U_iff.mp hyU (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2))
  have hpairInj : ∀ e ∈ G, ∀ f ∈ G, pairOf e = pairOf f → e = f := by
    intro e he f hf h
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hf' := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have h₁ : e.1 ∈ pairOf f := h ▸ Finset.mem_insert_self _ _
    have h₂ : e.2 ∈ pairOf f := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2)) (h₂.resolve_left (hxy hf'.1 he'.2).symm)
  have hclass : ∀ a ∈ L, a ≠ B → a ∉ F → ∃ e ∈ G, a = pairOf e := by
    intro a ha hab haF
    have hcB := hlin a ha B hB hab
    have hcU : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact haF (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by change 2 ≤ (a ∩ U).card; omega⟩)
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have hs := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (a ∩ B).card = 1 by omega)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (a ∩ U).card = 1 by omega)
    have hxB := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hyU := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hxa := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
    have hya := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
    have hPair : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := by
        intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxa; exact hya
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [pairOf, Finset.card_pair (hxy hxB hyU)]; omega)).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, hPair ▸ ha⟩, hPair⟩
  let zero : Fin n := ⟨0, hn⟩
  let lift (a : Fin (n - 1)) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  have hLift : Function.Injective lift := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; change a.val + 1 = b.val + 1 at hv; omega)
  have hLiftZero : ∀ a, lift a ≠ zero := fun a h => by
    have hv := congrArg Fin.val h; change a.val + 1 = 0 at hv; omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a = B ∨ a ∈ M then zero
    else if a ∈ F then lift (d a)
    else if h : ∃ e ∈ G, a = pairOf e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a, a = B ∨ a ∈ M → color a = zero := fun a h => by simp [color, h]
  have hcolorF : ∀ a ∈ F \ M, color a = lift (d a) := by
    intro a ha
    obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp ha
    have haB : a ≠ B := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
    simp [color, haB, haM, haF]
  have hcolorG : ∀ e ∈ G, color (pairOf e) = lift (cG e) := by
    intro e he
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hnF := hpairF e.1 he'.1 e.2 he'.2
    have hn0 : ¬ (pairOf e = B ∨ pairOf e ∈ M) := fun h => h.elim (hpairB e he) (fun h => hnF (hMF h))
    have hex : ∃ f ∈ G, pairOf e = pairOf f := ⟨e, he, rfl⟩
    have hh := hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0, if_neg hnF, dif_pos hex, ← hh]
  have hkind : ∀ a ∈ L, (a = B ∨ a ∈ M) ∨ a ∈ F \ M ∨ ∃ e ∈ G, a = pairOf e := by
    intro a ha
    by_cases h : a = B ∨ a ∈ M
    · exact Or.inl h
    · by_cases hf : a ∈ F
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hf, fun hm => h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb => h (Or.inl hb)) hf))
  have hmix : ∀ a ∈ F \ M, ∀ e ∈ G, (a ∩ pairOf e).Nonempty → color a ≠ color (pairOf e) := by
    intro a ha e he hmeet h
    rw [hcolorF a ha, hcolorG e he] at h
    have hh := hLift h
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hwa, hwe⟩ := Finset.mem_inter.mp hw
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwe
    have hu' : d a ∈ ((F \ M).filter (fun c => e.1 ∈ c)).image d ∪
        ((F \ M).filter (fun c => e.2 ∈ c)).image d := by
      rcases hwe with hwe | hwe
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
    exact hcGlist e he (hh ▸ hu')
  refine ⟨fun a => color a.1, ?_⟩
  intro a c hac hmeet hcol
  have hne : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  change color a.1 = color c.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e, he, hae⟩ <;>
    rcases hkind c.1 c.2 with hc | hc | ⟨f, hf, hcf⟩
  · have hdisj : Disjoint a.1 c.1 := by
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hne (ha.trans hc.symm)).elim
      · exact ha.symm ▸ (hMd c.1 hc).symm
      · exact hc.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha c.1 hc hne
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha, hcolorF _ hc] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha, hcf, hcolorG _ hf] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · rw [hcolorF _ ha, hcolorF _ hc] at hcol; exact hd _ ha _ hc hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hcf ▸ hmeet) (hcf ▸ hcol)
  · rw [hae, hcolorG _ he, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · exact hmix _ hc e he (by rw [Finset.inter_comm, ← hae]; exact hmeet) (by rw [← hae]; exact hcol.symm)
  · rw [hae, hcf, hcolorG _ he, hcolorG _ hf] at hcol
    have hpne : e ≠ f := fun h => hne (hae.trans ((congrArg pairOf h).trans hcf.symm))
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    rw [hae] at hw₁; rw [hcf] at hw₂
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have h₁ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have h₂ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have hadj : adjacent e f := by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)

end E19PairwiseBCollision


/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`, `kernel₂`, `color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀ ∪ B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/

open Finset
open scoped Classical

namespace E19H2R1H1


/-- Greedy coloring of a list of extra blocks `es` extending a proper coloring `d₀` of `F₀`,
provided each `e ∈ es` intersects strictly fewer than `n - 1` other blocks in `F₀ ∪ es.toFinset`. -/
private lemma greedy_color_extra_blocks {n : ℕ}
    (F₀ : Finset (Finset (Fin n))) (d₀ : Finset (Fin n) → Fin (n - 1))
    (hd₀ : ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₀ a ≠ d₀ c)
    (es : List (Finset (Fin n))) (hnd : es.Nodup) (hdisj : ∀ e ∈ es, e ∉ F₀)
    (hdeg : ∀ e ∈ es, (((F₀ ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F₀, d a = d₀ a) ∧
      (∀ a ∈ F₀ ∪ es.toFinset, ∀ c ∈ F₀ ∪ es.toFinset, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) := by
  classical
  induction es with
  | nil =>
    exact ⟨d₀, fun _ _ => rfl, by simpa using hd₀⟩
  | cons e rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have he_not_r : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hdisj_r : ∀ a ∈ rest, a ∉ F₀ := fun a ha => hdisj a (List.mem_cons_of_mem e ha)
    have hsub_tot : F₀ ∪ rest.toFinset ⊆ F₀ ∪ (e :: rest).toFinset :=
      Finset.union_subset_union_right (fun a ha => List.mem_toFinset.mpr
        (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hdeg_r : ∀ a ∈ rest,
        (((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty)).card < n - 1 := by
      intro a ha
      have h1 := hdeg a (List.mem_cons_of_mem e ha)
      have hsub : ((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) ⊆
          ((F₀ ∪ (e :: rest).toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) :=
        Finset.filter_subset_filter _ (Finset.erase_subset_erase a hsub_tot)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) h1
    obtain ⟨d, hd_F0, hd_prop⟩ := ih hnd_r hdisj_r hdeg_r
    let neigh := (F₀ ∪ rest.toFinset).filter (fun a => (a ∩ e).Nonempty)
    have hneigh_sub : neigh ⊆ ((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty) := by
      intro a ha
      obtain ⟨haU, hmeet⟩ := Finset.mem_filter.mp ha
      have hae : a ≠ e := fun h => by
        rw [h] at haU
        rcases Finset.mem_union.mp haU with h1 | h2
        · exact hdisj e List.mem_cons_self h1
        · exact he_not_r (List.mem_toFinset.mp h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae, hsub_tot haU⟩, hmeet⟩
    have hforb_lt : (neigh.image d).card < (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc (neigh.image d).card ≤ neigh.card := Finset.card_image_le
        _ ≤ (((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card :=
            Finset.card_le_card hneigh_sub
        _ < n - 1 := hdeg e List.mem_cons_self
    obtain ⟨col, hcol_mem⟩ := Finset.card_pos.mp (by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neigh.image d))
      omega : 0 < ((Finset.univ : Finset (Fin (n - 1))) \ neigh.image d).card)
    have hcol_not : col ∉ neigh.image d := (Finset.mem_sdiff.mp hcol_mem).2
    let d' (a : Finset (Fin n)) : Fin (n - 1) := if a = e then col else d a
    have he_not_F0 : e ∉ F₀ := hdisj e List.mem_cons_self
    refine ⟨d', ?_, ?_⟩
    · intro a ha
      have hae : a ≠ e := fun h => he_not_F0 (h ▸ ha)
      dsimp only [d']; rw [if_neg hae]; exact hd_F0 a ha
    · intro a ha c hc hne hmeet
      have hunion_eq : F₀ ∪ (e :: rest).toFinset = insert e (F₀ ∪ rest.toFinset) := by
        ext z; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        tauto
      rw [hunion_eq] at ha hc
      rcases Finset.mem_insert.mp ha with rfl | har <;>
      rcases Finset.mem_insert.mp hc with rfl | hcr
      · exact (hne rfl).elim
      · have hce : c ≠ a := hne.symm
        dsimp only [d']; rw [if_pos rfl, if_neg hce]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨hcr, by rwa [Finset.inter_comm]⟩, h.symm⟩)
      · have hae : a ≠ c := hne
        dsimp only [d']; rw [if_neg hae, if_pos rfl]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨har, hmeet⟩, h⟩)
      · have hae : a ≠ e := fun h => by
          rw [h] at har
          rcases Finset.mem_union.mp har with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        have hce : c ≠ e := fun h => by
          rw [h] at hcr
          rcases Finset.mem_union.mp hcr with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        dsimp only [d']; rw [if_neg hae, if_neg hce]
        exact hd_prop a har c hcr hne hmeet


end E19H2R1H1

namespace E19H3PeelV4
open Finset
open scoped Classical
/-- Direct greedy `(n - 1)`-coloring of any `(n - 2)`-degenerate `LU(b)` (no Chang-Lawler needed!). -/
private theorem color_LU_of_degenerate {n : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (hdeg : ∀ S ⊆ F, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter (fun c => (a ∩ c).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      ∀ a ∈ F, ∀ c ∈ F, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
  classical
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  have aux : ∀ m : ℕ, ∀ S ⊆ F, S.card ≤ m →
      ∃ d : Finset (Fin n) → Fin (n - 1),
        ∀ a ∈ S, ∀ c ∈ S, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
    intro m
    induction m with
    | zero =>
      intro S _ hle
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => z0, by simp [hSe]⟩
    | succ m ih =>
      intro S hSF hle
      by_cases hSe : S = ∅
      · exact ⟨fun _ => z0, by simp [hSe]⟩
      obtain ⟨a, haS, hadeg⟩ := hdeg S hSF (Finset.nonempty_iff_ne_empty.mpr hSe)
      have her_card : (S.erase a).card ≤ m := by
        have := Finset.card_erase_add_one haS; omega
      obtain ⟨d, hd⟩ := ih (S.erase a) ((Finset.erase_subset a S).trans hSF) her_card
      let neigh := (S.erase a).filter (fun c => (a ∩ c).Nonempty)
      let used := neigh.image d
      have hused_lt : used.card < n - 1 := Finset.card_image_le.trans_lt hadeg
      have hpos : 0 < (Finset.univ \ used).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
        rw [Finset.card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := Finset.card_pos.mp hpos
      have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      let d' (x : Finset (Fin n)) : Fin (n - 1) := if x = a then col else d x
      refine ⟨d', fun x hx y hy hne hmeet heq => ?_⟩
      dsimp only [d'] at heq
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hne (hxa.trans hya.symm)
      · rw [if_pos hxa, if_neg hya] at heq
        exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hya, hy⟩, hxa ▸ hmeet⟩, heq.symm⟩)
      · rw [if_neg hxa, if_pos hya] at heq
        exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, by rw [Finset.inter_comm]; exact hya ▸ hmeet⟩, heq⟩)
      · rw [if_neg hxa, if_neg hya] at heq
        exact hd x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hne hmeet heq
  exact aux F.card F Subset.rfl le_rfl


end E19H3PeelV4


/- Target B Wave 5 Engine (`H3_PeelEngineV5`):
1. `color_LU_chang_lawler_plus`: Strengthened Chang-Lawler++ edge-coloring of `LU(b)` using
   1-step recoloring on `A3 \ (A1 ∪ A2)` (`e_z` through `x ∈ a ∩ b` and `z ∈ S1 ∩ S2`),
   eliminating 100% of `D_b = 6` (`n = 24`) and `D_b = 7` (`n = 28, 30`) from the `n ≤ q_CL` corner!
2. `multi_shared_color_extension_v5`: Generalized multi-shared-color extension (`M = ∅`) allowing
   arbitrary `S_sh ⊆ F0 × C0` with `qCL_plus |U0| (Db - 1) + |S_sh| ≤ n - 1`, distinct blocks `p.1`,
   and per-`y` injective `w_map p ∈ U0 \ p.1`, boosting `|L(x, y)|` by `s(x, y) = |{p ∈ S_sh : x ∈ p.1 ∧ p.2 = y}|`.
3. `close_galvin_rank_multi_shared` & `close_galvin_rank_degenerate`: Universal Galvin kernel rank
   extension on `G = crossG L b` subsuming all multi-stage König-Galvin splits, Exact-Row V3,
   Shared-Color V4, `rG(x) > m`, `|C0| > m`, and multi-color sharing (`s(x, y) ≥ 2`). -/

open Finset
open scoped Classical

namespace E19H3PeelV5

open E19PairwiseBCollision E19H2R1H1 E19H3PeelV4

/-- Venn inequality for 3 subsets covering `Fin q` with surplus `s = |A3 ∩ (A1 ∪ A2)|`. -/
private lemma venn_three_cover_surplus {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q + (A3 ∩ (A1 ∪ A2)).card ≤ A1.card + A2.card + 2 * A3.card +
      (A1 \ (A2 ∪ A3)).card + (A2 \ (A1 ∪ A3)).card := by
  have hsum : ∑ c : Fin q, (2 + (if c ∈ A3 ∩ (A1 ∪ A2) then 1 else 0)) ≤
      ∑ c : Fin q, ((if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        2 * (if c ∈ A3 then 1 else 0) +
        (if c ∈ A1 \ (A2 ∪ A3) then 1 else 0) +
        (if c ∈ A2 \ (A1 ∪ A3) then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  have h0 : (Finset.univ.filter (· ∈ A3 ∩ (A1 ∪ A2))).card = (A3 ∩ (A1 ∪ A2)).card := by congr 1; ext x; simp
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  have h4 : (Finset.univ.filter (· ∈ A1 \ (A2 ∪ A3))).card = (A1 \ (A2 ∪ A3)).card := by congr 1; ext x; simp
  have h5 : (Finset.univ.filter (· ∈ A2 \ (A1 ∪ A3))).card = (A2 \ (A1 ∪ A3)).card := by congr 1; ext x; simp
  rw [h0, h1, h2, h3, h4, h5] at hsum
  omega

/-- Venn inequality for Case 2 with surplus `s = |A3 ∩ (A1 ∪ A2)|`. -/
private lemma venn_missing_union_surplus {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q + (A3 ∩ (A1 ∪ A2)).card ≤
      ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card + A1.card + A2.card + A3.card := by
  have hsum : ∑ c : Fin q, (2 + (if c ∈ A3 ∩ (A1 ∪ A2) then 1 else 0)) ≤
      ∑ c : Fin q, ((if c ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2) then 1 else 0) +
        (if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) + (if c ∈ A3 then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
  have hs : (Finset.univ.filter (· ∈ A3 ∩ (A1 ∪ A2))).card = (A3 ∩ (A1 ∪ A2)).card := by congr 1; ext x; simp
  have h0 : (Finset.univ.filter (· ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2))).card =
      ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card := by congr 1; ext x; simp
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  rw [hs, h0, h1, h2, h3] at hsum
  omega

set_option maxHeartbeats 1600000 in
/-- **Chang-Lawler++ (`color_LU_chang_lawler_plus`)**:
Strengthens `color_LU_chang_lawler` by also permitting 1-step recoloring of any `e_z ∈ S` through
`x ∈ a ∩ b` and `z ∈ S1 ∩ S2` with `c e_z ∈ A3 \ (A1 ∪ A2)`. -/
private theorem color_LU_chang_lawler_plus {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (_hu3 : 3 ≤ (Finset.univ \ b).card)
    (hq_big : 3 * (((Finset.univ \ b).card - 3) / 2) +
      min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q)
    (hq_A0 : 3 * (Finset.univ \ b).card - 6 +
      2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q)
    (hq_A1 : 7 * (Finset.univ \ b).card - 13 +
      3 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q)
    (hq_B1 : 3 * (Finset.univ \ b).card - 6 +
      2 * min db (((Finset.univ \ b).card - 2) / 2) +
      min db (((Finset.univ \ b).card - 3) / 2) < 2 * q)
    (hq_B2 : 5 * (Finset.univ \ b).card - 8 +
      3 * min db (((Finset.univ \ b).card - 2) / 2) < 3 * q) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  let LU3 := (L.erase b).filter (fun e => 3 ≤ (e ∩ U).card)
  let LU2 := (L.erase b).filter (fun e => (e ∩ U).card = 2)
  have hLU_eq : LU = LU3 ∪ LU2 := by
    ext e
    simp only [LU, LU3, LU2, Finset.mem_union, Finset.mem_filter]
    by_cases h : e ∈ L.erase b
    · simp only [h, true_and]; omega
    · simp only [h, false_and, or_self]
  have hdisj32 : Disjoint LU3 LU2 := Finset.disjoint_left.mpr fun e h3 h2 => by
    have := (Finset.mem_filter.mp h3).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Helper: number of blocks in S ⊆ LU containing z ∈ U
  have hdeg_z : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 1 := by
    intro S hS z hz
    have hcard_er : (U.erase z).card = U.card - 1 := Finset.card_erase_of_mem hz
    rw [← hcard_er]
    have hdiv := E19ChangLawler.card_le_div_of_pairwiseDisjoint_subset
      (S := S.filter (fun e => z ∈ e)) (T := U.erase z) (f := fun e => (e ∩ U).erase z) (k := 1)
      (by omega)
      (fun e he => by
        have heLU := hS (Finset.mem_filter.mp he).1
        have hze := (Finset.mem_filter.mp he).2
        have h2 := (Finset.mem_filter.mp heLU).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega)
      (fun e _ w hw => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
        (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
      (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega)
    simpa only [Nat.div_one] using hdiv
  -- Helper: if S contains a block e_z with z ∈ e_z and 3 ≤ |e_z ∩ U|, then deg_S(z) ≤ U.card - 2
  have hdeg_z_big : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      ∀ ez ∈ S, z ∈ ez → 3 ≤ (ez ∩ U).card →
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 2 := by
    intro S hS z hz ez hez hzez hez3
    let Sz := S.filter (fun e => z ∈ e)
    have hezSz : ez ∈ Sz := Finset.mem_filter.mpr ⟨hez, hzez⟩
    have hpw : (Sz : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase z) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega
    have hsubU : Sz.biUnion (fun e => (e ∩ U).erase z) ⊆ U.erase z := by
      intro w hw
      obtain ⟨e, _, hw'⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw').1,
        (Finset.mem_inter.mp (Finset.mem_erase.mp hw').2).2⟩
    have hsum : Sz.card + 1 ≤ ∑ e ∈ Sz, ((e ∩ U).erase z).card := by
      rw [← Finset.add_sum_erase _ _ hezSz]
      have h1 : 2 ≤ ((ez ∩ U).erase z).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hzez, hz⟩)]; omega
      have h2 : (Sz.erase ez).card ≤ ∑ e ∈ Sz.erase ez, ((e ∩ U).erase z).card := by
        calc (Sz.erase ez).card = ∑ _e ∈ Sz.erase ez, 1 := by simp
          _ ≤ ∑ e ∈ Sz.erase ez, ((e ∩ U).erase z).card := Finset.sum_le_sum fun e he => by
            have heSz := (Finset.mem_erase.mp he).2
            have heLU := hS (Finset.mem_filter.mp heSz).1
            have hze := (Finset.mem_filter.mp heSz).2
            have hge2 := (Finset.mem_filter.mp heLU).2
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega
      have her := Finset.card_erase_add_one hezSz
      omega
    have hbi := (Finset.card_biUnion hpw).symm.trans_le (Finset.card_le_card hsubU)
    rw [Finset.card_erase_of_mem hz] at hbi
    change Sz.card ≤ U.card - 2
    omega
  -- Helper: number of blocks in S ⊆ LU containing x ∈ a ∩ b (where a ∉ S, |a ∩ U| = 2)
  have hdeg_x_erase : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU →
      ∀ a ∈ LU, ∀ x ∈ a ∩ b, a ∉ S →
      (S.filter (fun e => x ∈ e)).card ≤ min db ((U.card - 2) / 2) := by
    intro S hS a haLU x hxab ha_nS
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    refine le_min ?_ ?_
    · have hsub : S.filter (fun e => x ∈ e) ⊆ (LU.filter (fun e => x ∈ e)).erase a := by
        intro e he
        obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp he
        exact Finset.mem_erase.mpr ⟨fun h => ha_nS (h ▸ heS), Finset.mem_filter.mpr ⟨hS heS, hxe⟩⟩
      have ha_in : a ∈ LU.filter (fun e => x ∈ e) := Finset.mem_filter.mpr ⟨haLU, hxa⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one ha_in
      have h3 := hdb x hxb
      change (LU.filter (fun e => x ∈ e)).card ≤ db + 1 at h3
      omega
    · have hUdiff : (U \ a).card ≤ U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      have h1 := E19ChangLawler.card_le_div_of_pairwiseDisjoint_subset
        (S := S.filter (fun e => x ∈ e)) (T := U \ a) (f := fun e => e ∩ U) (k := 2) (by omega)
        (fun e he => (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).2)
        (fun e he w hw => by
          obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw
          refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
          have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).1).2
          have hea : e ≠ a := fun h => ha_nS (h ▸ (Finset.mem_filter.mp he).1)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hxa⟩
          have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e heL a haL hea; omega)
        (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hne; omega)
      exact h1.trans (Nat.div_le_div_right hUdiff)
  -- Helper: weighted degree at y ∈ a ∩ U (where |a ∩ U| = 2) inside S = LU3 ∪ F
  have hdeg_y_weighted : ∀ (F : Finset (Finset (Fin n))), F ⊆ LU2 →
      ∀ a ∈ LU2, a ∉ F → ∀ y ∈ a ∩ U,
      ((LU3 ∪ F).filter (fun e => y ∈ e)).card + (LU3.filter (fun e => y ∈ e)).card ≤ U.card - 2 := by
    intro F hF a haLU2 ha_nF y hy
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
    have haU : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hya : y ∈ a := (Finset.mem_inter.mp hy).1
    let S := (LU3 ∪ F).filter (fun e => y ∈ e)
    let S3 := LU3.filter (fun e => y ∈ e)
    let S2 := F.filter (fun e => y ∈ e)
    have hSunion : S = S3 ∪ S2 := by
      ext e; simp only [S, S3, S2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h, h2⟩),
             fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
    have hSdisj : Disjoint S3 S2 := Finset.disjoint_left.mpr fun e h1 h2 =>
      Finset.disjoint_left.mp hdisj32 (Finset.mem_filter.mp h1).1 (hF (Finset.mem_filter.mp h2).1)
    have hScard : S.card = S3.card + S2.card := by rw [hSunion, Finset.card_union_of_disjoint hSdisj]
    have hUdiff : (U \ a).card = U.card - 2 := by
      have : U \ a = U \ (a ∩ U) := by ext w; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU]
    have hSL : S ⊆ L := fun e he => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hF h)).1).2
    have ha_nS : a ∉ S := fun haS => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp haS).1 with h | h
      · exact Finset.disjoint_left.mp hdisj32 h haLU2
      · exact ha_nF h
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ (hSL h₁) e₂ (hSL h₂) hne; omega
    have hsubU : S.biUnion (fun e => (e ∩ U).erase y) ⊆ U \ a := by
      intro w hw
      obtain ⟨e, heS, hw'⟩ := Finset.mem_biUnion.mp hw
      have hwy : w ≠ y := (Finset.mem_erase.mp hw').1
      obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw').2
      refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
      have hea : e ≠ a := fun h => ha_nS (h ▸ heS)
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e ∩ a := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heS).2, hya⟩
      have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e (hSL heS) a haL hea; omega
    have hsum_le : 2 * S3.card + S2.card ≤ (U \ a).card := by
      calc 2 * S3.card + S2.card
          = ∑ _e ∈ S3, 2 + ∑ _e ∈ S2, 1 := by simp [mul_comm]
        _ ≤ ∑ e ∈ S3, ((e ∩ U).erase y).card + ∑ e ∈ S2, ((e ∩ U).erase y).card := by
            apply Nat.add_le_add
            · refine Finset.sum_le_sum fun e he => ?_
              have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
            · refine Finset.sum_le_sum fun e he => ?_
              have h2 := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp he).1)).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
        _ = ∑ e ∈ S, ((e ∩ U).erase y).card := by rw [hSunion, Finset.sum_union hSdisj]
        _ = (S.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U \ a).card := Finset.card_le_card hsubU
    change S.card + S3.card ≤ U.card - 2
    omega
  -- Inductive coloring of LU3 ∪ F for all F ⊆ LU2
  have hex_F : ∀ F : Finset (Finset (Fin n)), F ⊆ LU2 →
      ∃ c : Finset (Fin n) → Fin q,
        ∀ e₁ ∈ LU3 ∪ F, ∀ e₂ ∈ LU3 ∪ F, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨c, hc⟩ := E19ChangLawler.color_LU_ge3 L b hb hlin hdb hq_big
      refine ⟨c, fun e₁ h₁ e₂ h₂ => ?_⟩
      rw [Finset.union_empty] at h₁ h₂
      exact hc e₁ h₁ e₂ h₂
    | @insert a F ha_nF ih =>
      intro hsub
      have haLU2 : a ∈ LU2 := hsub (Finset.mem_insert_self a F)
      have hFsub : F ⊆ LU2 := (Finset.subset_insert a F).trans hsub
      obtain ⟨c, hc⟩ := ih hFsub
      let S := LU3 ∪ F
      have hS_LU : S ⊆ LU := fun e he => by
        rw [hLU_eq]; rcases Finset.mem_union.mp he with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hFsub h)
      have haLU : a ∈ LU := hLU_eq ▸ Finset.mem_union_right _ haLU2
      have ha_nS : a ∉ S := fun haS => by
        rcases Finset.mem_union.mp haS with h | h
        · exact Finset.disjoint_left.mp hdisj32 h haLU2
        · exact ha_nF h
      have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
      have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).1
      have haU_card : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
      -- Try direct free color for a
      by_cases hfree : ∃ γ : Fin q, ∀ e ∈ S, (a ∩ e).Nonempty → c e ≠ γ
      · obtain ⟨γ, hγ⟩ := hfree
        refine ⟨fun e => if e = a then γ else c e, fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₁ ⊢
          rcases h₁ with h | rfl | h; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        have h2' : e₂ = a ∨ e₂ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₂ ⊢
          rcases h₂ with h | rfl | h; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        rcases h1' with rfl | h1S <;> rcases h2' with rfl | h2S
        · exact (hne rfl).elim
        · simp only [↓reduceIte, show e₂ ≠ e₁ from hne.symm]
          exact fun h => hγ e₂ h2S hmeet h.symm
        · simp only [show e₁ ≠ e₂ from hne, ↓reduceIte]
          exact fun h => hγ e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1 : e₁ ≠ a := fun h => ha_nS (h ▸ h1S)
          have hne2 : e₂ ≠ a := fun h => ha_nS (h ▸ h2S)
          simp only [hne1, hne2, ↓reduceIte]
          exact hc e₁ h1S e₂ h2S hne hmeet
      -- Try 1-step recoloring of ANY f ∈ S meeting a (including f ∈ LU3!)
      by_cases hrec : ∃ f ∈ S, ∃ δ : Fin q,
          (∀ e ∈ S.erase f, (f ∩ e).Nonempty → c e ≠ δ) ∧
          (∀ e ∈ S.erase f, (a ∩ e).Nonempty → c e ≠ c f) ∧
          (δ ≠ c f)
      · obtain ⟨f, hfS, δ, hδ_free, hcf_free, hδne⟩ := hrec
        have hfa : f ≠ a := fun h => ha_nS (h ▸ hfS)
        let c' : Finset (Fin n) → Fin q := fun e =>
          if e = a then c f else if e = f then δ else c e
        refine ⟨c', fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ = f ∨ e₁ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₁ ⊢
          by_cases h : e₁ = f
          · exact Or.inr (Or.inl h)
          · rcases h₁ with h1 | rfl | h1
            · exact Or.inr (Or.inr ⟨h, Or.inl h1⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨h, Or.inr h1⟩)
        have h2' : e₂ = a ∨ e₂ = f ∨ e₂ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₂ ⊢
          by_cases h : e₂ = f
          · exact Or.inr (Or.inl h)
          · rcases h₂ with h2 | rfl | h2
            · exact Or.inr (Or.inr ⟨h, Or.inl h2⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨h, Or.inr h2⟩)
        rcases h1' with h1a | h1f | h1S <;> rcases h2' with h2a | h2f | h2S
        · exact (hne (h1a.trans h2a.symm)).elim
        · rw [h1a, h2f]; simp [c', hfa, hδne.symm]
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1a] at hmeet ⊢
          simp only [c', ↓reduceIte, hne2a, hne2f]
          exact fun h => hcf_free e₂ h2S hmeet h.symm
        · rw [h1f, h2a]; simp [c', hfa, hδne]
        · exact (hne (h1f.trans h2f.symm)).elim
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1f] at hmeet ⊢
          simp only [c', hfa, ↓reduceIte, hne2a, hne2f]
          exact fun h => hδ_free e₂ h2S hmeet h.symm
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2a] at hmeet ⊢
          simp only [c', hne1a, hne1f, ↓reduceIte]
          exact fun h => hcf_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2f] at hmeet ⊢
          simp only [c', hne1a, hne1f, hfa, ↓reduceIte]
          exact fun h => hδ_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          simp only [c', hne1a, hne1f, hne2a, hne2f, ↓reduceIte]
          exact hc e₁ (Finset.mem_erase.mp h1S).2 e₂ (Finset.mem_erase.mp h2S).2 hne hmeet
      -- Contradiction from ¬hfree and ¬hrec!
      exfalso
      obtain ⟨y1, y2, hy12, haU_eq⟩ := Finset.card_eq_two.mp haU_card
      have hy1_aU : y1 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_self y1 {y2}
      have hy2_aU : y2 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
      have hy1a : y1 ∈ a := (Finset.mem_inter.mp hy1_aU).1
      have hy2a : y2 ∈ a := (Finset.mem_inter.mp hy2_aU).1
      have hy1U : y1 ∈ U := (Finset.mem_inter.mp hy1_aU).2
      have hy2U : y2 ∈ U := (Finset.mem_inter.mp hy2_aU).2
      let Used (v : Fin n) : Finset (Fin q) := (S.filter (fun e => v ∈ e)).image c
      let A1 : Finset (Fin q) := Used y1
      let A2 : Finset (Fin q) := Used y2
      let A3 : Finset (Fin q) := (S.filter (fun e => (a ∩ b ∩ e).Nonempty)).image c
      have hcov : A1 ∪ A2 ∪ A3 = Finset.univ := by
        ext γ
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hnot
        apply hfree
        refine ⟨γ, fun e heS hmeet hce => hnot ?_⟩
        obtain ⟨v, hv⟩ := hmeet
        obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
        by_cases hvb : v ∈ b
        · right
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩
        · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
          rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
          rcases hvU with rfl | rfl
          · left; left; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
          · left; right; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
      let g1 := (LU3.filter (fun e => y1 ∈ e)).card
      let g2 := (LU3.filter (fun e => y2 ∈ e)).card
      have hA1_le : A1.card + g1 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g1).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y1 hy1_aU)
      have hA2_le : A2.card + g2 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g2).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y2 hy2_aU)
      have hA3_le : A3.card ≤ min db ((U.card - 2) / 2) := by
        by_cases hab_ne : (a ∩ b).Nonempty
        · obtain ⟨x, hxab⟩ := hab_ne
          have hsub3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ S.filter (fun e => x ∈ e) := by
            intro e he
            obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
            obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
            have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
            exact Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩
          exact Finset.card_image_le.trans
            ((Finset.card_le_card hsub3).trans (hdeg_x_erase S hS_LU a haLU x hxab ha_nS))
        · have hemp3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ ⟨x, hx⟩; exact hab_ne ⟨x, (Finset.mem_inter.mp hx).1⟩
          change (Finset.image c (S.filter (fun e => (a ∩ b ∩ e).Nonempty))).card ≤ _
          rw [hemp3]; simp
      let C11 := A1 \ (A2 ∪ A3)
      let C12 := A2 \ (A1 ∪ A3)
      let S1 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y1 ∈ f ∧ z ∈ f ∧ c f ∈ C11)
      let S2 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y2 ∈ f ∧ z ∈ f ∧ c f ∈ C12)
      let W := S1 ∩ S2
      let A3_pure := A3 \ (A1 ∪ A2)
      have hA3_split : A3_pure.card + (A3 ∩ (A1 ∪ A2)).card = A3.card := by
        have h := Finset.card_sdiff_add_card_inter A3 (A1 ∪ A2)
        omega
      have hC11_le : C11.card ≤ S1.card + g1 := by
        have hC11_sub : C11 ⊆ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y1 ∈ e)).image c := by
          intro γ hγ
          have hγA1 : γ ∈ A1 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA1
          obtain ⟨heS, hy1e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy1e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy1_eU : y1 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy1e, hy1U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy1_eU]; omega : 0 < ((e ∩ U).erase y1).card)
            have hzy1 : z ≠ y1 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy1e, hy1a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS1 : z ∈ S1 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy1e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS1, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy1e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S1, (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C11.card
            ≤ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y1 ∈ e)).image c).card :=
              (Finset.card_le_card hC11_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S1, ((F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c).card) + g1 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S1, 1) + g1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S1.card + g1 := by simp
      have hC12_le : C12.card ≤ S2.card + g2 := by
        have hC12_sub : C12 ⊆ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y2 ∈ e)).image c := by
          intro γ hγ
          have hγA2 : γ ∈ A2 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA2
          obtain ⟨heS, hy2e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy2e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy2_eU : y2 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy2e, hy2U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy2_eU]; omega : 0 < ((e ∩ U).erase y2).card)
            have hzy2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy2e, hy2a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS2 : z ∈ S2 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy2e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy2e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S2, (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C12.card
            ≤ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y2 ∈ e)).image c).card :=
              (Finset.card_le_card hC12_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S2, ((F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c).card) + g2 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S2, 1) + g2 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S2.card + g2 := by simp
      have hUdiff : (U \ a).card = U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU_card]
      -- Helper for any z ∈ W = S1 ∩ S2: produces B1, B2 with M1 ⊆ Used z ∪ B1, M2 ⊆ Used z ∪ B2
      have hW_covers : ∀ z ∈ W, ∃ B1 B2 : Finset (Fin q),
          B1.card ≤ min db ((U.card - 2) / 2) ∧ B2.card ≤ min db ((U.card - 2) / 2) ∧
          Finset.univ \ A1 ⊆ Used z ∪ B1 ∧ Finset.univ \ A2 ⊆ Used z ∪ B2 := by
        intro z hzW
        have hz1 : z ∈ S1 := (Finset.mem_inter.mp hzW).1
        have hz2 : z ∈ S2 := (Finset.mem_inter.mp hzW).2
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
        have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2
        obtain ⟨f1, hf1F, hy1f1, hzf1, hcf1⟩ := (Finset.mem_filter.mp hz1).2
        obtain ⟨f2, hf2F, hy2f2, hzf2, hcf2⟩ := (Finset.mem_filter.mp hz2).2
        have hf1LU : f1 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf1F)
        have hf2LU : f2 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf2F)
        have hf1L : f1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).2
        have hf2L : f2 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).2
        have hf1b : f1 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).1
        have hf2b : f2 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).1
        have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
        have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
        have hf1U_eq : f1 ∩ U = {y1, z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy1f1, hy1U⟩
            · exact Finset.mem_inter.mpr ⟨hzf1, hzU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf1F)).2, Finset.card_pair hzy1.symm]
        have hf2U_eq : f2 ∩ U = {y2, z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy2f2, hy2U⟩
            · exact Finset.mem_inter.mpr ⟨hzf2, hzU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf2F)).2, Finset.card_pair hzy2.symm]
        have hcf1_free : ∀ e ∈ S.erase f1, (a ∩ e).Nonempty → c e ≠ c f1 := by
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact hc e heS f1 (Finset.mem_union_right _ hf1F) hef1
                ⟨y1, Finset.mem_inter.mpr ⟨hvy1 ▸ hve, hy1f1⟩⟩ hce
            · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy2 ▸ hve⟩, hce⟩))
        have hcf2_free : ∀ e ∈ S.erase f2, (a ∩ e).Nonempty → c e ≠ c f2 := by
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy1 ▸ hve⟩, hce⟩))
            · exact hc e heS f2 (Finset.mem_union_right _ hf2F) hef2
                ⟨y2, Finset.mem_inter.mpr ⟨hvy2 ▸ hve, hy2f2⟩⟩ hce
        let B1 : Finset (Fin q) := ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty)).image c
        let B2 : Finset (Fin q) := ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty)).image c
        refine ⟨B1, B2, ?_, ?_, ?_, ?_⟩
        · by_cases hne1 : (f1 ∩ b).Nonempty
          · obtain ⟨x', hx'⟩ := hne1
            have hsub1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f1).filter (fun e => x' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x'', hx''⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx''b, hx''e⟩ := Finset.mem_inter.mp hx''
              have hxx : x'' = x' := Finset.card_le_one.mp (hlin f1 hf1L b hb hf1b) x'' hx''b x' hx'
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx''e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub1).trans
              (hdeg_x_erase (S.erase f1) ((Finset.erase_subset _ _).trans hS_LU) f1 hf1LU x' hx'
                (Finset.notMem_erase f1 S)))
          · have hemp1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x', hx'⟩; exact hne1 ⟨x', (Finset.mem_inter.mp hx').1⟩
            change (Finset.image c ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp1]; simp
        · by_cases hne2 : (f2 ∩ b).Nonempty
          · obtain ⟨x'', hx''⟩ := hne2
            have hsub2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f2).filter (fun e => x'' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x0, hx0⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx0b, hx0e⟩ := Finset.mem_inter.mp hx0
              have hxx : x0 = x'' := Finset.card_le_one.mp (hlin f2 hf2L b hb hf2b) x0 hx0b x'' hx''
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx0e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub2).trans
              (hdeg_x_erase (S.erase f2) ((Finset.erase_subset _ _).trans hS_LU) f2 hf2LU x'' hx''
                (Finset.notMem_erase f2 S)))
          · have hemp2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x'', hx''⟩; exact hne2 ⟨x'', (Finset.mem_inter.mp hx'').1⟩
            change (Finset.image c ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp2]; simp
        · intro δ hδ
          have hδ_nA1 : δ ∉ A1 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f1 := fun h => hδ_nA1 (h ▸ (Finset.mem_sdiff.mp hcf1).1)
          by_contra hnot
          apply hrec
          refine ⟨f1, Finset.mem_union_right _ hf1F, δ, ?_, hcf1_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hvf1, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf1, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f1 ∩ U := Finset.mem_inter.mpr ⟨hvf1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf1U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA1 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
        · intro δ hδ
          have hδ_nA2 : δ ∉ A2 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f2 := fun h => hδ_nA2 (h ▸ (Finset.mem_sdiff.mp hcf2).1)
          by_contra hnot
          apply hrec
          refine ⟨f2, Finset.mem_union_right _ hf2F, δ, ?_, hcf2_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hvf2, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf2, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f2 ∩ U := Finset.mem_inter.mpr ⟨hvf2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf2U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA2 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
      -- Split: does some pure-A3 block ez ∈ S through a ∩ b hit some z ∈ W?
      by_cases hhitW : ∃ z ∈ W, ∃ ez ∈ S, (a ∩ b ∩ ez).Nonempty ∧ z ∈ ez ∧ c ez ∈ A3_pure
      · -- Case B: ∃ z ∈ W and ez ∈ S through x ∈ a ∩ b and z with c ez ∈ A3_pure!
        obtain ⟨z, hzW, ez, hezS, ⟨x, hx⟩, hzez, hcez_pure⟩ := hhitW
        have hxab : x ∈ a ∩ b := (Finset.mem_inter.mp hx).1
        have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
        have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
        have hxez : x ∈ ez := (Finset.mem_inter.mp hx).2
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hzW).1).1).1
        obtain ⟨B1, B2, hB1_le, hB2_le, hM1_sub, hM2_sub⟩ := hW_covers z hzW
        have hezLU : ez ∈ LU := hS_LU hezS
        have hezU_ge2 : 2 ≤ (ez ∩ U).card := (Finset.mem_filter.mp hezLU).2
        by_cases hez_big : 3 ≤ (ez ∩ U).card
        · -- Subcase B1: |ez ∩ U| ≥ 3 ⇒ |Used z| ≤ U.card - 2 AND |A3| ≤ min db ((U.card - 3) / 2)
          have hUz_le : (Used z).card ≤ U.card - 2 :=
            Finset.card_image_le.trans (hdeg_z_big S hS_LU z hzU ez hezS hzez hez_big)
          have hA3_tight : A3.card ≤ min db ((U.card - 3) / 2) := by
            refine le_min (hA3_le.trans (min_le_left _ _)) ?_
            let Sx := S.filter (fun e => x ∈ e)
            have hsub3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ Sx := by
              intro e he
              obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
              have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
              exact Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩
            have hezSx : ez ∈ Sx := Finset.mem_filter.mpr ⟨hezS, hxez⟩
            have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
              intro e₁ h₁ e₂ h₂ hne
              exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
                have hwx : w ≠ x := fun h =>
                  Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
                have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp h₁).1)).1).2
                have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp h₂).1)).1).2
                have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
                  intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
                have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
                have := hlin e₁ he1L e₂ he2L hne; omega
            have hsubUa : Sx.biUnion (fun e => e ∩ U) ⊆ U \ a := by
              intro w hw
              obtain ⟨e, heSx, hw'⟩ := Finset.mem_biUnion.mp hw
              obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw'
              refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
              have hwx : w ≠ x := fun h =>
                Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp heSx).1)).1).2
              have hea : e ≠ a := fun h => ha_nS (h ▸ (Finset.mem_filter.mp heSx).1)
              have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heSx).2, hxa⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
              have := hlin e heL a haL hea; omega
            have hsum : 2 * Sx.card + 1 ≤ ∑ e ∈ Sx, (e ∩ U).card := by
              rw [← Finset.add_sum_erase _ _ hezSx]
              have hrest : 2 * (Sx.erase ez).card ≤ ∑ e ∈ Sx.erase ez, (e ∩ U).card := by
                calc 2 * (Sx.erase ez).card = ∑ _e ∈ Sx.erase ez, 2 := by simp [mul_comm]
                  _ ≤ ∑ e ∈ Sx.erase ez, (e ∩ U).card := Finset.sum_le_sum fun e he =>
                    (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1)).2
              have her := Finset.card_erase_add_one hezSx
              omega
            have hbi := (Finset.card_biUnion hpw).symm.trans_le (Finset.card_le_card hsubUa)
            have hA3_Sx : A3.card ≤ Sx.card := Finset.card_image_le.trans (Finset.card_le_card hsub3)
            omega
          have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ B1 ∪ B2 := by
            intro δ hδ
            rcases Finset.mem_union.mp hδ with h | h
            · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
            · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_right _ hb'
          have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
              (Used z).card + B1.card + B2.card :=
            (Finset.card_le_card hunion_sub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hv := E19ChangLawler.venn_missing_union A1 A2 A3 hcov
          have hB1q := hB1_le; have hB2q := hB2_le
          change 3 * U.card - 6 + 2 * min db ((U.card - 2) / 2) + min db ((U.card - 3) / 2) < 2 * q at hq_B1
          omega
        · -- Subcase B2: |ez ∩ U| = 2! Use 1-step recoloring obstruction on ez!
          have hezU_eq2 : (ez ∩ U).card = 2 := by omega
          have hz_ezU : z ∈ ez ∩ U := Finset.mem_inter.mpr ⟨hzez, hzU⟩
          obtain ⟨w, hw_er⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hz_ezU, hezU_eq2]; omega : 0 < ((ez ∩ U).erase z).card)
          have hwz : w ≠ z := (Finset.mem_erase.mp hw_er).1
          obtain ⟨hwez, hwU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw_er).2
          have hezU_eq : ez ∩ U = {z, w} := by
            symm; apply Finset.eq_of_subset_of_card_le
            · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact hz_ezU
              · exact Finset.mem_inter.mpr ⟨hwez, hwU⟩
            · rw [hezU_eq2, Finset.card_pair hwz.symm]
          have hezL : ez ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hezLU).1).2
          have hezb : ez ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hezLU).1).1
          -- ez is a valid 1-step recoloring candidate for a!
          have hcez_free : ∀ e ∈ S.erase ez, (a ∩ e).Nonempty → c e ≠ c ez := by
            intro e he hmeet hce
            obtain ⟨heez, heS⟩ := Finset.mem_erase.mp he
            obtain ⟨v, hv⟩ := hmeet; obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
            by_cases hvb : v ∈ b
            · have hvx : v = x := Finset.card_le_one.mp (hlin a haL b hb hab)
                v (Finset.mem_inter.mpr ⟨hva, hvb⟩) x hxab
              exact hc e heS ez hezS heez ⟨x, Finset.mem_inter.mpr ⟨hvx ▸ hve, hxez⟩⟩ hce
            · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
              rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
              rcases hvU with rfl | rfl
              · exact (Finset.mem_sdiff.mp hcez_pure).2 (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
              · exact (Finset.mem_sdiff.mp hcez_pure).2 (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
          -- By ¬hrec, every δ : Fin q lies in Used z ∪ Used w ∪ A3!
          have hcov_ez : Finset.univ ⊆ Used z ∪ Used w ∪ A3 := by
            intro δ _
            by_cases hdeq : δ = c ez
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨ez, Finset.mem_filter.mpr ⟨hezS, hzez⟩, hdeq.symm⟩))
            · by_contra hnot
              apply hrec
              refine ⟨ez, hezS, δ, ?_, hcez_free, hdeq⟩
              intro e he hmeet hce
              obtain ⟨heez, heS⟩ := Finset.mem_erase.mp he
              obtain ⟨v, hv⟩ := hmeet; obtain ⟨hvez, hve⟩ := Finset.mem_inter.mp hv
              apply hnot
              by_cases hvb : v ∈ b
              · have hvx : v = x := Finset.card_le_one.mp (hlin ez hezL b hb hezb)
                  v (Finset.mem_inter.mpr ⟨hvez, hvb⟩) x (Finset.mem_inter.mpr ⟨hxez, hxb⟩)
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                  ⟨heS, ⟨x, Finset.mem_inter.mpr ⟨hxab, hvx ▸ hve⟩⟩⟩, hce⟩)
              · have hvU : v ∈ ez ∩ U := Finset.mem_inter.mpr ⟨hvez, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
                rw [hezU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
                rcases hvU with rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
          let T := A3_pure \ Used z
          have hT_sub_B12 : T ⊆ B1 ∩ B2 := by
            intro γ hγ
            obtain ⟨hγp, hγnz⟩ := Finset.mem_sdiff.mp hγ
            have hγn12 : γ ∉ A1 ∪ A2 := (Finset.mem_sdiff.mp hγp).2
            have hγn1 : γ ∉ A1 := fun h => hγn12 (Finset.mem_union_left _ h)
            have hγn2 : γ ∉ A2 := fun h => hγn12 (Finset.mem_union_right _ h)
            have h1 : γ ∈ B1 := by
              rcases Finset.mem_union.mp (hM1_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hγn1⟩)) with hz' | hb'
              · exact (hγnz hz').elim
              · exact hb'
            have h2 : γ ∈ B2 := by
              rcases Finset.mem_union.mp (hM2_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hγn2⟩)) with hz' | hb'
              · exact (hγnz hz').elim
              · exact hb'
            exact Finset.mem_inter.mpr ⟨h1, h2⟩
          have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ (B1 ∪ B2) := by
            intro δ hδ
            rcases Finset.mem_union.mp hδ with h | h
            · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ hz'
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb')
            · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ hz'
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb')
          have hB12_union : (B1 ∪ B2).card + T.card ≤ B1.card + B2.card := by
            have h := Finset.card_union_add_card_inter B1 B2
            have hT := Finset.card_le_card hT_sub_B12
            omega
          have hUz_le : (Used z).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU z hzU)
          have hUw_le : (Used w).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU w hwU)
          have hcez_in_zw : c ez ∈ Used z ∩ Used w := Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨ez, Finset.mem_filter.mpr ⟨hezS, hzez⟩, rfl⟩,
             Finset.mem_image.mpr ⟨ez, Finset.mem_filter.mpr ⟨hezS, hwez⟩, rfl⟩⟩
          have hzw_le : (Used z ∪ Used w).card + 1 ≤ (Used z).card + (Used w).card := by
            have h1 := Finset.card_union_add_card_inter (Used z) (Used w)
            have h2 : 1 ≤ (Used z ∩ Used w).card := Finset.card_pos.mpr ⟨c ez, hcez_in_zw⟩
            omega
          have hq_ez : q ≤ (Used z ∪ Used w).card + (A3 \ Used z).card := by
            have hsub : Finset.univ ⊆ (Used z ∪ Used w) ∪ (A3 \ Used z) := by
              intro δ hδ
              rcases Finset.mem_union.mp (hcov_ez hδ) with hzw | h3
              · exact Finset.mem_union_left _ hzw
              · by_cases hz' : δ ∈ Used z
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h3, hz'⟩)
            have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [Finset.card_univ, Fintype.card_fin] at hc1
            exact hc1
          have hA3diff_le : (A3 \ Used z).card ≤ (A3 ∩ (A1 ∪ A2)).card + T.card := by
            have hsub : A3 \ Used z ⊆ (A3 ∩ (A1 ∪ A2)) ∪ T := by
              intro δ hδ
              obtain ⟨h3, hnz⟩ := Finset.mem_sdiff.mp hδ
              by_cases h12 : δ ∈ A1 ∪ A2
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h3, h12⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h3, h12⟩, hnz⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
              (Used z).card + (B1 ∪ B2).card :=
            (Finset.card_le_card hunion_sub).trans (Finset.card_union_le _ _)
          have hv := venn_missing_union_surplus A1 A2 A3 hcov
          change 5 * U.card - 8 + 3 * min db ((U.card - 2) / 2) < 3 * q at hq_B2
          omega
      · -- Case A: NO pure-A3 block in S through a ∩ b hits W = S1 ∩ S2!
        by_cases hW_emp : W = ∅
        · -- W = ∅ (Disjoint S1 S2): use venn_three_cover + hq_A0
          have hS12 : S1.card + S2.card ≤ U.card - 2 := by
            have h := Finset.card_union_add_card_inter S1 S2
            have hsub : S1 ∪ S2 ⊆ U \ a := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := Finset.card_le_card hsub
            change (S1 ∪ S2).card + W.card = S1.card + S2.card at h
            rw [hW_emp, Finset.card_empty] at h
            omega
          have hv := E19ChangLawler.venn_three_cover A1 A2 A3 hcov
          change 2 * q ≤ A1.card + A2.card + 2 * A3.card + C11.card + C12.card at hv
          change 3 * U.card - 6 + 2 * min db ((U.card - 2) / 2) < 2 * q at hq_A0
          omega
        · -- W ≠ ∅: 2 * |A3_pure| ≤ U.card - 2 - W.card AND pick z ∈ W for venn_missing_union_surplus!
          have hA3_pure_bound : 2 * A3_pure.card ≤ U.card - 2 - W.card := by
            by_cases hab_ne : (a ∩ b).Nonempty
            · obtain ⟨x, hxab⟩ := hab_ne
              have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
              have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
              let Sp := (S.filter (fun e => x ∈ e)).filter (fun e => c e ∈ A3_pure)
              have hA3p_le : A3_pure.card ≤ Sp.card := by
                have hsub : A3_pure ⊆ Sp.image c := by
                  intro γ hγ
                  obtain ⟨e, he, hce⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hγ).1
                  obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
                  obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
                  have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
                  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩, hce ▸ hγ⟩, hce⟩
                exact (Finset.card_le_card hsub).trans Finset.card_image_le
              have hpw : (Sp : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
                intro e₁ h₁ e₂ h₂ hne
                exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
                  have hwx : w ≠ x := fun h =>
                    Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
                  have he1S := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
                  have he2S := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
                  have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU he1S)).1).2
                  have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU he2S)).1).2
                  have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2,
                        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2⟩
                  have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
                  have := hlin e₁ he1L e₂ he2L hne; omega
              have hsubUaW : Sp.biUnion (fun e => e ∩ U) ⊆ (U \ a) \ W := by
                intro w hw
                obtain ⟨e, heSp, hw'⟩ := Finset.mem_biUnion.mp hw
                obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw'
                obtain ⟨heSx, hceP⟩ := Finset.mem_filter.mp heSp
                obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp heSx
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩, fun hwW => ?_⟩
                · have hwx : w ≠ x := fun h =>
                    Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
                  have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU heS)).1).2
                  have hea : e ≠ a := fun h => ha_nS (h ▸ heS)
                  have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
                    · exact Finset.mem_inter.mpr ⟨hxe, hxa⟩
                  have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
                  have := hlin e heL a haL hea; omega
                · exact hhitW ⟨w, hwW, e, heS, ⟨x, Finset.mem_inter.mpr ⟨hxab, hxe⟩⟩, hwe, hceP⟩
              have hW_sub_Ua : W ⊆ U \ a := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
              have hsum : 2 * Sp.card ≤ ((U \ a) \ W).card := by
                calc 2 * Sp.card = ∑ _e ∈ Sp, 2 := by simp [mul_comm]
                  _ ≤ ∑ e ∈ Sp, (e ∩ U).card := Finset.sum_le_sum fun e he =>
                      (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)).2
                  _ = (Sp.biUnion (fun e => e ∩ U)).card := (Finset.card_biUnion hpw).symm
                  _ ≤ ((U \ a) \ W).card := Finset.card_le_card hsubUaW
              rw [Finset.card_sdiff_of_subset hW_sub_Ua, hUdiff] at hsum
              omega
            · have hemp3 : A3 = ∅ := by
                ext γ; simp only [A3, Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, ⟨_, ⟨x, hx⟩⟩, _⟩; exact hab_ne ⟨x, (Finset.mem_inter.mp hx).1⟩
              have hempP : A3_pure = ∅ := by simp [A3_pure, hemp3]
              rw [hempP, Finset.card_empty]; omega
          have hS12 : S1.card + S2.card ≤ U.card - 2 + W.card := by
            have h := Finset.card_union_add_card_inter S1 S2
            have hsub : S1 ∪ S2 ⊆ U \ a := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := Finset.card_le_card hsub
            change (S1 ∪ S2).card + W.card = S1.card + S2.card at h
            omega
          have hv1 := venn_three_cover_surplus A1 A2 A3 hcov
          obtain ⟨z, hzW⟩ := Finset.nonempty_iff_ne_empty.mpr hW_emp
          have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hzW).1).1).1
          obtain ⟨B1, B2, hB1_le, hB2_le, hM1_sub, hM2_sub⟩ := hW_covers z hzW
          have hUz_le : (Used z).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU z hzU)
          have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ B1 ∪ B2 := by
            intro δ hδ
            rcases Finset.mem_union.mp hδ with h | h
            · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
            · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_right _ hb'
          have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
              (Used z).card + B1.card + B2.card :=
            (Finset.card_le_card hunion_sub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hv2 := venn_missing_union_surplus A1 A2 A3 hcov
          change 2 * q + (A3 ∩ (A1 ∪ A2)).card ≤ A1.card + A2.card + 2 * A3.card + C11.card + C12.card at hv1
          change 7 * U.card - 13 + 3 * min db ((U.card - 2) / 2) < 4 * q at hq_A1
          omega
  obtain ⟨c, hc⟩ := hex_F LU2 (Finset.Subset.refl _)
  refine ⟨fun e => c e.1, fun A B hne hmeet => hc A.1 ?_ B.1 ?_ (fun h => hne (Subtype.ext h)) hmeet⟩
  · exact hLU_eq ▸ A.2
  · exact hLU_eq ▸ B.2

/-- Best combined Chang-Lawler / Chang-Lawler++ chromatic bound on `LU(b)` given `u = |U|` and `db = Db - 1`. -/
private def qCL_best (u db : ℕ) : ℕ :=
  let d := min db ((u - 2) / 2)
  let d3 := min db ((u - 3) / 2)
  let q_old := (3 * u - 5 + 3 * d) / 2 + 1
  let q_plus := max (3 * ((u - 3) / 2) + min db ((u - 3) / 3) + 1)
    (max ((7 * u - 13 + 3 * d) / 4 + 1)
      (max ((3 * u - 6 + 2 * d + d3) / 2 + 1) ((5 * u - 8 + 3 * d) / 3 + 1)))
  min q_old q_plus

/-- Unconditional `q`-coloring of `LU(b)` whenever `4 ≤ |U|` and `qCL_best |U| db ≤ q`. -/
private theorem color_LU_qCL_best {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
    (hq : qCL_best (Finset.univ \ b).card db ≤ q) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  dsimp only [qCL_best] at hq
  rcases min_le_iff.mp hq with h_old | h_plus
  · exact E19ChangLawler.color_LU_chang_lawler L b hb hlin hdb (by omega) (by omega) (by omega)
  · exact color_LU_chang_lawler_plus L b hb hlin hdb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)


end E19H3PeelV5

open Finset E19PairwiseBCollision E19H3PeelV5 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L
  dsimp only
  intro hn hsize hlin hcov
  rintro ⟨B, hB, Db, h2B, hDb6, hD0_raw, hdb_raw, hq1, hq2, hcases⟩
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  set D0 := D0_of F B
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hub : U.card ≤ B.card := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let fcF (p : Finset (Fin n) → Prop) := #(F.filter p)
  have hT_fc : ∀ v : Fin n, fcF (v ∈ ·) = (T_of F v).card :=
    fun v => by dsimp only [fcF, T_of]; exact congrArg Finset.card (Finset.filter_congr_decidable F _ _)
  have hhb_fc : ∀ y : Fin n, fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty) = hitB_of F B y :=
    fun y => by dsimp only [fcF, hitB_of]; exact congrArg Finset.card (Finset.filter_congr_decidable F _ _)
  have hD0_fc : (U.filter fun y => fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty) = 0) = D0 := by
    ext y; simp only [Finset.mem_filter, D0, D0_of, hhb_fc]; rfl
  have hdb : ∀ x ∈ B, (T_of F x).card ≤ Db := fun x hx => by rw [← hT_fc x]; exact hdb_raw x hx
  have hD0_2Db : D0.card + 2 * Db ≤ U.card := by rw [← hD0_fc]; exact hD0_raw
  have hU_ge12 : 12 ≤ U.card := by omega
  -- Step 1: Color LU(B) with n - 1 colors via color_LU_qCL_best (using exact hq1 + hq2)!
  have hqbest : qCL_best (Finset.univ \ B).card (Db - 1) ≤ n - 1 := by
    have hUeq : (Finset.univ \ B).card = U.card := rfl
    rw [hUeq]
    dsimp only [qCL_best]
    refine min_le_of_right_le ?_
    have hd_eq : min (Db - 1) ((U.card - 2) / 2) = Db - 1 := Nat.min_eq_left (by omega)
    rw [hd_eq]
    have h1 : 3 * ((U.card - 3) / 2) + min (Db - 1) ((U.card - 3) / 3) + 1 ≤ n - 1 := by omega
    have h2 : (7 * U.card - 13 + 3 * (Db - 1)) / 4 + 1 ≤ n - 1 := by omega
    have h3 : (3 * U.card - 6 + 2 * (Db - 1) + min (Db - 1) ((U.card - 3) / 2)) / 2 + 1 ≤ n - 1 := by
      change U.card + 3 * Db ≤ 2 * B.card + (if U.card = 2 * Db then 7 else 6) at hq2
      by_cases heq : U.card = 2 * Db
      · rw [if_pos heq] at hq2
        have hmin3 : min (Db - 1) ((U.card - 3) / 2) = Db - 2 := by omega
        rw [hmin3]; omega
      · rw [if_neg heq] at hq2
        have hmin3 : min (Db - 1) ((U.card - 3) / 2) ≤ Db - 1 := Nat.min_le_left _ _
        omega
    have h4 : (5 * U.card - 8 + 3 * (Db - 1)) / 3 + 1 ≤ n - 1 := by omega
    exact max_le h1 (max_le h2 (max_le h3 h4))
  obtain ⟨d_sub, hd_sub⟩ := color_LU_qCL_best (db := Db - 1) (q := n - 1) L B hB hlin
    (fun x hx => by
      have h1 : (T_of F x).card ≤ Db := hdb x hx
      have h2 : (((L.erase B).filter fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card).filter fun e => x ∈ e).card =
          (T_of F x).card := congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      omega)
    (by change 4 ≤ U.card; omega) hqbest
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  let d (a : Finset (Fin n)) : Fin (n - 1) := if h : a ∈ F then d_sub ⟨a, h⟩ else z0
  have hd_prop : ∀ a ∈ F, ∀ c ∈ F, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
    intro a ha c hc hne hmeet
    dsimp only [d]; rw [dif_pos ha, dif_pos hc]
    exact hd_sub ⟨a, ha⟩ ⟨c, hc⟩ (fun h => hne (congrArg Subtype.val h)) hmeet
  -- Helper: row bound rG(x) ≤ U.card - 2 * (T_of F x).card
  have hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * (T_of F x).card ≤ U.card := by
    intro x hxB
    have hrow := row_crossG_card hB hlin hcov hxB
    have hsum : 2 * (T_of F x).card ≤ (T_of F x).sum (fun a => (a ∩ U).card) := by
      calc 2 * (T_of F x).card = (T_of F x).sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow; omega
  have hG_sub : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ U := fun e he => Finset.mem_product.mp (Finset.mem_filter.mp he).1
  let lists : Fin n × Fin n → Finset (Fin (n - 1)) := fun e =>
    Finset.univ \ ((F.filter (fun a => e.1 ∈ a)).image d ∪ (F.filter (fun a => e.2 ∈ a)).image d)
  have hlists_ge : ∀ e ∈ G, (n - 1) - (T_of F e.1).card - (T_of F e.2).card ≤ (lists e).card := by
    intro e _
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((F.filter (fun a => e.1 ∈ a)).image d ∪ (F.filter (fun a => e.2 ∈ a)).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le ((F.filter (fun a => e.1 ∈ a)).image d) ((F.filter (fun a => e.2 ∈ a)).image d)
    have h3 : ((F.filter (fun a => e.1 ∈ a)).image d).card ≤ (T_of F e.1).card := Finset.card_image_le
    have h4 : ((F.filter (fun a => e.2 ∈ a)).image d).card ≤ (T_of F e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  -- Helper: finish coloring L from a Galvin rank function on G!
  have finish_from_rank : ∀ rank : Fin n × Fin n → ℕ,
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → adjacent e f → rank e ≠ rank f) →
      (∀ e ∈ G, (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card +
        (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card +
        (T_of F e.1).card + (T_of F e.2).card < n - 1) →
      ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
    intro rank hr hgalv
    have hl : ∀ e ∈ G, (G.filter (directs rank e)).card < (lists e).card := by
      intro e heG
      have hdir_sub : G.filter (directs rank e) ⊆
          G.filter (fun f => f.1 = e.1 ∧ rank f < rank e) ∪
          G.filter (fun f => f.2 = e.2 ∧ rank e < rank f) := by
        intro f hf; obtain ⟨hfG, hd⟩ := Finset.mem_filter.mp hf
        rcases hd with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
      have hdir_le := (Finset.card_le_card hdir_sub).trans (Finset.card_union_le _ _)
      have hL := hlists_ge e heG; have hg := hgalv e heG; omega
    obtain ⟨cG, hcG_list, hcG_prop⟩ := color_from_rank G rank z0 hr lists hl
    refine extend_from_coloring (by omega) L B hB hsize hlin ∅
      (Finset.empty_subset _) (by simp) (by simp) d
      (fun a ha c hc hne hmeet => hd_prop a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
      cG (fun e heG => by
        have hmem := hcG_list e heG
        simp only [lists, Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
        simpa only [Finset.sdiff_empty] using hmem) hcG_prop
  -- Step 2: Case split on our 2 explicit structural regimes!
  rcases hcases with ⟨hhy_raw, hx_deg_raw⟩ | ⟨hx2_raw, hH_deg_raw, hH_le_raw, hL_le_raw, hH_hit_raw⟩
  · -- Regime 1: 1-stage König-Delta (Δ(G) ≤ B.card - Db)!
    have hrow_le : ∀ x : Fin n, (G.filter (fun e => e.1 = x)).card ≤ B.card - Db := fun x => by
      by_cases hxB : x ∈ B
      · have h1 := hrow_G_bound x hxB
        have h2 : U.card + Db ≤ B.card + 2 * (T_of F x).card := by rw [← hT_fc x]; exact hx_deg_raw x hxB
        omega
      · have : G.filter (fun e => e.1 = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hxB (h ▸ (hG_sub e he).1)
        rw [this, Finset.card_empty]; omega
    have hcol_le : ∀ y : Fin n, (G.filter (fun e => e.2 = y)).card ≤ B.card - Db := fun y => by
      by_cases hyU : y ∈ U
      · have hcol := col_crossG_card hB hsize hlin hcov hyU
        change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
        have h2 : Db ≤ hitB_of F B y := by rw [← hhb_fc y]; exact hhy_raw y hyU
        omega
      · have : G.filter (fun e => e.2 = y) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hyU (h ▸ (hG_sub e he).2)
        rw [this, Finset.card_empty]; omega
    obtain ⟨cK_sub, hcKL, hcKR⟩ := E19AsympBlock.bipartite_edge_coloring G (B.card - Db) hrow_le hcol_le
    let rank (e : Fin n × Fin n) : ℕ := if h : e ∈ G then (cK_sub ⟨e, h⟩).val else 0
    have hr : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → adjacent e f → rank e ≠ rank f := by
      intro e he f hf hne hadj heq
      dsimp only [rank] at heq; rw [dif_pos he, dif_pos hf] at heq
      rcases hadj with h1 | h2
      · exact hcKL ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h1 (Fin.ext heq)
      · exact hcKR ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) h2 (Fin.ext heq)
    refine finish_from_rank rank hr fun e heG => ?_
    have heB := (hG_sub e heG).1; have heU := (hG_sub e heG).2
    have hr_lt : rank e < B.card - Db := by dsimp only [rank]; rw [dif_pos heG]; exact (cK_sub ⟨e, heG⟩).isLt
    have h1 : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card ≤ rank e := by
      let S := (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).image rank
      have heq : S.card = (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card :=
        Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ h => by
          by_contra hne
          exact hr f₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 f₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).1
            hne (Or.inl ((Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2.1.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2.1.symm)) h
      rw [← heq]
      exact (Finset.card_le_card (fun k hk => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2)).trans (by simp)
    have h2 : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card ≤ (B.card - Db) - 1 - rank e := by
      let S := (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).image rank
      have heq : S.card = (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card :=
        Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ h => by
          by_contra hne
          exact hr f₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 f₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).1
            hne (Or.inr ((Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2.1.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2.1.symm)) h
      rw [← heq]
      have hsub : S ⊆ Finset.Ico (rank e + 1) (B.card - Db) := fun k hk => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hfG, _, hlt⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_Ico.mpr ⟨by omega, by dsimp only [rank]; rw [dif_pos hfG]; exact (cK_sub ⟨f, hfG⟩).isLt⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    have hdx := hdb e.1 heB
    have hdy : (T_of F e.2).card ≤ U.card - 1 := deg_LU_u_le hlin hcov heU
    have hDb_le_B : Db ≤ B.card := by omega
    omega
  · -- Regime 2: 2-stage König-Galvin split on H = B_{>=3} (with u+Db <= |B|+2*deg) and BL = B \ H (deg = 2)!
    set H := B.filter (fun x => 3 ≤ (T_of F x).card)
    have hH_fc : (B.filter fun x => 3 ≤ fcF (x ∈ ·)) = H := by
      ext x; simp only [Finset.mem_filter, H, hT_fc]
    have hH_sub_B : H ⊆ B := Finset.filter_subset _ _
    have hH_deg : ∀ x ∈ H, U.card + Db ≤ B.card + 2 * (T_of F x).card := fun x hx => by
      have hraw := hH_deg_raw x (hH_fc.symm ▸ hx)
      rw [← hT_fc x]; exact hraw
    have hH_le : H.card ≤ B.card - Db := by rw [← hH_fc]; exact hH_le_raw
    have hBL_le : B.card - H.card ≤ U.card - 4 := by rw [← hH_fc]; exact hL_le_raw
    have hx_ge2 : ∀ x ∈ B, 2 ≤ (T_of F x).card := fun x hx => by rw [← hT_fc x]; exact hx2_raw x hx
    have hH_hit : ∀ y ∈ U, H.card ≤ (F.filter (fun a => y ∈ a ∧ (a ∩ H).Nonempty)).card + (B.card - U.card) + 2 := fun y hy => by
      have hH_hit_aux : (B.filter fun x => 3 ≤ fcF (x ∈ ·)).card ≤
          fcF (fun a => y ∈ a ∧ (a ∩ (B.filter fun x => 3 ≤ fcF (x ∈ ·))).Nonempty) + B.card - U.card + 2 :=
        hH_hit_raw y hy
      rw [hH_fc] at hH_hit_aux
      have hfeq : fcF (fun a => y ∈ a ∧ (a ∩ H).Nonempty) = (F.filter (fun a => y ∈ a ∧ (a ∩ H).Nonempty)).card :=
        congrArg Finset.card (Finset.filter_congr_decidable F _ _)
      rw [hfeq] at hH_hit_aux; omega
    let G_H := G.filter (fun e => e.1 ∈ H)
    let G_L := G.filter (fun e => e.1 ∉ H)
    -- Bound cG(H, y) ≤ B.card - U.card + 2 using H = H_inG ⊔ H_notG!
    have hcGH_le : ∀ y ∈ U, (G_H.filter (fun e => e.2 = y)).card ≤ (B.card - U.card) + 2 := by
      intro y hyU
      let Hmiss := H.filter (fun x => (x, y) ∈ G)
      let Hhit := H.filter (fun x => (x, y) ∉ G)
      have hH_split : Hhit.card + Hmiss.card = H.card := by
        have h := Finset.card_filter_add_card_filter_not (s := H) (fun x => (x, y) ∈ G)
        dsimp only [Hmiss, Hhit]; omega
      have hGH_eq : (G_H.filter (fun e => e.2 = y)).card = Hmiss.card := by
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => by
            obtain ⟨heGH, he2⟩ := Finset.mem_filter.mp he
            obtain ⟨heG, hxH⟩ := Finset.mem_filter.mp heGH
            exact Finset.mem_filter.mpr ⟨hxH, he2 ▸ heG⟩)
          (fun e₁ he₁ e₂ he₂ h => Prod.ext h ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
          (fun x hx => by
            obtain ⟨hxH, hxyG⟩ := Finset.mem_filter.mp hx
            exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxyG, hxH⟩, rfl⟩, rfl⟩)
      have hHhit_eq : Hhit.card = (F.filter (fun a => y ∈ a ∧ (a ∩ H).Nonempty)).card := by
        have hex : ∀ x ∈ Hhit, ∃ a ∈ F.filter (fun a => y ∈ a ∧ (a ∩ H).Nonempty), x ∈ a := fun x hx => by
          obtain ⟨hxH, hnotG⟩ := Finset.mem_filter.mp hx
          have hxB := hH_sub_B hxH
          have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hxB)
          obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
          have haB : a ≠ B := fun h => mem_U_iff.mp hyU (h ▸ hya)
          have haU2 : 2 ≤ (a ∩ U).card := by
            by_contra hlt
            have haU1 : (a ∩ U).card = 1 := by
              have hpos : 0 < (a ∩ U).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyU⟩⟩
              omega
            have haB1 : (a ∩ B).card = 1 := by
              have hpos : 0 < (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
              have hle1 := hlin a haL B hB haB
              omega
            have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
            have hsub : pairOf (x, y) ⊆ a := fun z hz => by
              simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hxa; exact hya
            have haeq : pairOf (x, y) = a :=
              Finset.eq_of_subset_of_card_le hsub (by dsimp only [pairOf]; rw [Finset.card_pair hxy]; omega)
            exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, haeq.symm ▸ haL⟩)
          have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, haU2⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxH⟩⟩⟩, hxa⟩
        refine Finset.card_bij (fun x hx => (hex x hx).choose)
          (fun x hx => (hex x hx).choose_spec.1)
          (fun x₁ hx₁ x₂ hx₂ heq => by
            have ha1 := (hex x₁ hx₁).choose_spec.1
            have hx1a := (hex x₁ hx₁).choose_spec.2
            have hx2a : x₂ ∈ (hex x₁ hx₁).choose := heq ▸ (hex x₂ hx₂).choose_spec.2
            by_contra hne
            have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ (hex x₁ hx₁).choose ∩ B := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hx1a, hH_sub_B (Finset.mem_filter.mp hx₁).1⟩
              · exact Finset.mem_inter.mpr ⟨hx2a, hH_sub_B (Finset.mem_filter.mp hx₂).1⟩
            have h2c : 2 ≤ ((hex x₁ hx₁).choose ∩ B).card := by
              rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
            have h1c := LU_inter_B_le_one hB hlin (Finset.mem_filter.mp ha1).1; omega)
          (fun a ha => by
            obtain ⟨haF, hya, ⟨x, hxaH⟩⟩ := Finset.mem_filter.mp ha
            obtain ⟨hxa, hxH⟩ := Finset.mem_inter.mp hxaH
            have hxB := hH_sub_B hxH
            have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hxB)
            have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
            have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haF).2
            have hnotG : (x, y) ∉ G := fun hG => by
              have hpL : pairOf (x, y) ∈ L := (Finset.mem_filter.mp hG).2
              have hne : a ≠ pairOf (x, y) := fun heq => by
                have hsubU : pairOf (x, y) ∩ U ⊆ {y} := fun z hz => by
                  obtain ⟨hzp, hzU⟩ := Finset.mem_inter.mp hz
                  simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hzp
                  rcases hzp with rfl | rfl
                  · exact (mem_U_iff.mp hzU hxB).elim
                  · exact Finset.mem_singleton_self z
                have hle1 : (pairOf (x, y) ∩ U).card ≤ 1 := (Finset.card_le_card hsubU).trans (by simp)
                rw [heq] at haU2; omega
              have hsub : pairOf (x, y) ⊆ a ∩ pairOf (x, y) := fun z hz => by
                refine Finset.mem_inter.mpr ⟨?_, hz⟩
                simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl; exact hxa; exact hya
              have h2 : 2 ≤ (a ∩ pairOf (x, y)).card := by
                have := Finset.card_le_card hsub; dsimp only [pairOf] at this; rw [Finset.card_pair hxy] at this; exact this
              have h1 := hlin a haL (pairOf (x, y)) hpL hne; omega
            have hxHit : x ∈ Hhit := Finset.mem_filter.mpr ⟨hxH, hnotG⟩
            refine ⟨x, hxHit, ?_⟩
            have hbF := (Finset.mem_filter.mp (hex x hxHit).choose_spec.1).1
            have hby := (Finset.mem_filter.mp (hex x hxHit).choose_spec.1).2.1
            have hbx := (hex x hxHit).choose_spec.2
            have hbL := (Finset.mem_erase.mp (Finset.mem_filter.mp hbF).1).2
            by_contra hne
            have hsub : ({x, y} : Finset (Fin n)) ⊆ (hex x hxHit).choose ∩ a := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hbx, hxa⟩
              · exact Finset.mem_inter.mpr ⟨hby, hya⟩
            have h2 : 2 ≤ ((hex x hxHit).choose ∩ a).card := by
              rw [← Finset.card_pair hxy]; exact Finset.card_le_card hsub
            have h1 := hlin _ hbL a haL hne; omega)
      have hhit := hH_hit y hyU; omega
    -- Color G_H with K_H = B.card - Db colors, and G_L with K_L = U.card - 4 colors!
    have hGH_row : ∀ x : Fin n, (G_H.filter (fun e => e.1 = x)).card ≤ B.card - Db := fun x => by
      by_cases hxH : x ∈ H
      · have h1 : (G_H.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have h2 := hrow_G_bound x (hH_sub_B hxH)
        have h3 := hH_deg x hxH; omega
      · have : G_H.filter (fun e => e.1 = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hxH (h ▸ (Finset.mem_filter.mp he).2)
        rw [this, Finset.card_empty]; omega
    have hGH_col : ∀ y : Fin n, (G_H.filter (fun e => e.2 = y)).card ≤ B.card - Db := fun y => by
      have hsub : (G_H.filter (fun e => e.2 = y)).image Prod.fst ⊆ H := fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hinj : Set.InjOn Prod.fst (↑(G_H.filter (fun e => e.2 = y)) : Set (Fin n × Fin n)) := by
        intro e₁ h₁ e₂ h₂ heq
        have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        exact Prod.ext heq (h1'.2.trans h2'.2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans hH_le
    have hGL_row : ∀ x : Fin n, (G_L.filter (fun e => e.1 = x)).card ≤ U.card - 4 := fun x => by
      by_cases hxB : x ∈ B
      · have h1 : (G_L.filter (fun e => e.1 = x)).card ≤ (G.filter (fun e => e.1 = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have h2 := hrow_G_bound x hxB; have h3 := hx_ge2 x hxB; omega
      · have : G_L.filter (fun e => e.1 = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e he h => hxB (h ▸ (hG_sub e (Finset.mem_filter.mp he).1).1)
        rw [this, Finset.card_empty]; omega
    have hGL_col : ∀ y : Fin n, (G_L.filter (fun e => e.2 = y)).card ≤ U.card - 4 := fun y => by
      have hsub : (G_L.filter (fun e => e.2 = y)).image Prod.fst ⊆ B \ H := fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨heGL, _⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, hxnotH⟩ := Finset.mem_filter.mp heGL
        exact Finset.mem_sdiff.mpr ⟨(hG_sub e heG).1, hxnotH⟩
      have hinj : Set.InjOn Prod.fst (↑(G_L.filter (fun e => e.2 = y)) : Set (Fin n × Fin n)) := by
        intro e₁ h₁ e₂ h₂ heq
        have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        exact Prod.ext heq (h1'.2.trans h2'.2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      have hs := Finset.card_sdiff_add_card_eq_card hH_sub_B
      exact (Finset.card_le_card hsub).trans (by omega)
    obtain ⟨cH_sub, hcHL, hcHR⟩ := E19AsympBlock.bipartite_edge_coloring G_H (B.card - Db) hGH_row hGH_col
    obtain ⟨cL_sub, hcLL, hcLR⟩ := E19AsympBlock.bipartite_edge_coloring G_L (U.card - 4) hGL_row hGL_col
    let rank (e : Fin n × Fin n) : ℕ :=
      if h : e ∈ G_L then (cL_sub ⟨e, h⟩).val
      else if h' : e ∈ G_H then (U.card - 4) + (cH_sub ⟨e, h'⟩).val
      else 0
    have hr : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → adjacent e f → rank e ≠ rank f := by
      intro e he f hf hne hadj heq
      by_cases heH : e.1 ∈ H <;> by_cases hfH : f.1 ∈ H
      · have heGH : e ∈ G_H := Finset.mem_filter.mpr ⟨he, heH⟩
        have hfGH : f ∈ G_H := Finset.mem_filter.mpr ⟨hf, hfH⟩
        have he_nL : e ∉ G_L := fun h => (Finset.mem_filter.mp h).2 heH
        have hf_nL : f ∉ G_L := fun h => (Finset.mem_filter.mp h).2 hfH
        dsimp only [rank] at heq; rw [dif_neg he_nL, dif_pos heGH, dif_neg hf_nL, dif_pos hfGH] at heq
        rcases hadj with h1 | h2
        · exact hcHL ⟨e, heGH⟩ ⟨f, hfGH⟩ (fun h => hne (congrArg Subtype.val h)) h1 (Fin.ext (by omega))
        · exact hcHR ⟨e, heGH⟩ ⟨f, hfGH⟩ (fun h => hne (congrArg Subtype.val h)) h2 (Fin.ext (by omega))
      · have heGH : e ∈ G_H := Finset.mem_filter.mpr ⟨he, heH⟩
        have hfGL : f ∈ G_L := Finset.mem_filter.mpr ⟨hf, hfH⟩
        have he_nL : e ∉ G_L := fun h => (Finset.mem_filter.mp h).2 heH
        dsimp only [rank] at heq; rw [dif_neg he_nL, dif_pos heGH, dif_pos hfGL] at heq
        have := (cL_sub ⟨f, hfGL⟩).isLt; omega
      · have heGL : e ∈ G_L := Finset.mem_filter.mpr ⟨he, heH⟩
        have hfGH : f ∈ G_H := Finset.mem_filter.mpr ⟨hf, hfH⟩
        have hf_nL : f ∉ G_L := fun h => (Finset.mem_filter.mp h).2 hfH
        dsimp only [rank] at heq; rw [dif_pos heGL, dif_neg hf_nL, dif_pos hfGH] at heq
        have := (cL_sub ⟨e, heGL⟩).isLt; omega
      · have heGL : e ∈ G_L := Finset.mem_filter.mpr ⟨he, heH⟩
        have hfGL : f ∈ G_L := Finset.mem_filter.mpr ⟨hf, hfH⟩
        dsimp only [rank] at heq; rw [dif_pos heGL, dif_pos hfGL] at heq
        rcases hadj with h1 | h2
        · exact hcLL ⟨e, heGL⟩ ⟨f, hfGL⟩ (fun h => hne (congrArg Subtype.val h)) h1 (Fin.ext heq)
        · exact hcLR ⟨e, heGL⟩ ⟨f, hfGL⟩ (fun h => hne (congrArg Subtype.val h)) h2 (Fin.ext heq)
    refine finish_from_rank rank hr fun e heG => ?_
    have heB := (hG_sub e heG).1; have heU := (hG_sub e heG).2
    have hdy : (T_of F e.2).card ≤ U.card - 1 := deg_LU_u_le hlin hcov heU
    have hDb_le_B : Db ≤ B.card := by omega
    by_cases heH : e.1 ∈ H
    · -- e ∈ G_H: row edges all in G_H (ranks in [U-4, U-4+B-Db)), col edges with rank > rank e all in G_H!
      have heGH : e ∈ G_H := Finset.mem_filter.mpr ⟨heG, heH⟩
      have he_nL : e ∉ G_L := fun h => (Finset.mem_filter.mp h).2 heH
      set t := (cH_sub ⟨e, heGH⟩).val
      have ht_lt : t < B.card - Db := (cH_sub ⟨e, heGH⟩).isLt
      have hre : rank e = (U.card - 4) + t := by dsimp only [rank]; rw [dif_neg he_nL, dif_pos heGH]
      have h1 : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card ≤ t := by
        let S := (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).image (fun f => rank f - (U.card - 4))
        have hinj : Set.InjOn (fun f => rank f - (U.card - 4)) (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)) := by
          intro f₁ hf₁ f₂ hf₂ heq
          have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
          have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
          have hf1GH : f₁ ∈ G_H := Finset.mem_filter.mpr ⟨h1'.1, h1'.2.1.symm ▸ heH⟩
          have hf2GH : f₂ ∈ G_H := Finset.mem_filter.mpr ⟨h2'.1, h2'.2.1.symm ▸ heH⟩
          have hf1_nL : f₁ ∉ G_L := fun h => (Finset.mem_filter.mp h).2 (h1'.2.1.symm ▸ heH)
          have hf2_nL : f₂ ∉ G_L := fun h => (Finset.mem_filter.mp h).2 (h2'.2.1.symm ▸ heH)
          have hr1 : U.card - 4 ≤ rank f₁ := by dsimp only [rank]; rw [dif_neg hf1_nL, dif_pos hf1GH]; omega
          have hr2 : U.card - 4 ≤ rank f₂ := by dsimp only [rank]; rw [dif_neg hf2_nL, dif_pos hf2GH]; omega
          dsimp only at heq
          by_contra hne
          exact hr f₁ h1'.1 f₂ h2'.1 hne (Or.inl (h1'.2.1.trans h2'.2.1.symm)) (by omega)
        rw [← Finset.card_image_of_injOn hinj]
        have hsubS : S ⊆ Finset.range t := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          have hf1 := Finset.mem_filter.mp hf
          have hfGH : f ∈ G_H := Finset.mem_filter.mpr ⟨hf1.1, hf1.2.1.symm ▸ heH⟩
          have hf_nL : f ∉ G_L := fun h => (Finset.mem_filter.mp h).2 (hf1.2.1.symm ▸ heH)
          have hrf : U.card - 4 ≤ rank f := by dsimp only [rank]; rw [dif_neg hf_nL, dif_pos hfGH]; omega
          have hlt := hf1.2.2; rw [hre] at hlt
          exact Finset.mem_range.mpr (by omega)
        exact (Finset.card_le_card hsubS).trans (by rw [Finset.card_range])
      have h2 : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card ≤ (B.card - Db) - 1 - t := by
        let S := (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).image rank
        have hinj : Set.InjOn rank (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)) := fun f₁ hf₁ f₂ hf₂ heq => by
          by_contra hne
          exact hr f₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 f₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).1
            hne (Or.inr ((Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2.1.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2.1.symm)) heq
        rw [← Finset.card_image_of_injOn hinj]
        have hsub : S ⊆ Finset.Ico ((U.card - 4) + t + 1) ((U.card - 4) + (B.card - Db)) := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hfG, _, hlt⟩ := Finset.mem_filter.mp hf
          have hf_nL : f ∉ G_L := fun h => by
            have : rank f < U.card - 4 := by dsimp only [rank]; rw [dif_pos h]; exact (cL_sub ⟨f, h⟩).isLt
            omega
          have hfGH : f ∈ G_H := Finset.mem_filter.mpr ⟨hfG, by by_contra h; exact hf_nL (Finset.mem_filter.mpr ⟨hfG, h⟩)⟩
          have hrlt : rank f < (U.card - 4) + (B.card - Db) := by
            dsimp only [rank]; rw [dif_neg hf_nL, dif_pos hfGH]; have := (cH_sub ⟨f, hfGH⟩).isLt; omega
          exact Finset.mem_Ico.mpr ⟨by omega, hrlt⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hdx := hdb e.1 heB; omega
    · -- e ∈ G_L: e.1 ∉ H so deg(e.1) < 3, and hx_ge2 gives deg(e.1) = 2!
      have heGL : e ∈ G_L := Finset.mem_filter.mpr ⟨heG, heH⟩
      set t := (cL_sub ⟨e, heGL⟩).val
      have ht_lt : t < U.card - 4 := (cL_sub ⟨e, heGL⟩).isLt
      have hre : rank e = t := by dsimp only [rank]; rw [dif_pos heGL]
      have h1 : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card ≤ t := by
        let S := (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).image rank
        have hinj : Set.InjOn rank (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)) := fun f₁ hf₁ f₂ hf₂ heq => by
          by_contra hne
          exact hr f₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 f₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).1
            hne (Or.inl ((Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2.1.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2.1.symm)) heq
        rw [← Finset.card_image_of_injOn hinj]
        have hsubS : S ⊆ Finset.range t := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hf).2.2; omega)
        exact (Finset.card_le_card hsubS).trans (by rw [Finset.card_range])
      have h2_sub : G.filter (fun f => f.2 = e.2 ∧ rank e < rank f) ⊆
          G_L.filter (fun f => f.2 = e.2 ∧ t < rank f) ∪ G_H.filter (fun f => f.2 = e.2) := fun f hf => by
        obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
        by_cases hfH : f.1 ∈ H
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfG, hfH⟩, hf2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfG, hfH⟩, hf2, by omega⟩)
      have h2L : (G_L.filter (fun f => f.2 = e.2 ∧ t < rank f)).card ≤ (U.card - 4) - 1 - t := by
        let S := (G_L.filter (fun f => f.2 = e.2 ∧ t < rank f)).image rank
        have hinj : Set.InjOn rank (G_L.filter (fun f => f.2 = e.2 ∧ t < rank f)) := fun f₁ hf₁ f₂ hf₂ heq => by
          by_contra hne
          exact hr f₁ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1).1
            f₂ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).1).1
            hne (Or.inr ((Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2.1.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2.1.symm)) heq
        rw [← Finset.card_image_of_injOn hinj]
        have hsub : S ⊆ Finset.Ico (t + 1) (U.card - 4) := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hfGL, _, hlt⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_Ico.mpr ⟨by omega, by dsimp only [rank]; rw [dif_pos hfGL]; exact (cL_sub ⟨f, hfGL⟩).isLt⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have h2H := hcGH_le e.2 heU
      have h2 := (Finset.card_le_card h2_sub).trans (Finset.card_union_le _ _)
      have hdx : (T_of F e.1).card < 3 := by
        by_contra hge; exact heH (Finset.mem_filter.mpr ⟨heB, by omega⟩)
      omega

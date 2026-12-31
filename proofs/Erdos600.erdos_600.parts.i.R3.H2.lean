import OMAReductions.R_Erdos600_erdos_600_parts_i_R3
import Mathlib

/-
Copyright 2026 Qwert-ly
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/
-- Credit: @Qwert-ly

/-! A finite transversal for common-neighbor supports in Erdős problem 600. -/

section

open Finset SimpleGraph
open scoped Classical

-- A maximal family avoiding a symmetric conflict relation also dominates the ground set.
lemma pack {α : Type} (A : Finset α) (R : α → α → Prop)
    (sym : ∀ x y, R x y → R y x) :
    ∃ P ⊆ A,
      (∀ x ∈ P, ∀ y ∈ P, R x y → x = y) ∧
      ∀ x ∈ A, ∃ y ∈ P, x = y ∨ R x y := by
  let good (P : Finset α) := ∀ x ∈ P, ∀ y ∈ P, R x y → x = y
  obtain ⟨P, hP, hmax⟩ := (A.powerset.filter good).exists_maximal ⟨∅, by simp [good]⟩
  rw [mem_filter, mem_powerset] at hP
  refine ⟨P, hP.1, hP.2, fun x hx => ?_⟩
  by_contra! h
  refine (h x (hmax (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hP.1), fun a ha b hb hab => ?_⟩)
    (subset_insert _ _) (mem_insert_self _ _))).1 rfl
  rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hb with rfl | hb₁
  · rfl
  · exact ((h _ hb₁).2 hab).elim
  · exact ((h _ ha₁).2 (sym _ _ hab)).elim
  · exact hP.2 _ ha₁ _ hb₁ hab

variable {n r m : ℕ} (G : SimpleGraph (Fin n))

noncomputable def W (x y : Fin n) :=
  univ.filter fun z => G.Adj x z ∧ G.Adj y z

lemma memW {x y z} : z ∈ W G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [W]

lemma triangles {x y} (h : G.Adj x y) :
    G.trianglesContaining s(x,y) = (W G x y).image fun z => {x,y,z} := by
  ext t
  simp only [trianglesContaining, mem_filter, mem_cliqueFinset_iff, Sym2.toFinset_mk_eq,
    insert_subset_iff, singleton_subset_iff, mem_image, memW]
  constructor
  · rintro ⟨ht, hx, hy⟩
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (s := {x,y}) (t := t)
      (by rw [ht.card_eq]; exact Nat.lt_succ_of_le card_le_two)
    rw [mem_insert, mem_singleton, not_or] at hz'
    have a := ht.isClique hx hz (Ne.symm hz'.1)
    have b := ht.isClique hy hz (Ne.symm hz'.2)
    exact ⟨z, ⟨a,b⟩, eq_of_subset_of_card_le (by simp [insert_subset_iff, *])
      (by rw [ht.card_eq, (is3Clique_triple_iff.mpr ⟨h,a,b⟩).card_eq])⟩
  · rintro ⟨z, ⟨a,b⟩, rfl⟩
    exact ⟨is3Clique_triple_iff.mpr ⟨h,a,b⟩, by simp⟩

noncomputable def common : Sym2 (Fin n) → Finset (Fin n) :=
  Sym2.lift ⟨W G, fun x y => by simp only [W, and_comm]⟩

abbrev eligible (r : ℕ) (e : Sym2 (Fin n)) : Prop :=
  ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ 1 ≤ (common G e).card ∧ (common G e).card ≤ r

-- Both orientations are recorded so that a conflict is literally a shared pair.
noncomputable def supp (e : Sym2 (Fin n)) :=
  (e.toFinset ×ˢ common G e) ∪ (common G e ×ˢ e.toFinset)

lemma inSupp {e a b} :
    (a,b) ∈ supp G e ↔ (a ∈ e ∧ b ∈ common G e) ∨ (a ∈ common G e ∧ b ∈ e) := by
  simp [supp]

abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def aug (F : Edges n) := G ⊔ fromEdgeSet F

def Sparse (F : Edges n) : Prop :=
  ∀ x y z, s(x,y) ∈ F → s(x,z) ∈ F → ¬ (aug G F).Adj y z

variable {G} {F : Edges n}

lemma newCommon (hs : Sparse G F) {x y} (h : s(x,y) ∈ F) : W (aug G F) x y ⊆ W G x y := by
  intro z
  rw [memW, memW]
  exact fun ⟨hx, hy⟩ => ⟨Or.resolve_right hx fun hz => hs x y z h hz.1 hy,
    Or.resolve_right hy fun hz => hs y x z (Sym2.eq_swap ▸ h) hz.1 hx⟩

-- A newly acquired common neighbor determines a packed edge using the old edge.
lemma witness (hs : Sparse G F) {x y z} (h : G.Adj x y) (hz : z ∈ W (aug G F) x y)
    (hn : z ∉ W G x y) :
    ∃ a, (∀ w ∈ W (aug G F) x y, a ≠ w) ∧ s(a,z) ∈ F ∧ (x,y) ∈ supp G s(a,z) := by
  rw [memW] at hz hn
  have hold : (aug G F).Adj x y := .inl h
  by_cases hx : G.Adj x z
  · have hf := (Or.resolve_left hz.2 fun hy => hn ⟨hx, hy⟩).1
    exact ⟨y, fun w hw => ((memW _).mp hw).2.ne, hf, (inSupp G).mpr (.inr
      ⟨newCommon hs hf ((memW _).mpr ⟨hold.symm, hz.1.symm⟩), Sym2.mem_mk_left _ _⟩)⟩
  · have hf := (Or.resolve_left hz.1 hx).1
    exact ⟨x, fun w hw => ((memW _).mp hw).1.ne, hf, (inSupp G).mpr (.inl
      ⟨Sym2.mem_mk_left _ _, newCommon hs hf ((memW _).mpr ⟨hold, hz.2.symm⟩)⟩)⟩

lemma small {k : ℕ} (hk : 0 < k) (L : Finset (Fin n))
    (hdeg : ∀ x ∈ L, (L.filter (G.Adj x)).card < k)
    (hi : ∀ I ⊆ L, (∀ x ∈ I, ∀ y ∈ I, G.Adj x y → x = y) → I.card < m) : L.card < m * k := by
  obtain ⟨I, hs, hind, hdom⟩ := pack L G.Adj fun _ _ h => h.symm
  have hcov : L ⊆ I.biUnion fun x => insert x (L.filter (G.Adj x)) := by
    intro x hx
    obtain ⟨y, hy, h⟩ := hdom x hx
    exact mem_biUnion.mpr ⟨y, hy, mem_insert.mpr (h.imp_right fun h => mem_filter.mpr ⟨hx, h.symm⟩)⟩
  exact ((card_le_card hcov).trans (card_biUnion_le_card_mul I _ k fun x hx =>
    (card_insert_le _ _).trans (hdeg x (hs hx)))).trans_lt (Nat.mul_lt_mul_of_pos_right (hi I hs hind) hk)

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_i_R3.H2 := by
  intro r m n hr hm G hl ht
  obtain ⟨P, hsub, hd, hdom⟩ := pack (univ.filter (eligible G r))
    (fun e f => ∃ p ∈ supp G e, p ∈ supp G f) fun _ _ ⟨p, h, h'⟩ => ⟨p, h', h⟩
  have hp e (he : e ∈ P) : eligible G r e := (mem_filter.mp (hsub he)).2
  -- No m packed nonedges form a sparse family: adding them would pass the threshold at r + 1.
  have forbidden : ∀ F ⊆ P, Sparse G F → F.card < m := by
    intro F hF hs
    by_contra! h
    have key : ∀ e ∈ (aug G F).edgeFinset,
        ((aug G F).trianglesContaining e).Nonempty ∧ ((aug G F).trianglesContaining e).card ≤ r := by
      rintro ⟨x, y⟩ he
      have h : (aug G F).Adj x y := mem_edgeFinset.mp he
      have mono : W G x y ⊆ W (aug G F) x y := fun z => by simp only [memW]; exact .imp .inl .inl
      have : 1 ≤ (W G x y).card ∧ (W (aug G F) x y).card ≤ r := by
        rcases id h with ho | ⟨hn, -⟩
        · refine ⟨(hl _ _ ho).1, (card_le_card_sdiff_add_card (t := W G x y)).trans ?_⟩
          have : (W (aug G F) x y \ W G x y).card ≤ 1 := card_le_one.mpr fun z hz w hw => by
            rw [mem_sdiff] at hz hw
            obtain ⟨a, ha, he, hp₁⟩ := witness hs ho hz.1 hz.2
            obtain ⟨b, -, hf, hp₂⟩ := witness hs ho hw.1 hw.2
            rcases Sym2.eq_iff.mp (hd _ (hF he) _ (hF hf) ⟨_, hp₁, hp₂⟩) with h | h
            exacts [h.2, (ha w hw.1 h.1).elim]
          have : (W G x y).card < r := (hl _ _ ho).2
          omega
        · exact ⟨(hp _ (hF hn)).2.2.1, (card_le_card (newCommon hs hn)).trans (hp _ (hF hn)).2.2.2⟩
      rw [triangles _ h]
      exact ⟨((card_pos.mp this.1).mono mono).image _, card_image_le.trans this.2⟩
    have hsize : Erdos600.eFunction n (r + 1) ≤ (aug G F).edgeFinset.card := by
      refine ht.trans ((Nat.add_le_add_left h _).trans ?_)
      rw [← card_union_of_disjoint (disjoint_left.mpr fun e he hf =>
        (hp e (hF hf)).2.1 (mem_edgeFinset.mp he))]
      exact card_le_card (union_subset (edgeFinset_mono le_sup_left) fun e he =>
        mem_edgeFinset.mpr (by simp [aug, he, (hp e (hF he)).1]))
    obtain ⟨e, he, hbig⟩ := Nat.sInf_mem (s := {e | Erdos600.Erdos600Prop n e (r+1)})
      ⟨_, fun H hh => absurd (card_le_univ H.edgeFinset) (Nat.not_le.mpr hh)⟩
      (aug G F) hsize fun e he => (key e he).1
    exact Nat.not_succ_le_self _ (hbig.trans (key e he).2)
  -- Degrees in the packing are bounded, since independent leaves give a sparse star.
  let L v := univ.filter fun x => s(v,x) ∈ P
  have degree v : (L v).card ≤ r * m^2 := by
    have star : ∀ I ⊆ L v, (∀ x ∈ I, ∀ y ∈ I, G.Adj x y → x = y) → I.card < m := by
      intro I hi hind
      have hv x (hx : x ∈ I) : v ≠ x := (hp _ (mem_filter.mp (hi hx)).2).1
      have shape a b (he : s(a,b) ∈ I.map (Sym2.mkEmbedding v)) :
          v = a ∧ b ∈ I ∨ v = b ∧ a ∈ I := by
        obtain ⟨w, hw, he⟩ := mem_map.mp he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hw]
      refine (card_map (Sym2.mkEmbedding v)).symm.trans_lt (forbidden _
        (forall_mem_map.mpr fun x hx => (mem_filter.mp (hi hx)).2) fun x y z hxy hxz hyz => ?_)
      rcases shape _ _ hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · rcases shape _ _ hxz with ⟨-, hz⟩ | ⟨-, hx⟩
        · rcases id hyz with ho | ⟨hn, -⟩
          · exact hyz.ne (hind _ hy _ hz ho)
          · rcases shape _ _ hn with ⟨h, -⟩ | ⟨h, -⟩
            exacts [hv _ hy h, hv _ hz h]
        · exact hv _ hx rfl
      · rcases shape _ _ hxz with ⟨h, -⟩ | ⟨rfl, -⟩
        exacts [hv _ hx h, hyz.ne rfl]
    have hdeg : ∀ x ∈ L v, ((L v).filter (G.Adj x)).card < m * r := fun x _ =>
      small (by omega) _ (fun y hy => (card_le_card (t := W G x y) fun z => by
          simp +contextual [W]).trans_lt (hl x y (mem_filter.mp hy).2).2)
        fun I hs => star I (hs.trans (filter_subset _ _))
    exact (small (by positivity) _ hdeg star).le.trans_eq (by ring)
  -- The endpoints of a maximal matching cover every packed edge.
  have packing : P.card ≤ 2 * r * m^3 := by
    obtain ⟨M, hM, hmatch, hcover⟩ :=
      pack P (fun e f => ∃ x, x ∈ e ∧ x ∈ f) fun _ _ ⟨x, h, h'⟩ => ⟨x, h', h⟩
    have hm' : M.card < m := forbidden M hM fun x y z he hf h =>
      h.ne (Sym2.congr_right.mp (hmatch _ he _ hf ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩))
    have hcov : P ⊆ (M.biUnion Sym2.toFinset).biUnion fun v => (L v).image fun x => s(v,x) := by
      intro e he
      obtain ⟨f, hf, h⟩ := hcover e he
      obtain ⟨x, hxe, hxf⟩ : ∃ x, x ∈ e ∧ x ∈ f := by
        rcases h with rfl | h
        exacts [⟨_, e.out_fst_mem, e.out_fst_mem⟩, h]
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨f, hf, Sym2.mem_toFinset.mpr hxf⟩,
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he⟩)⟩
    exact (card_le_card hcov).trans <| (card_biUnion_le_card_mul _ _ _ fun v _ =>
      card_image_le.trans (degree v)).trans <| (Nat.mul_le_mul_right _ <|
        (card_biUnion_le_card_mul M _ 2 fun e _ => by rw [Sym2.card_toFinset]; split <;> omega).trans <|
          Nat.mul_le_mul_right _ hm'.le).trans_eq (by ring)
  refine ⟨P.biUnion (supp G), ?_, fun x y hxy hn hlo hhi => ?_⟩
  · refine (card_biUnion_le_card_mul P _ (4*r) fun e he => (card_union_le _ _).trans ?_).trans
      ((Nat.mul_le_mul_right _ packing).trans_eq (by ring))
    rw [card_product, card_product, Sym2.card_toFinset_of_not_isDiag e (hp e he).1]
    have := (hp e he).2.2.2
    omega
  obtain ⟨f, hf, h⟩ := hdom s(x,y) (mem_filter.mpr ⟨mem_univ _, hxy, hn, hlo, hhi⟩)
  obtain ⟨a, z, ha, hz, hfz⟩ : ∃ a z, a ∈ s(x,y) ∧ z ∈ W G x y ∧ (a,z) ∈ supp G f := by
    rcases h with rfl | ⟨⟨a,b⟩, hab, hf'⟩
    · obtain ⟨z, hz⟩ := card_pos.mp hlo
      exact ⟨x, z, Sym2.mem_mk_left _ _, hz, (inSupp G).mpr (.inl ⟨Sym2.mem_mk_left _ _, hz⟩)⟩
    · rcases (inSupp G).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      exacts [⟨a, b, ha, hb, hf'⟩, ⟨b, a, hb, ha, by rw [inSupp] at hf' ⊢; tauto⟩]
  have hw : (a,z) ∈ P.biUnion (supp G) := mem_biUnion.mpr ⟨f, hf, hfz⟩
  exact ⟨z, hz, by rcases Sym2.mem_iff.mp ha with rfl | rfl <;> tauto⟩

end

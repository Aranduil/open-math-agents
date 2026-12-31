import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Proof of `P.H2.R1.H4.R1.H3.R1.H2` (General Paired-7 `m ∈ {12, 13}` Cases)
-/

namespace E19H2H4H3Shared

open private Point Block Space TSet PSet deg Linear G11 V11 nb
  Compatible Compatible.mk Compatible.pairs Compatible.matching Compatible.avoids Compatible.unique
  Absorbed Colorable BaseHyp BaseHyp.size BaseHyp.linear BaseHyp.covers BaseHyp.maxSize
  BaseHyp.cone BaseHyp.supp BaseHyp.m_ge12 BaseHyp.m_le13 RigidCase
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

open Finset
open scoped Classical

/- ## Section 9: Assignment Maximizer (`cone_tiebreaker_forest`) and Cone-Cover Helpers -/

private abbrev Entry := Block × Fin 7
private abbrev Assign := Finset Entry
private def edgesA (A : Assign) : Space := A.image Prod.fst
private def toN (A : Assign) (i : Fin 7) : Space := (A.filter fun p => p.2 = i).image Prod.fst
private def conePts (v₀ : Point) (A : Assign) : Block :=
  univ.filter fun u => ∃ i : Fin 7, ({v₀, u}, i) ∈ A

private def Valid (L : Space) (c : ↑(TSet L) → Fin 7) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ PSet L ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def usedA (L : Space) (c : ↑(TSet L) → Fin 7) (A : Assign) (x : Point) : Finset (Fin 7) :=
  ((TSet L).attach.filter fun T => x ∈ T.1).image c ∪ (A.filter fun p => x ∈ p.1).image Prod.snd

private def freeA (L : Space) (c : ↑(TSet L) → Fin 7) (A : Assign) (x : Point) : Finset (Fin 7) :=
  univ \ usedA L c A x

private lemma absorbed_toN (A : Assign) : Absorbed (toN A) = edgesA A := by
  ext e; simp only [Absorbed, toN, edgesA, mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
  constructor
  · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩

private lemma valid_to_compatible {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hA : Valid L c A) : Compatible L c (toN A) := by
  refine Compatible.mk ?_ ?_ ?_ ?_
  · intro i e he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact (hA.1 p (mem_filter.mp hp).1).1
  · intro i e1 he1 e2 he2 hne
    obtain ⟨p1, hp1, rfl⟩ := mem_image.mp he1; obtain ⟨p2, hp2, rfl⟩ := mem_image.mp he2
    have h1 := mem_filter.mp hp1; have h2 := mem_filter.mp hp2
    exact (hA.2 p1 h1.1 p2 h2.1 (fun h => hne (congrArg Prod.fst h))).2 (h1.2.trans h2.2.symm)
  · intro T e he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).2 T (mem_filter.mp hp).2.symm
  · intro i j hij; rw [disjoint_left]; intro e he1 he2
    obtain ⟨p1, hp1, rfl⟩ := mem_image.mp he1; obtain ⟨p2, hp2, heq⟩ := mem_image.mp he2
    have h1 := mem_filter.mp hp1; have h2 := mem_filter.mp hp2
    have hpne : p1 ≠ p2 := fun h => hij (h1.2.symm.trans ((congrArg Prod.snd h).trans h2.2))
    exact (hA.2 p1 h1.1 p2 h2.1 hpne).1 heq.symm

private lemma valid_sub {L : Space} {c : ↑(TSet L) → Fin 7} {A D : Assign}
    (hA : Valid L c A) (hDA : D ⊆ A) : Valid L c D :=
  ⟨fun p hp => hA.1 p (hDA hp), fun p hp q hq => hA.2 p (hDA hp) q (hDA hq)⟩

private lemma valid_ins {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hA : Valid L c A) {e : Block} {i : Fin 7} (he : e ∈ PSet L)
    (hnot : e ∉ edgesA A) (hfree : ∀ x ∈ e, i ∈ freeA L c A x) :
    Valid L c (insert (e, i) A) := by
  have hnused : ∀ x ∈ e, i ∉ usedA L c A x := fun x hx => (mem_sdiff.mp (hfree x hx)).2
  refine ⟨?_, ?_⟩
  · intro p hp; rcases mem_insert.mp hp with rfl | hpA
    · refine ⟨he, fun T hT => disjoint_left.mpr fun x hxT hxe => ?_⟩
      exact hnused x hxe (mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hxT⟩, hT⟩))
    · exact hA.1 p hpA
  · intro p hp q hq hpq
    have hnew : ∀ r ∈ A, e ≠ r.1 ∧ (i = r.2 → Disjoint e r.1) := fun r hr =>
      ⟨fun h => hnot (mem_image.mpr ⟨r, hr, h.symm⟩), fun hi => disjoint_left.mpr fun x hxe hxr =>
        hnused x hxe (mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, hxr⟩, hi.symm⟩))⟩
    rcases mem_insert.mp hp with rfl | hpA <;> rcases mem_insert.mp hq with rfl | hqA
    · exact absurd rfl hpq
    · exact hnew q hqA
    · have h := hnew p hpA; exact ⟨h.1.symm, fun hi => (h.2 hi.symm).symm⟩
    · exact hA.2 p hpA q hqA hpq

private lemma edgesA_sub_PSet {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hA : Valid L c A) : edgesA A ⊆ PSet L := fun _ he => by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact (hA.1 p hp).1

private lemma deg_edgesA_eq {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hA : Valid L c A) (x : Point) :
    deg (edgesA A) x = (A.filter fun p => x ∈ p.1).card := by
  have heq : (edgesA A).filter (fun e => x ∈ e) = (A.filter fun p => x ∈ p.1).image Prod.fst := by
    ext e; simp only [edgesA, mem_filter, mem_image]
    exact ⟨fun ⟨⟨p, hp, hpe⟩, hxe⟩ => ⟨p, ⟨hp, hpe ▸ hxe⟩, hpe⟩,
      fun ⟨p, ⟨hp, hxp⟩, hpe⟩ => ⟨⟨p, hp, hpe⟩, hpe ▸ hxp⟩⟩
  rw [deg, heq, card_image_of_injOn]
  intro p hp q hq hpe; by_contra hne
  exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 hpe

private lemma usedA_card {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hc : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hA : Valid L c A) (x : Point) :
    (usedA L c A x).card = deg (TSet L) x + deg (edgesA A) x := by
  have h1 : (((TSet L).attach.filter fun T => x ∈ T.1).image c).card = deg (TSet L) x := by
    rw [card_image_of_injOn]
    · refine card_bij (fun T _ => T.1) (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
        (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
    · intro a ha b hb heq; by_contra hne
      exact hc a b hne ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
  have h2 : ((A.filter fun p => x ∈ p.1).image Prod.snd).card = deg (edgesA A) x := by
    rw [deg_edgesA_eq hA x, card_image_of_injOn]
    intro p hp q hq heq; by_contra hne
    exact disjoint_left.mp ((hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).2 heq)
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  rw [usedA, card_union_of_disjoint, h1, h2]
  rw [disjoint_left]; intro i hi1 hi2
  obtain ⟨T, hT, hTi⟩ := mem_image.mp hi1; obtain ⟨p, hp, hpi⟩ := mem_image.mp hi2
  exact disjoint_left.mp ((hA.1 p (mem_filter.mp hp).1).2 T (hTi.trans hpi.symm))
    (mem_filter.mp hT).2 (mem_filter.mp hp).2

private lemma freeA_card {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hc : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hA : Valid L c A) (x : Point) :
    (freeA L c A x).card = 7 - (deg (TSet L) x + deg (edgesA A) x) := by
  rw [freeA, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, usedA_card hc hA x]

private lemma deg_sdiff_add_edgesA {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hA : Valid L c A) (v : Point) :
    deg (PSet L \ edgesA A) v + deg (edgesA A) v = deg (PSet L) v := by
  have hsp := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) (edgesA_sub_PSet hA))
  have heq : (PSet L).filter (fun e => v ∈ e) \ (edgesA A).filter (fun e => v ∈ e) =
      (PSet L \ edgesA A).filter (fun e => v ∈ e) := by ext e; simp only [mem_filter, mem_sdiff]; tauto
  rw [heq] at hsp; exact hsp

private lemma edgesA_erase {L : Space} {c : ↑(TSet L) → Fin 7} {A : Assign}
    (hA : Valid L c A) {p : Entry} (hp : p ∈ A) :
    edgesA (A.erase p) = (edgesA A).erase p.1 := by
  ext e; simp only [edgesA, mem_image, mem_erase]
  constructor
  · rintro ⟨q, ⟨hqne, hqA⟩, rfl⟩
    exact ⟨(hA.2 q hqA p hp hqne).1, q, hqA, rfl⟩
  · rintro ⟨hne, q, hqA, rfl⟩
    exact ⟨q, ⟨fun h => hne (congrArg Prod.fst h), hqA⟩, rfl⟩

private lemma deg_sdiff_mono {L E1 E2 : Space} (h : E1 ⊆ E2) (v : Point) :
    deg (PSet L \ E2) v ≤ deg (PSet L \ E1) v :=
  card_le_card (filter_subset_filter _ (sdiff_subset_sdiff Subset.rfl h))

private lemma deg_erase_edge {E : Space} {e : Block} (he : e ∈ E) (v : Point) :
    deg (E.erase e) v = if v ∈ e then deg E v - 1 else deg E v := by
  split_ifs with hv
  · have : (E.erase e).filter (fun a => v ∈ a) = (E.filter fun a => v ∈ a).erase e := by
      ext a; simp only [mem_filter, mem_erase]; tauto
    rw [deg, this, card_erase_of_mem (mem_filter.mpr ⟨he, hv⟩)]
  · have : (E.erase e).filter (fun a => v ∈ a) = E.filter fun a => v ∈ a := by
      ext a; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, ha⟩, hva⟩ => ⟨ha, hva⟩, fun ⟨ha, hva⟩ => ⟨⟨fun h => hv (h ▸ hva), ha⟩, hva⟩⟩
    rw [deg, this]

private lemma deg_insert_edge {E : Space} {e : Block} (he : e ∉ E) (v : Point) :
    deg (insert e E) v = if v ∈ e then deg E v + 1 else deg E v := by
  split_ifs with hv
  · have : (insert e E).filter (fun a => v ∈ a) = insert e (E.filter fun a => v ∈ a) := by
      ext a; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨rfl | ha, hva⟩; exact Or.inl rfl; exact Or.inr ⟨ha, hva⟩
      · rintro (rfl | ⟨ha, hva⟩); exact ⟨Or.inl rfl, hv⟩; exact ⟨Or.inr ha, hva⟩
    rw [deg, this, card_insert_of_notMem (fun h => he (mem_filter.mp h).1)]
  · have : (insert e E).filter (fun a => v ∈ a) = E.filter fun a => v ∈ a := by
      ext a; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hva⟩ => ⟨h.resolve_left (fun heq => hv (heq ▸ hva)), hva⟩, fun ⟨ha, hva⟩ => ⟨Or.inr ha, hva⟩⟩
    rw [deg, this]

set_option maxHeartbeats 1200000 in
/-- Universal cone-tiebreaker maximizer for paired 7-colorings (`|R| ≤ 4`, `|R₁| ≤ 1`, or `R = (1, 1)` with `{u₁, u₂} ∈ PSet L`). -/
private lemma cone_tiebreaker_forest {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (A₀ M₀ : Assign)
    (hM₀_sub : M₀ ⊆ A₀) (hM₀_nocone : ∀ p ∈ M₀, v₀ ∉ p.1)
    (hA₀_valid : Valid L c A₀)
    (hA₀_cone : ∀ i : Fin 7, ∃ u : Point, ({v₀, u}, i) ∈ A₀)
    (hA₀_deg : ∀ v : Point, deg (PSet L \ edgesA A₀) v ≤ 5)
    (hR_le4 : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card ≤ 4)
    (hsupp11 : ∀ v ∈ V11 v₀, 1 ≤ deg (TSet L) v)
    (hR_case :
      let R := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
      let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
      (R₁.card ≤ 1 ∧ (R.card = 4 → R₁ = ∅) ∧
        (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M₀).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1)) ∨
      (R.card = 2 ∧ M₀ = ∅ ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L)) :
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B := by
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change (R₁.card ≤ 1 ∧ (R.card = 4 → R₁ = ∅) ∧
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M₀).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1)) ∨
    (R.card = 2 ∧ M₀ = ∅ ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L) at hR_case
  have hd0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let Feas (A : Assign) : Prop :=
    Valid L c A ∧ M₀ ⊆ A ∧ (∀ i : Fin 7, ∃ u : Point, ({v₀, u}, i) ∈ A) ∧
    (∀ v : Point, deg (PSet L \ edgesA A) v ≤ 5)
  let score (A : Assign) : ℕ := 16 * A.card + (R.filter fun u => u ∈ conePts v₀ A).card
  let AllA : Finset Assign := (PSet L ×ˢ (univ : Finset (Fin 7))).powerset
  have hsub_All : ∀ A', Valid L c A' → A' ∈ AllA := fun A' hV =>
    mem_powerset.mpr fun p hp => mem_product.mpr ⟨(hV.1 p hp).1, mem_univ _⟩
  let Sfeas : Finset Assign := AllA.filter Feas
  have hA₀_mem : A₀ ∈ Sfeas := mem_filter.mpr ⟨hsub_All A₀ hA₀_valid, hA₀_valid, hM₀_sub, hA₀_cone, hA₀_deg⟩
  obtain ⟨A, hA_mem, hA_max⟩ := exists_max_image Sfeas score ⟨A₀, hA₀_mem⟩
  obtain ⟨hA_val, hM₀A, hA_cone, hA_deg⟩ := (mem_filter.mp hA_mem).2
  let E : Space := PSet L \ edgesA A
  have hE_sp (v : Point) : deg E v + deg (edgesA A) v = deg (PSet L) v := deg_sdiff_add_edgesA hA_val v
  have hA_degE (v : Point) : deg E v ≤ 5 := hA_deg v
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
  have hscore_le : ∀ A', Feas A' → score A' ≤ score A := fun A' hF =>
    hA_max A' (mem_filter.mpr ⟨hsub_All A' hF.1, hF⟩)
  -- Helper: cone edge uniqueness at v₀
  have hcone_inj : ∀ u1 i1 u2 i2, ({v₀, u1}, i1) ∈ A → ({v₀, u2}, i2) ∈ A →
      (i1 = i2 → u1 = u2) ∧ (u1 = u2 → i1 = i2) := by
    intro u1 i1 u2 i2 h1 h2
    have hu1 : u1 ≠ v₀ := fun h => by
      have hc := (mem_filter.mp (hA_val.1 _ h1).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
    have hu2 : u2 ≠ v₀ := fun h => by
      have hc := (mem_filter.mp (hA_val.1 _ h2).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
    constructor
    · intro hi; by_contra hne
      have hpne : (({v₀, u1} : Block), i1) ≠ ({v₀, u2}, i2) := fun h =>
        hne (insert_inj' hu1 (congrArg Prod.fst h))
      exact disjoint_left.mp ((hA_val.2 _ h1 _ h2 hpne).2 hi) (mem_insert_self v₀ _) (mem_insert_self v₀ _)
    · intro hu; subst hu; by_contra hi
      have hpne : (({v₀, u1} : Block), i1) ≠ ({v₀, u1}, i2) := fun h => hi (congrArg Prod.snd h)
      exact (hA_val.2 _ h1 _ h2 hpne).1 rfl
  -- v₀ has deg E v₀ ≤ 4 (since it has 7 cone edges in A)
  have hdeg_v0 : deg E v₀ ≤ 4 := by
    have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v₀
    have hsp := hE_sp v₀
    have h7 : 7 ≤ deg (edgesA A) v₀ := by
      let f : Fin 7 → Block := fun i => {v₀, Classical.choose (hA_cone i)}
      have hinj : Function.Injective f := fun i j hij => by
        have hi := Classical.choose_spec (hA_cone i)
        have hj := Classical.choose_spec (hA_cone j)
        have hui : Classical.choose (hA_cone i) ≠ v₀ := fun h => by
          have hc := (mem_filter.mp (hA_val.1 _ hi).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
        exact (hcone_inj _ i _ j hi hj).2 (insert_inj' hui hij)
      have hsub : (univ : Finset (Fin 7)).image f ⊆ (edgesA A).filter fun e => v₀ ∈ e := by
        intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_image.mpr ⟨_, Classical.choose_spec (hA_cone i), rfl⟩, by simp [f]⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hc; exact hc
    omega
  -- Move 1 (No-Add): adjacent vertices in E have disjoint free color sets
  have hno_add : ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → Disjoint (freeA L c A u) (freeA L c A v) := by
    intro e heE u hue v hve huv
    rw [disjoint_left]; intro i hiu hiv
    have he2 := hE2 e heE
    have he_eq : e = {u, v} := (eq_of_subset_of_card_le (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [card_pair huv, he2])).symm
    have hfree_e : ∀ x ∈ e, i ∈ freeA L c A x := fun x hx => by
      rw [he_eq] at hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    let A' : Assign := insert (e, i) A
    have hnotA : (e, i) ∉ A := fun hm => (mem_sdiff.mp heE).2 (mem_image.mpr ⟨(e, i), hm, rfl⟩)
    have hval' : Valid L c A' := valid_ins hA_val (mem_sdiff.mp heE).1 (mem_sdiff.mp heE).2 hfree_e
    have hF' : Feas A' := ⟨hval', hM₀A.trans (subset_insert _ _), fun j => by
      obtain ⟨w, hw⟩ := hA_cone j; exact ⟨w, mem_insert_of_mem hw⟩, fun w =>
      (deg_sdiff_mono (image_subset_image (subset_insert _ _)) w).trans (hA_deg w)⟩
    have hle := hscore_le A' hF'
    have hsub_cone : R.filter (fun w => w ∈ conePts v₀ A) ⊆ R.filter (fun w => w ∈ conePts v₀ A') := by
      intro w hw; obtain ⟨hwR, hwc⟩ := mem_filter.mp hw
      obtain ⟨j, hj⟩ := (mem_filter.mp hwc).2
      exact mem_filter.mpr ⟨hwR, mem_filter.mpr ⟨mem_univ _, j, mem_insert_of_mem hj⟩⟩
    have hc1 := card_le_card hsub_cone
    have hcard' : A'.card = A.card + 1 := card_insert_of_notMem hnotA
    dsimp only [score] at hle; omega
  -- Helper: deg of vertex after erasing p ∈ A and inserting edges
  have hdeg_swap1 : ∀ p ∈ A, ∀ e' ∈ PSet L, e' ∉ edgesA (A.erase p) → ∀ v : Point,
      deg (PSet L \ edgesA (insert (e', p.2) (A.erase p))) v + (if v ∈ e' then 1 else 0) =
      deg E v + (if v ∈ p.1 then 1 else 0) := by
    intro p hp e' he'P he'not v
    have hval_er := valid_sub hA_val (erase_subset p A)
    have hE_er : edgesA (A.erase p) = (edgesA A).erase p.1 := edgesA_erase hA_val hp
    have hpe : p.1 ∈ edgesA A := mem_image.mpr ⟨p, hp, rfl⟩
    have hsp1 := hE_sp v
    have hsub' : insert e' (edgesA (A.erase p)) ⊆ PSet L :=
      insert_subset he'P (edgesA_sub_PSet hval_er)
    have hsp2 : deg (PSet L \ insert e' (edgesA (A.erase p))) v + deg (insert e' (edgesA (A.erase p))) v = deg (PSet L) v := by
      have hs := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => v ∈ e) hsub')
      have heq : (PSet L).filter (fun e => v ∈ e) \ (insert e' (edgesA (A.erase p))).filter (fun e => v ∈ e) =
          (PSet L \ insert e' (edgesA (A.erase p))).filter (fun e => v ∈ e) := by
        ext a; simp only [mem_filter, mem_sdiff]; tauto
      rw [heq] at hs; exact hs
    have himg : edgesA (insert (e', p.2) (A.erase p)) = insert e' (edgesA (A.erase p)) := by
      simp [edgesA]
    rw [himg]
    have hd_ins := deg_insert_edge he'not v
    have hd_er := deg_erase_edge hpe v
    have hge : v ∈ p.1 → 1 ≤ deg (edgesA A) v := fun hv => card_pos.mpr ⟨p.1, mem_filter.mpr ⟨hpe, hv⟩⟩
    rw [hE_er] at hd_ins hsp2 ⊢
    by_cases hv1 : v ∈ e' <;> by_cases hv2 : v ∈ p.1
    · rw [if_pos hv1] at hd_ins ⊢; rw [if_pos hv2] at hd_er ⊢; have := hge hv2; omega
    · rw [if_pos hv1] at hd_ins ⊢; rw [if_neg hv2] at hd_er ⊢; omega
    · rw [if_neg hv1] at hd_ins ⊢; rw [if_pos hv2] at hd_er ⊢; have := hge hv2; omega
    · rw [if_neg hv1] at hd_ins ⊢; rw [if_neg hv2] at hd_er ⊢; omega
  -- Move 2 (Cone-Tiebreaker): if u ∈ R \ conePts v₀ A and i ∈ freeA u, then conePt(i) ∈ R
  have hcone_tb : ∀ u ∈ R, u ∉ conePts v₀ A → ∀ i ∈ freeA L c A u, ∀ w : Point,
      ({v₀, w}, i) ∈ A → w ∈ R := by
    intro u huR hunot i hiu w hwi
    by_contra hwnotR
    have huv0 : u ≠ v₀ := (mem_erase.mp (mem_filter.mp huR).1).1
    have hwv0 : w ≠ v₀ := fun h => by
      have hc := (mem_filter.mp (hA_val.1 _ hwi).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
    have hw_degT : 3 ≤ deg (TSet L) w := by
      by_contra hlt; exact hwnotR (mem_filter.mpr ⟨mem_erase.mpr ⟨hwv0, mem_univ w⟩, by omega⟩)
    have hw_degE : deg E w ≤ 4 := by
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax w
      have hsp := hE_sp w
      have h1 : 1 ≤ deg (edgesA A) w := card_pos.mpr ⟨{v₀, w}, mem_filter.mpr ⟨mem_image.mpr ⟨_, hwi, rfl⟩, by simp⟩⟩
      omega
    have heu_P : ({v₀, u} : Block) ∈ PSet L := cone_pair_mem hsize hlin hcov hd0 huv0
    have heu_not : ({v₀, u} : Block) ∉ edgesA A := by
      intro hm; obtain ⟨q, hqA, hqe⟩ := mem_image.mp hm
      exact hunot (mem_filter.mpr ⟨mem_univ _, q.2, hqe ▸ hqA⟩)
    let A1 : Assign := A.erase ({v₀, w}, i)
    let A' : Assign := insert ({v₀, u}, i) A1
    have hval1 : Valid L c A1 := valid_sub hA_val (erase_subset _ _)
    have heu_not1 : ({v₀, u} : Block) ∉ edgesA A1 := fun hm => heu_not (image_subset_image (erase_subset _ _) hm)
    have hfree_v0 : i ∈ freeA L c A1 v₀ := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      rcases mem_union.mp hm with ht | hp
      · obtain ⟨T, hT, _⟩ := mem_image.mp ht
        have := hv₀ T.1 (mem_filter.mp T.2).1 (mem_filter.mp hT).2
        have := triple_card_eq3 hmax T.2; omega
      · obtain ⟨q, hq, hqi⟩ := mem_image.mp hp
        obtain ⟨hq1, hv0q⟩ := mem_filter.mp hq
        obtain ⟨hqne, hqA⟩ := mem_erase.mp hq1
        exact disjoint_left.mp ((hA_val.2 _ hqA _ hwi hqne).2 hqi) hv0q (by simp)
    have hfree_u : i ∈ freeA L c A1 u := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hiu).2 ?_⟩
      rcases mem_union.mp hm with ht | hp
      · exact mem_union_left _ ht
      · exact mem_union_right _ (image_subset_image (filter_subset_filter _ (erase_subset _ _)) hp)
    have hval' : Valid L c A' := valid_ins hval1 heu_P heu_not1 fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hM₀' : M₀ ⊆ A' := fun q hq => mem_insert_of_mem (mem_erase.mpr
      ⟨fun heq => hM₀_nocone q hq (heq ▸ by simp), hM₀A hq⟩)
    have hcone' : ∀ j : Fin 7, ∃ x : Point, ({v₀, x}, j) ∈ A' := fun j => by
      by_cases hj : j = i
      · subst hj; exact ⟨u, mem_insert_self _ _⟩
      · obtain ⟨x, hx⟩ := hA_cone j
        exact ⟨x, mem_insert_of_mem (mem_erase.mpr ⟨fun h => hj (congrArg Prod.snd h), hx⟩)⟩
    have hdeg' : ∀ v : Point, deg (PSet L \ edgesA A') v ≤ 5 := fun v => by
      have hsw := hdeg_swap1 ({v₀, w}, i) hwi ({v₀, u}) heu_P heu_not1 v
      change deg (PSet L \ edgesA A') v + _ = _ at hsw
      by_cases hvw : v = w
      · subst hvw; simp at hsw; omega
      · by_cases hvv0 : v = v₀
        · subst hvv0; simp at hsw; omega
        · have hv_not : v ∉ ({v₀, w} : Block) := by simp [hvw, hvv0]
          rw [if_neg hv_not] at hsw; have := hA_degE v; omega
    have hcard' : A'.card = A.card := by
      rw [card_insert_of_notMem (fun hm => heu_not1 (mem_image.mpr ⟨_, hm, rfl⟩)),
        card_erase_of_mem hwi]
      have hpos : 1 ≤ A.card := card_pos.mpr ⟨_, hwi⟩; omega
    have hcone_sub : insert u (R.filter fun x => x ∈ conePts v₀ A) ⊆ R.filter fun x => x ∈ conePts v₀ A' := by
      intro x hx; rcases mem_insert.mp hx with rfl | hxA
      · exact mem_filter.mpr ⟨huR, mem_filter.mpr ⟨mem_univ _, i, mem_insert_self _ _⟩⟩
      · obtain ⟨hxR, hxc⟩ := mem_filter.mp hxA
        obtain ⟨j, hj⟩ := (mem_filter.mp hxc).2
        have hjne : ({v₀, x}, j) ≠ ({v₀, w}, i) := fun h => by
          have : x = w := insert_inj' (mem_erase.mp (mem_filter.mp hxR).1).1 (congrArg Prod.fst h)
          exact hwnotR (this ▸ hxR)
        exact mem_filter.mpr ⟨hxR, mem_filter.mpr ⟨mem_univ _, j, mem_insert_of_mem (mem_erase.mpr ⟨hjne, hj⟩)⟩⟩
    have hlt : (R.filter fun u => u ∈ conePts v₀ A).card < (R.filter fun u => u ∈ conePts v₀ A').card := by
      have hcard_le := card_le_card hcone_sub
      rw [card_insert_of_notMem (fun h => hunot (mem_filter.mp h).2)] at hcard_le
      change (R.filter fun u => u ∈ conePts v₀ A).card + 1 ≤ (R.filter fun u => u ∈ conePts v₀ A').card at hcard_le
      omega
    have hle := hscore_le A' ⟨hval', hM₀', hcone', hdeg'⟩
    dsimp only [score] at hle; omega
  -- Move 3 (Cone-Split): if z has deg (edgesA A) z = 0 (so z ∉ conePts), ({v₀, u}, i) ∈ A,
  -- v ∉ {v₀, u, z}, {u, v} ∈ E, and i ∈ freeA z, then i ∉ freeA v
  have hcone_split : ∀ z : Point, z ≠ v₀ → deg (edgesA A) z = 0 →
      ∀ u i, ({v₀, u}, i) ∈ A → ∀ v : Point, v ≠ v₀ → v ≠ u → v ≠ z →
      ({u, v} : Block) ∈ E → i ∈ freeA L c A z → i ∉ freeA L c A v := by
    intro z hzv0 hdz u i hui v hvv0 hvu hvz huvE hiz hiv
    have huv0 : u ≠ v₀ := fun h => by
      have hc := (mem_filter.mp (hA_val.1 _ hui).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
    have hzu : z ≠ u := fun h => by
      have : 1 ≤ deg (edgesA A) z := card_pos.mpr ⟨{v₀, u}, mem_filter.mpr ⟨mem_image.mpr ⟨_, hui, rfl⟩, by simp [h]⟩⟩
      omega
    have hez_P : ({v₀, z} : Block) ∈ PSet L := cone_pair_mem hsize hlin hcov hd0 hzv0
    have hez_not : ({v₀, z} : Block) ∉ edgesA A := fun hm => by
      have : 1 ≤ deg (edgesA A) z := card_pos.mpr ⟨{v₀, z}, mem_filter.mpr ⟨hm, by simp⟩⟩; omega
    let A1 : Assign := A.erase ({v₀, u}, i)
    let A2 : Assign := insert ({v₀, z}, i) A1
    let A' : Assign := insert ({u, v}, i) A2
    have hval1 : Valid L c A1 := valid_sub hA_val (erase_subset _ _)
    have hez_not1 : ({v₀, z} : Block) ∉ edgesA A1 := fun hm => hez_not (image_subset_image (erase_subset _ _) hm)
    have hfree1_of_er : ∀ x : Point, i ∈ freeA L c A x → i ∈ freeA L c A1 x := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx).2 (by
        rcases mem_union.mp hm with ht | hp
        · exact mem_union_left _ ht
        · exact mem_union_right _ (image_subset_image (filter_subset_filter _ (erase_subset _ _)) hp))⟩
    have hfree1_of_v0u : ∀ x ∈ ({v₀, u} : Block), i ∈ freeA L c A1 x := fun x hx => by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      rcases mem_union.mp hm with ht | hp
      · obtain ⟨T, hT, hTi⟩ := mem_image.mp ht
        exact disjoint_left.mp ((hA_val.1 _ hui).2 T hTi) (mem_filter.mp hT).2 hx
      · obtain ⟨q, hq, hqi⟩ := mem_image.mp hp
        obtain ⟨hq1, hxq⟩ := mem_filter.mp hq; obtain ⟨hqne, hqA⟩ := mem_erase.mp hq1
        exact disjoint_left.mp ((hA_val.2 _ hqA _ hui hqne).2 hqi) hxq hx
    have hval2 : Valid L c A2 := valid_ins hval1 hez_P hez_not1 fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx]; exact hfree1_of_v0u v₀ (by simp); exact hfree1_of_er z hiz
    have huv_not2 : ({u, v} : Block) ∉ edgesA A2 := by
      intro hm; simp only [A2, edgesA, image_insert, mem_insert] at hm
      rcases hm with heq | hm1
      · exact pair_ne_of_disj_pt huv0.symm hvv0.symm heq.symm
      · exact (mem_sdiff.mp huvE).2 (image_subset_image (erase_subset _ _) hm1)
    have hfree2_uv : ∀ x ∈ ({u, v} : Block), i ∈ freeA L c A2 x := fun x hx => by
      have hx_not_v0z : x ∉ ({v₀, z} : Block) := by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with hx | hx <;> rw [hx]; exact not_or.mpr ⟨huv0, hzu.symm⟩; exact not_or.mpr ⟨hvv0, hvz⟩
      have hx1 : i ∈ freeA L c A1 x := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]; exact hfree1_of_v0u u (by simp); exact hfree1_of_er v hiv
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx1).2 ?_⟩
      rcases mem_union.mp hm with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨q, hq, hqi⟩ := mem_image.mp hp
        obtain ⟨hq2, hxq⟩ := mem_filter.mp hq
        rcases mem_insert.mp hq2 with rfl | hq1
        · exact absurd hxq hx_not_v0z
        · exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq1, hxq⟩, hqi⟩)
    have hval' : Valid L c A' := valid_ins hval2 (mem_sdiff.mp huvE).1 huv_not2 hfree2_uv
    have hM₀' : M₀ ⊆ A' := fun q hq => mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨fun heq => hM₀_nocone q hq (heq ▸ by simp), hM₀A hq⟩))
    have hcone' : ∀ j : Fin 7, ∃ x : Point, ({v₀, x}, j) ∈ A' := fun j => by
      by_cases hj : j = i
      · subst hj; exact ⟨z, mem_insert_of_mem (mem_insert_self _ _)⟩
      · obtain ⟨x, hx⟩ := hA_cone j
        exact ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hj (congrArg Prod.snd h), hx⟩))⟩
    have hdeg' : ∀ x : Point, deg (PSet L \ edgesA A') x ≤ 5 := fun x => by
      have hsw := hdeg_swap1 ({v₀, u}, i) hui ({v₀, z}) hez_P hez_not1 x
      change deg (PSet L \ edgesA A2) x + _ = _ at hsw
      have hsp' : deg (PSet L \ edgesA A') x + (if x ∈ ({u, v} : Block) then 1 else 0) =
          deg (PSet L \ edgesA A2) x := by
        have hs2 := deg_sdiff_add_edgesA hval2 x
        have hs' := deg_sdiff_add_edgesA hval' x
        have himg' : edgesA A' = insert ({u, v} : Block) (edgesA A2) := by simp [A', edgesA]
        have heqd : deg (edgesA A') x = deg (insert ({u, v} : Block) (edgesA A2)) x := by rw [himg']
        have hd_i := deg_insert_edge huv_not2 x
        split_ifs at hd_i ⊢ <;> omega
      have hAx := hA_degE x
      by_cases hxu : x = u
      · subst hxu; simp at hsw hsp'; omega
      · by_cases hxv0 : x = v₀
        · subst hxv0; simp at hsw hsp'; omega
        · have hnot : x ∉ ({v₀, u} : Block) := by simp [hxu, hxv0]
          rw [if_neg hnot] at hsw; split_ifs at hsw hsp' <;> omega
    have hcard' : A'.card = A.card + 1 := by
      have hne1 : (({u, v} : Block), i) ∉ A2 := fun hm => huv_not2 (mem_image.mpr ⟨_, hm, rfl⟩)
      have hne2 : (({v₀, z} : Block), i) ∉ A1 := fun hm => hez_not1 (mem_image.mpr ⟨_, hm, rfl⟩)
      rw [card_insert_of_notMem hne1, card_insert_of_notMem hne2, card_erase_of_mem hui]
      have hpos : 1 ≤ A.card := card_pos.mpr ⟨_, hui⟩; omega
    have hle := hscore_le A' ⟨hval', hM₀', hcone', hdeg'⟩
    have hRle : (R.filter fun x => x ∈ conePts v₀ A).card ≤ 4 :=
      (card_le_card (filter_subset _ _)).trans hR_le4
    dsimp only [score] at hle; omega
  -- Move 4 (2-Step Cone-Chain): z (deg_edges = 0), ({v₀, u}, i) ∈ A, ({v₀, w}, m) ∈ A, u ≠ w,
  -- v ∉ {v₀, u, w, z}, {w, v} ∈ E, i ∈ freeA z, m ∈ freeA u => m ∉ freeA v
  have hcone_chain : ∀ z : Point, z ≠ v₀ → deg (edgesA A) z = 0 →
      ∀ u i w m, ({v₀, u}, i) ∈ A → ({v₀, w}, m) ∈ A → u ≠ w →
      ∀ v : Point, v ≠ v₀ → v ≠ u → v ≠ w → v ≠ z →
      ({w, v} : Block) ∈ E → i ∈ freeA L c A z → m ∈ freeA L c A u → m ∉ freeA L c A v := by
    intro z hzv0 hdz u i w m hui hwm huw v hvv0 hvu hvw hvz hwvE hiz hmu hmv
    have huv0 : u ≠ v₀ := fun h => by
      have hc := (mem_filter.mp (hA_val.1 _ hui).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
    have hwv0 : w ≠ v₀ := fun h => by
      have hc := (mem_filter.mp (hA_val.1 _ hwm).1).2; rw [h, pair_eq_singleton] at hc; simp at hc
    have him : i ≠ m := fun h => huw ((hcone_inj u i w m hui hwm).1 h)
    have hzu : z ≠ u := fun h => by
      have : 1 ≤ deg (edgesA A) z := card_pos.mpr ⟨{v₀, u}, mem_filter.mpr ⟨mem_image.mpr ⟨_, hui, rfl⟩, by simp [h]⟩⟩
      omega
    have hzw : z ≠ w := fun h => by
      have : 1 ≤ deg (edgesA A) z := card_pos.mpr ⟨{v₀, w}, mem_filter.mpr ⟨mem_image.mpr ⟨_, hwm, rfl⟩, by simp [h]⟩⟩
      omega
    have hez_P : ({v₀, z} : Block) ∈ PSet L := cone_pair_mem hsize hlin hcov hd0 hzv0
    have heu_P : ({v₀, u} : Block) ∈ PSet L := (hA_val.1 _ hui).1
    have hez_not : ({v₀, z} : Block) ∉ edgesA A := fun hm => by
      have : 1 ≤ deg (edgesA A) z := card_pos.mpr ⟨{v₀, z}, mem_filter.mpr ⟨hm, by simp⟩⟩; omega
    let A0 : Assign := (A.erase ({v₀, u}, i)).erase ({v₀, w}, m)
    let A1 : Assign := insert ({v₀, z}, i) A0
    let A2 : Assign := insert ({v₀, u}, m) A1
    let A' : Assign := insert ({w, v}, m) A2
    have hA0_sub : A0 ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    have hval0 : Valid L c A0 := valid_sub hA_val hA0_sub
    have hfree0_of : ∀ x j, j ∈ freeA L c A x → j ∈ freeA L c A0 x := fun x j hxj =>
      mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hxj).2 (by
        rcases mem_union.mp hm with ht | hp
        · exact mem_union_left _ ht
        · exact mem_union_right _ (image_subset_image (filter_subset_filter _ hA0_sub) hp))⟩
    have hfree0_er : ∀ p ∈ A, p ∉ A0 → ∀ x ∈ p.1, p.2 ∈ freeA L c A0 x := fun p hp hpn x hx => by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      rcases mem_union.mp hm with ht | hp'
      · obtain ⟨T, hT, hTi⟩ := mem_image.mp ht
        exact disjoint_left.mp ((hA_val.1 _ hp).2 T hTi) (mem_filter.mp hT).2 hx
      · obtain ⟨q, hq, hqi⟩ := mem_image.mp hp'
        obtain ⟨hq0, hxq⟩ := mem_filter.mp hq
        exact disjoint_left.mp ((hA_val.2 _ (hA0_sub hq0) _ hp (fun h => hpn (h ▸ hq0))).2 hqi) hxq hx
    have hne_uw : (({v₀, u} : Block), i) ≠ ({v₀, w}, m) := fun h => him (congrArg Prod.snd h)
    have hwm_in : ({v₀, w}, m) ∈ A.erase ({v₀, u}, i) := mem_erase.mpr ⟨hne_uw.symm, hwm⟩
    have hui_n0 : ({v₀, u}, i) ∉ A0 := fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl
    have hwm_n0 : ({v₀, w}, m) ∉ A0 := fun hm => (mem_erase.mp hm).1 rfl
    have hez_not0 : ({v₀, z} : Block) ∉ edgesA A0 := fun hm => hez_not (image_subset_image hA0_sub hm)
    have hval1 : Valid L c A1 := valid_ins hval0 hez_P hez_not0 fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx]; exact hfree0_er _ hui hui_n0 v₀ (by simp); exact hfree0_of z i hiz
    have heu_not1 : ({v₀, u} : Block) ∉ edgesA A1 := by
      intro hm; simp only [A1, edgesA, image_insert, mem_insert] at hm
      rcases hm with heq | hm0
      · exact pair_ne_of_left_eq huv0 hzv0 hzu.symm heq
      · obtain ⟨q, hq0, hqe⟩ := mem_image.mp hm0
        have hqne : q ≠ ({v₀, u}, i) := fun h => hui_n0 (h ▸ hq0)
        exact (hA_val.2 q (hA0_sub hq0) _ hui hqne).1 hqe
    have hval2 : Valid L c A2 := valid_ins hval1 heu_P heu_not1 fun x hx => by
      have hx0 : m ∈ freeA L c A0 x := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]; exact hfree0_er _ hwm hwm_n0 v₀ (by simp); exact hfree0_of u m hmu
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx0).2 ?_⟩
      rcases mem_union.mp hm with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨q, hq, hqm⟩ := mem_image.mp hp; obtain ⟨hq1, hxq⟩ := mem_filter.mp hq
        rcases mem_insert.mp hq1 with rfl | hq0
        · exact absurd hqm him
        · exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq0, hxq⟩, hqm⟩)
    have hwv_not2 : ({w, v} : Block) ∉ edgesA A2 := by
      intro hm; simp only [A2, A1, edgesA, image_insert, mem_insert] at hm
      rcases hm with heq | heq | hm0
      · exact pair_ne_of_disj_pt hwv0.symm hvv0.symm heq.symm
      · exact pair_ne_of_disj_pt hwv0.symm hvv0.symm heq.symm
      · exact (mem_sdiff.mp hwvE).2 (image_subset_image hA0_sub hm0)
    have hval' : Valid L c A' := valid_ins hval2 (mem_sdiff.mp hwvE).1 hwv_not2 fun x hx => by
      have hx0 : m ∈ freeA L c A0 x := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]; exact hfree0_er _ hwm hwm_n0 w (by simp); exact hfree0_of v m hmv
      have hx_not_v0u : x ∉ ({v₀, u} : Block) := by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with hx | hx <;> rw [hx]; exact not_or.mpr ⟨hwv0, huw.symm⟩; exact not_or.mpr ⟨hvv0, hvu⟩
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx0).2 ?_⟩
      rcases mem_union.mp hm with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨q, hq, hqm⟩ := mem_image.mp hp; obtain ⟨hq2, hxq⟩ := mem_filter.mp hq
        rcases mem_insert.mp hq2 with rfl | hq1
        · exact absurd hxq hx_not_v0u
        · rcases mem_insert.mp hq1 with rfl | hq0
          · exact absurd hqm him
          · exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq0, hxq⟩, hqm⟩)
    have hM₀' : M₀ ⊆ A' := fun q hq => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨fun h => hM₀_nocone q hq (h ▸ by simp),
        mem_erase.mpr ⟨fun h => hM₀_nocone q hq (h ▸ by simp), hM₀A hq⟩⟩)))
    have hcone' : ∀ j : Fin 7, ∃ x : Point, ({v₀, x}, j) ∈ A' := fun j => by
      by_cases hji : j = i
      · subst hji; exact ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))⟩
      · by_cases hjm : j = m
        · subst hjm; exact ⟨u, mem_insert_of_mem (mem_insert_self _ _)⟩
        · obtain ⟨x, hx⟩ := hA_cone j
          exact ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
            (mem_erase.mpr ⟨fun h => hjm (congrArg Prod.snd h),
              mem_erase.mpr ⟨fun h => hji (congrArg Prod.snd h), hx⟩⟩)))⟩
    have hdeg' : ∀ x : Point, deg (PSet L \ edgesA A') x ≤ 5 := fun x => by
      have hsA := hE_sp x
      have hs' := deg_sdiff_add_edgesA hval' x
      have hE0 : edgesA A0 = ((edgesA A).erase ({v₀, u})).erase ({v₀, w}) := by
        rw [edgesA_erase (valid_sub hA_val (erase_subset _ _)) hwm_in, edgesA_erase hA_val hui]
      have hE' : edgesA A' = insert ({w, v}) (insert ({v₀, u}) (insert ({v₀, z}) (edgesA A0))) := by
        simp [A', A2, A1, edgesA]
      have hne_wu : ({v₀, w} : Block) ≠ {v₀, u} := pair_ne_of_left_eq hwv0 huv0 huw.symm
      have hwm_inE : ({v₀, w} : Block) ∈ (edgesA A).erase {v₀, u} :=
        mem_erase.mpr ⟨hne_wu, mem_image.mpr ⟨_, hwm, rfl⟩⟩
      have hui_inE : ({v₀, u} : Block) ∈ edgesA A := mem_image.mpr ⟨_, hui, rfl⟩
      have hd1 := deg_erase_edge hui_inE x
      have hd2 := deg_erase_edge hwm_inE x
      have hd3 := deg_insert_edge hez_not0 x
      have hd4 := deg_insert_edge (by simpa [A1, edgesA] using heu_not1 : ({v₀, u} : Block) ∉ insert ({v₀, z}) (edgesA A0)) x
      have hd5 := deg_insert_edge (by simpa [A2, A1, edgesA] using hwv_not2 : ({w, v} : Block) ∉ insert ({v₀, u}) (insert ({v₀, z}) (edgesA A0))) x
      have heqd' : deg (edgesA A') x = deg (insert ({w, v}) (insert ({v₀, u}) (insert ({v₀, z}) (edgesA A0)))) x := by rw [hE']
      rw [hE0] at hd3 hd4 hd5 heqd'
      have hge1 : x ∈ ({v₀, u} : Block) → 1 ≤ deg (edgesA A) x := fun hx => card_pos.mpr ⟨_, mem_filter.mpr ⟨hui_inE, hx⟩⟩
      have hge2 : x ∈ ({v₀, w} : Block) → 1 ≤ deg ((edgesA A).erase {v₀, u}) x := fun hx => card_pos.mpr ⟨_, mem_filter.mpr ⟨hwm_inE, hx⟩⟩
      have hAx := hA_degE x
      by_cases hxw : x = w
      · subst hxw; have := hge2 (by simp); simp [hwv0, huw.symm, hzw.symm] at hd1 hd2 hd3 hd4 hd5; omega
      · by_cases hxu : x = u
        · subst hxu; have := hge1 (by simp); simp [huv0, huw, hzu.symm] at hd1 hd2 hd3 hd4 hd5; split_ifs at hd5 <;> omega
        · by_cases hxv0 : x = v₀
          · subst hxv0; have := hge1 (by simp); have := hge2 (by simp); simp at hd1 hd2 hd3 hd4 hd5; split_ifs at hd5 <;> omega
          · have hnot1 : x ∉ ({v₀, u} : Block) := by simp [hxu, hxv0]
            have hnot2 : x ∉ ({v₀, w} : Block) := by simp [hxw, hxv0]
            rw [if_neg hnot1] at hd1 hd4; rw [if_neg hnot2] at hd2
            split_ifs at hd3 hd5 <;> omega
    have hcard' : A'.card = A.card + 1 := by
      have hne1 : (({w, v} : Block), m) ∉ A2 := fun hm => hwv_not2 (mem_image.mpr ⟨_, hm, rfl⟩)
      have hne2 : (({v₀, u} : Block), m) ∉ A1 := fun hm => heu_not1 (mem_image.mpr ⟨_, hm, rfl⟩)
      have hne3 : (({v₀, z} : Block), i) ∉ A0 := fun hm => hez_not0 (mem_image.mpr ⟨_, hm, rfl⟩)
      rw [card_insert_of_notMem hne1, card_insert_of_notMem hne2, card_insert_of_notMem hne3,
        card_erase_of_mem hwm_in, card_erase_of_mem hui]
      have h2 : 2 ≤ A.card := by
        have := card_le_card (s := {({v₀, u}, i), ({v₀, w}, m)}) (t := A) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
        rw [card_pair hne_uw] at this; exact this
      omega
    have hle := hscore_le A' ⟨hval', hM₀', hcone', hdeg'⟩
    have hRle : (R.filter fun x => x ∈ conePts v₀ A).card ≤ 4 :=
      (card_le_card (filter_subset _ _)).trans hR_le4
    dsimp only [score] at hle; omega
  -- Move 5 (Edge-Split, when M₀ = ∅): ({u, v}, c₀) ∈ A (non-cone), z1 ≠ z2 (deg_edges = 0),
  -- {u, z1}, {v, z2} ∈ E, c₀ ∈ freeA z1 => c₀ ∉ freeA z2
  have hedge_split : M₀ = ∅ → ∀ u v c₀, ({u, v}, c₀) ∈ A → u ≠ v → u ≠ v₀ → v ≠ v₀ →
      ∀ z1 z2 : Point, z1 ≠ z2 → z1 ≠ v₀ → z2 ≠ v₀ → deg (edgesA A) z1 = 0 → deg (edgesA A) z2 = 0 →
      ({u, z1} : Block) ∈ E → ({v, z2} : Block) ∈ E →
      c₀ ∈ freeA L c A z1 → c₀ ∉ freeA L c A z2 := by
    intro hM0e u v c₀ huvA huv huv0 hvv0 z1 z2 hz12 hz1v0 hz2v0 hdz1 hdz2 huz1 hvz2 hc0z1 hc0z2
    have hne_z1u : z1 ≠ u := fun h => by
      have : 1 ≤ deg (edgesA A) z1 := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨mem_image.mpr ⟨_, huvA, rfl⟩, by simp [h]⟩⟩; omega
    have hne_z1v : z1 ≠ v := fun h => by
      have : 1 ≤ deg (edgesA A) z1 := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨mem_image.mpr ⟨_, huvA, rfl⟩, by simp [h]⟩⟩; omega
    have hne_z2u : z2 ≠ u := fun h => by
      have : 1 ≤ deg (edgesA A) z2 := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨mem_image.mpr ⟨_, huvA, rfl⟩, by simp [h]⟩⟩; omega
    have hne_z2v : z2 ≠ v := fun h => by
      have : 1 ≤ deg (edgesA A) z2 := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨mem_image.mpr ⟨_, huvA, rfl⟩, by simp [h]⟩⟩; omega
    let A1 : Assign := A.erase ({u, v}, c₀)
    let A2 : Assign := insert ({u, z1}, c₀) A1
    let A' : Assign := insert ({v, z2}, c₀) A2
    have hval1 : Valid L c A1 := valid_sub hA_val (erase_subset _ _)
    have hfree1_er : ∀ x ∈ ({u, v} : Block), c₀ ∈ freeA L c A1 x := fun x hx => by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      rcases mem_union.mp hm with ht | hp
      · obtain ⟨T, hT, hTi⟩ := mem_image.mp ht
        exact disjoint_left.mp ((hA_val.1 _ huvA).2 T hTi) (mem_filter.mp hT).2 hx
      · obtain ⟨q, hq, hqi⟩ := mem_image.mp hp; obtain ⟨hq1, hxq⟩ := mem_filter.mp hq
        obtain ⟨hqne, hqA⟩ := mem_erase.mp hq1
        exact disjoint_left.mp ((hA_val.2 _ hqA _ huvA hqne).2 hqi) hxq hx
    have hfree1_of : ∀ x, c₀ ∈ freeA L c A x → c₀ ∈ freeA L c A1 x := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx).2 (by
        rcases mem_union.mp hm with ht | hp
        · exact mem_union_left _ ht
        · exact mem_union_right _ (image_subset_image (filter_subset_filter _ (erase_subset _ _)) hp))⟩
    have huz1_not1 : ({u, z1} : Block) ∉ edgesA A1 := fun hm =>
      (mem_sdiff.mp huz1).2 (image_subset_image (erase_subset _ _) hm)
    have hval2 : Valid L c A2 := valid_ins hval1 (mem_sdiff.mp huz1).1 huz1_not1 fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx]; exact hfree1_er u (by simp); exact hfree1_of z1 hc0z1
    have hvz2_not2 : ({v, z2} : Block) ∉ edgesA A2 := by
      intro hm; simp only [A2, edgesA, image_insert, mem_insert] at hm
      rcases hm with heq | hm1
      · exact pair_ne_of_disj_pt huv.symm hne_z1v.symm heq
      · exact (mem_sdiff.mp hvz2).2 (image_subset_image (erase_subset _ _) hm1)
    have hval' : Valid L c A' := valid_ins hval2 (mem_sdiff.mp hvz2).1 hvz2_not2 fun x hx => by
      have hx1 : c₀ ∈ freeA L c A1 x := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]; exact hfree1_er v (by simp); exact hfree1_of z2 hc0z2
      have hx_not : x ∉ ({u, z1} : Block) := by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with hx | hx <;> rw [hx]; exact not_or.mpr ⟨huv.symm, hne_z1v.symm⟩; exact not_or.mpr ⟨hne_z2u, hz12.symm⟩
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx1).2 ?_⟩
      rcases mem_union.mp hm with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨q, hq, hqc⟩ := mem_image.mp hp; obtain ⟨hq2, hxq⟩ := mem_filter.mp hq
        rcases mem_insert.mp hq2 with rfl | hq1
        · exact absurd hxq hx_not
        · exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq1, hxq⟩, hqc⟩)
    have hM₀' : M₀ ⊆ A' := by rw [hM0e]; exact empty_subset _
    have hcone' : ∀ j : Fin 7, ∃ x : Point, ({v₀, x}, j) ∈ A' := fun j => by
      obtain ⟨x, hx⟩ := hA_cone j
      have hne : ({v₀, x}, j) ≠ ({u, v}, c₀) := fun h => by
        have hfst : ({v₀, x} : Block) = {u, v} := congrArg Prod.fst h
        have hv0_mem : v₀ ∈ ({u, v} : Block) := hfst ▸ mem_insert_self v₀ _
        simp only [mem_insert, mem_singleton] at hv0_mem; exact hv0_mem.elim huv0.symm hvv0.symm
      exact ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hx⟩))⟩
    have hdeg' : ∀ x : Point, deg (PSet L \ edgesA A') x ≤ 5 := fun x => by
      have hsw := hdeg_swap1 ({u, v}, c₀) huvA ({u, z1}) (mem_sdiff.mp huz1).1 huz1_not1 x
      change deg (PSet L \ edgesA A2) x + _ = _ at hsw
      have hsp' : deg (PSet L \ edgesA A') x + (if x ∈ ({v, z2} : Block) then 1 else 0) =
          deg (PSet L \ edgesA A2) x := by
        have hs2 := deg_sdiff_add_edgesA hval2 x; have hs' := deg_sdiff_add_edgesA hval' x
        have himg' : edgesA A' = insert ({v, z2} : Block) (edgesA A2) := by simp [A', edgesA]
        have heqd : deg (edgesA A') x = deg (insert ({v, z2} : Block) (edgesA A2)) x := by rw [himg']
        have hd_i := deg_insert_edge hvz2_not2 x
        split_ifs at hd_i ⊢ <;> omega
      have hAx := hA_degE x
      by_cases hxu : x = u
      · subst hxu; simp at hsw hsp'; omega
      · by_cases hxv : x = v
        · subst hxv; simp at hsw hsp'; omega
        · have hnot : x ∉ ({u, v} : Block) := by simp [hxu, hxv]
          rw [if_neg hnot] at hsw; split_ifs at hsw hsp' <;> omega
    have hcard' : A'.card = A.card + 1 := by
      have hne1 : (({v, z2} : Block), c₀) ∉ A2 := fun hm => hvz2_not2 (mem_image.mpr ⟨_, hm, rfl⟩)
      have hne2 : (({u, z1} : Block), c₀) ∉ A1 := fun hm => huz1_not1 (mem_image.mpr ⟨_, hm, rfl⟩)
      rw [card_insert_of_notMem hne1, card_insert_of_notMem hne2, card_erase_of_mem huvA]
      have hpos : 1 ≤ A.card := card_pos.mpr ⟨_, huvA⟩; omega
    have hle := hscore_le A' ⟨hval', hM₀', hcone', hdeg'⟩
    have hRle : (R.filter fun x => x ∈ conePts v₀ A).card ≤ 4 :=
      (card_le_card (filter_subset _ _)).trans hR_le4
    dsimp only [score] at hle; omega
  -- Apply color_of_simple_seed: prove Tight A induces a forest in E!
  refine color_of_simple_seed hsize (by decide) hc_prop (valid_to_compatible hA_val)
    (by simpa only [absorbed_toN] using hA_deg) ?_
  intro B hB hBne
  simp only [absorbed_toN] at hB ⊢
  by_contra hcore
  push Not at hcore
  have hdegB_ge2 : ∀ x ∈ B, 2 ≤ (E.filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => hcore x hx
  -- Neighbor helper inside B
  have hB_nb : ∀ x ∈ B, (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ E).card =
      (E.filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => by
    refine card_bij (fun y _ => ({x, y} : Block))
      (fun y hy => by
        obtain ⟨hyB, hyx, hxyE⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hxyE, by simp, fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩)
      (fun y1 hy1 y2 hy2 heq => insert_inj' (mem_filter.mp hy1).2.1 heq)
      (fun e he => by
        obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
        obtain ⟨y, hyx, rfl⟩ := ends_of_pair (hE2 e heE) hxe
        exact ⟨y, mem_filter.mpr ⟨heB (by simp), hyx, heE⟩, rfl⟩)
  -- Every x ∈ B has x ≠ v₀, deg E x = 5, freeA x.card = 1 + deg_T x
  have hB_ne_v0 : ∀ x ∈ B, x ≠ v₀ := fun x hx h => by
    have hx5 : deg E x = 5 := (mem_filter.mp (hB hx)).2; rw [h] at hx5; omega
  have hB_free : ∀ x ∈ B, (freeA L c A x).card = 1 + deg (TSet L) x ∧ deg (TSet L) x ≤ 3 ∧
      (deg (TSet L) x = 3 → deg (edgesA A) x = 0) := by
    intro x hx
    have hx5 : deg E x = 5 := (mem_filter.mp (hB hx)).2
    have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x
    have hsp := hE_sp x
    have hf := freeA_card hc_prop hA_val x
    refine ⟨by omega, by omega, fun h3 => by omega⟩
  have hB_dt_ge1 : ∀ x ∈ B, 1 ≤ deg (TSet L) x := fun x hx =>
    hsupp11 x (mem_erase.mpr ⟨hB_ne_v0 x hx, mem_univ x⟩)
  let BR : Block := B ∩ R
  let B3 : Block := B \ R
  have hB_part : ∀ x ∈ B, x ∈ BR ∨ x ∈ B3 := fun x hx =>
    if h : x ∈ R then Or.inl (mem_inter.mpr ⟨hx, h⟩) else Or.inr (mem_sdiff.mpr ⟨hx, h⟩)
  have hB3_info : ∀ z ∈ B3, deg (TSet L) z = 3 ∧ deg (edgesA A) z = 0 ∧ (freeA L c A z).card = 4 := by
    intro z hz
    have hzB := (mem_sdiff.mp hz).1; have hzR := (mem_sdiff.mp hz).2
    have hbf := hB_free z hzB
    have hge3 : 3 ≤ deg (TSet L) z := by
      by_contra hlt; exact hzR (mem_filter.mpr ⟨mem_erase.mpr ⟨hB_ne_v0 z hzB, mem_univ z⟩, by omega⟩)
    have h3 : deg (TSet L) z = 3 := by omega
    exact ⟨h3, hbf.2.2 h3, by omega⟩
  have hBR_info : ∀ u ∈ BR, (deg (TSet L) u = 1 ∨ deg (TSet L) u = 2) ∧
      (freeA L c A u).card = 1 + deg (TSet L) u := by
    intro u hu
    have huB := (mem_inter.mp hu).1; have huR := (mem_inter.mp hu).2
    have hle2 := (mem_filter.mp huR).2; have hge1 := hB_dt_ge1 u huB
    exact ⟨by omega, (hB_free u huB).1⟩
  have hE_sym : ∀ {x y : Point}, ({x, y} : Block) ∈ E → ({y, x} : Block) ∈ E := fun h => by
    rwa [pair_comm']
  have hno_add_pair : ∀ {x y : Point}, x ≠ y → ({x, y} : Block) ∈ E →
      Disjoint (freeA L c A x) (freeA L c A y) := fun {x y} hxy he => hno_add _ he x (by simp) y (by simp) hxy
  have hB3_indep : ∀ z1 ∈ B3, ∀ z2 ∈ B3, z1 ≠ z2 → ({z1, z2} : Block) ∉ E := by
    intro z1 hz1 z2 hz2 hne he
    have hd := hno_add_pair hne he
    have hu := card_union_of_disjoint hd
    have hle : (freeA L c A z1 ∪ freeA L c A z2).card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
    have c1 := (hB3_info z1 hz1).2.2; have c2 := (hB3_info z2 hz2).2.2; omega
  have hfree_compl : ∀ z ∈ B3, ∀ u ∈ BR, deg (TSet L) u = 2 → ({z, u} : Block) ∈ E →
      freeA L c A u = univ \ freeA L c A z ∧ freeA L c A z = univ \ freeA L c A u := by
    intro z hz u hu hd2 he
    have hzu : z ≠ u := fun h => (mem_sdiff.mp hz).2 (h ▸ (mem_inter.mp hu).2)
    have hd := hno_add_pair hzu he
    have hsub1 : freeA L c A u ⊆ univ \ freeA L c A z := fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _, fun hiz => disjoint_left.mp hd hiz hi⟩
    have hsub2 : freeA L c A z ⊆ univ \ freeA L c A u := fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _, fun hiu => disjoint_left.mp hd hi hiu⟩
    have cz := (hB3_info z hz).2.2
    have cu : (freeA L c A u).card = 3 := by have := (hBR_info u hu).2; omega
    refine ⟨eq_of_subset_of_card_le hsub1 ?_, eq_of_subset_of_card_le hsub2 ?_⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cz, cu]
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cz, cu]
  have hB3_nb_indep : ∀ z ∈ B3, ∀ u ∈ BR, ∀ v ∈ BR, u ≠ v →
      ({z, u} : Block) ∈ E → ({z, v} : Block) ∈ E → ({u, v} : Block) ∉ E := by
    intro z hz u hu v hv huv hzu hzv he
    have h1 : z ≠ u := fun h => (mem_sdiff.mp hz).2 (h ▸ (mem_inter.mp hu).2)
    have h2 : z ≠ v := fun h => (mem_sdiff.mp hz).2 (h ▸ (mem_inter.mp hv).2)
    have dzu := hno_add_pair h1 hzu; have dzv := hno_add_pair h2 hzv; have duv := hno_add_pair huv he
    have hsub : freeA L c A u ∪ freeA L c A v ⊆ univ \ freeA L c A z := by
      intro i hi; refine mem_sdiff.mpr ⟨mem_univ _, fun hiz => ?_⟩
      rcases mem_union.mp hi with hiu | hiv
      · exact disjoint_left.mp dzu hiz hiu
      · exact disjoint_left.mp dzv hiz hiv
    have hle := card_le_card hsub
    rw [card_union_of_disjoint duv, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      (hB3_info z hz).2.2] at hle
    have cu := hBR_info u hu; have cv := hBR_info v hv; omega
  have hB3_nb_BR : ∀ z ∈ B3, 2 ≤ (BR.filter fun u => ({z, u} : Block) ∈ E).card := by
    intro z hz
    have h2 := hdegB_ge2 z (mem_sdiff.mp hz).1
    rw [← hB_nb z (mem_sdiff.mp hz).1] at h2
    refine h2.trans (card_le_card fun u hu => ?_)
    obtain ⟨huB, huz, hzuE⟩ := mem_filter.mp hu
    rcases hB_part u huB with huBR | huB3
    · exact mem_filter.mpr ⟨huBR, hzuE⟩
    · exact absurd hzuE (hB3_indep z hz u huB3 huz.symm)
  -- Helper: any v ∈ BR with deg_T v = 2 and v ∈ conePts has ≤ 1 neighbor in B3
  have hR2_cone_le1 : ∀ v ∈ BR, deg (TSet L) v = 2 → v ∈ conePts v₀ A →
      (B3.filter fun z => ({v, z} : Block) ∈ E).card ≤ 1 := by
    intro v hv hd2 hvc
    obtain ⟨j, hvj⟩ := (mem_filter.mp hvc).2
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp hgt
    have hz1B := (mem_filter.mp hz1).1; have hvz1 := (mem_filter.mp hz1).2
    have hz2B := (mem_filter.mp hz2).1; have hvz2 := (mem_filter.mp hz2).2
    have hc1 := (hfree_compl z1 hz1B v hv hd2 (hE_sym hvz1)).2
    have hc2 := (hfree_compl z2 hz2B v hv hd2 (hE_sym hvz2)).2
    have hj_notv : j ∉ freeA L c A v := fun h => (mem_sdiff.mp h).2
      (mem_union_right _ (mem_image.mpr ⟨({v₀, v}, j), mem_filter.mpr ⟨hvj, by simp⟩, rfl⟩))
    have hj1 : j ∈ freeA L c A z1 := hc1 ▸ mem_sdiff.mpr ⟨mem_univ _, hj_notv⟩
    have hj2 : j ∈ freeA L c A z2 := hc2 ▸ mem_sdiff.mpr ⟨mem_univ _, hj_notv⟩
    exact hcone_split z1 (hB_ne_v0 z1 (mem_sdiff.mp hz1B).1) (hB3_info z1 hz1B).2.1
      v j hvj z2 (hB_ne_v0 z2 (mem_sdiff.mp hz2B).1)
      (fun h => (mem_sdiff.mp hz2B).2 (h ▸ (mem_inter.mp hv).2)) hz12.symm hvz2 hj1 hj2
  -- Helper: cone_tb image size and exact coverage
  have hcone_tb_card : ∀ u ∈ BR, u ∉ conePts v₀ A →
      (freeA L c A u).card ≤ (R.erase u).card ∧
      (∀ i ∈ freeA L c A u, ∃ w ∈ R.erase u, ({v₀, w}, i) ∈ A) := by
    intro u hu hunot
    have huR := (mem_inter.mp hu).2
    have hmap : ∀ i ∈ freeA L c A u, ∃ w ∈ R.erase u, ({v₀, w}, i) ∈ A := by
      intro i hi; obtain ⟨w, hw⟩ := hA_cone i
      have hwR := hcone_tb u huR hunot i hi w hw
      have hwu : w ≠ u := fun h => hunot (mem_filter.mpr ⟨mem_univ _, i, h ▸ hw⟩)
      exact ⟨w, mem_erase.mpr ⟨hwu, hwR⟩, hw⟩
    refine ⟨?_, hmap⟩
    refine card_le_card_of_injOn (fun i => Classical.choose (hA_cone i)) (fun i hi => ?_) (fun i1 _ i2 _ heq => ?_)
    · have hw := Classical.choose_spec (hA_cone i)
      have hwR := hcone_tb u huR hunot i hi _ hw
      exact mem_erase.mpr ⟨fun h => hunot (mem_filter.mpr ⟨mem_univ _, i, h ▸ hw⟩), hwR⟩
    · exact (hcone_inj _ i1 _ i2 (Classical.choose_spec (hA_cone i1)) (Classical.choose_spec (hA_cone i2))).2 heq
  -- Helper: no R₂ neighbor of B3 can miss conePts if another R₂ neighbor of the same z ∈ B3 exists
  have hB3_nb_in_cone : ∀ z ∈ B3, ∀ u ∈ BR, ∀ v ∈ BR, u ≠ v →
      deg (TSet L) u = 2 → deg (TSet L) v = 2 →
      ({z, u} : Block) ∈ E → ({z, v} : Block) ∈ E → u ∈ conePts v₀ A := by
    intro z hz u hu v hv huv hdu hdv hzu hzv
    by_contra hunot
    have htb := hcone_tb_card u hu hunot
    have hfu : (freeA L c A u).card = 3 := by have := (hBR_info u hu).2; omega
    have hR4 : R.card = 4 := by
      have her : (R.erase u).card = R.card - 1 := card_erase_of_mem (mem_inter.mp hu).2; omega
    have hfv_eq : freeA L c A v = freeA L c A u :=
      (hfree_compl z hz v hv hdv hzv).1.trans (hfree_compl z hz u hu hdu hzu).1.symm
    let f : Fin 7 → Point := fun i => Classical.choose (hA_cone i)
    have hsub : (freeA L c A u).image f ⊆ R.erase u := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hw := Classical.choose_spec (hA_cone i)
      exact mem_erase.mpr ⟨fun h => hunot (mem_filter.mpr ⟨mem_univ _, i, h ▸ hw⟩),
        hcone_tb u (mem_inter.mp hu).2 hunot i hi _ hw⟩
    have hinj : Set.InjOn f (freeA L c A u) := fun i1 _ i2 _ heq =>
      (hcone_inj _ i1 _ i2 (Classical.choose_spec (hA_cone i1)) (Classical.choose_spec (hA_cone i2))).2 heq
    have heq : (freeA L c A u).image f = R.erase u :=
      eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hfu, card_erase_of_mem (mem_inter.mp hu).2, hR4])
    have hv_in : v ∈ (freeA L c A u).image f := heq ▸ mem_erase.mpr ⟨huv.symm, (mem_inter.mp hv).2⟩
    obtain ⟨j, hj, hjv⟩ := mem_image.mp hv_in
    have hvj : ({v₀, v}, j) ∈ A := hjv ▸ Classical.choose_spec (hA_cone j)
    have hjn : j ∉ freeA L c A v := fun h => (mem_sdiff.mp h).2
      (mem_union_right _ (mem_image.mpr ⟨({v₀, v}, j), mem_filter.mpr ⟨hvj, by simp⟩, rfl⟩))
    exact hjn (hfv_eq.symm ▸ hj)
  -- Helper: i1 = k₀ = i2 kill!
  have hpair_kill : ∀ z ∈ B3, ∀ u1 ∈ BR, ∀ u2 ∈ BR, u1 ≠ u2 →
      deg (TSet L) u1 = 2 → deg (TSet L) u2 = 2 →
      u1 ∈ conePts v₀ A → u2 ∈ conePts v₀ A →
      freeA L c A u1 = univ \ freeA L c A z → freeA L c A u2 = univ \ freeA L c A z →
      ∀ w1 ∈ B, ∀ w2 ∈ B, w1 ≠ u1 → w1 ≠ z → w2 ≠ u2 → w2 ≠ z →
      ({u1, w1} : Block) ∈ E → ({u2, w2} : Block) ∈ E →
      (freeA L c A w1).card = 3 → freeA L c A w1 = freeA L c A w2 → False := by
    intro z hz u1 hu1 u2 hu2 hu12 hdu1 hdu2 hc1 hc2 hf1 hf2 w1 hw1 w2 hw2 hw1u1 hw1z hw2u2 hw2z he1 he2 hcw1 hfw12
    obtain ⟨i1, hi1⟩ := (mem_filter.mp hc1).2
    obtain ⟨i2, hi2⟩ := (mem_filter.mp hc2).2
    have hi1_n1 : i1 ∉ freeA L c A u1 := fun h => (mem_sdiff.mp h).2
      (mem_union_right _ (mem_image.mpr ⟨({v₀, u1}, i1), mem_filter.mpr ⟨hi1, by simp⟩, rfl⟩))
    have hi2_n2 : i2 ∉ freeA L c A u2 := fun h => (mem_sdiff.mp h).2
      (mem_union_right _ (mem_image.mpr ⟨({v₀, u2}, i2), mem_filter.mpr ⟨hi2, by simp⟩, rfl⟩))
    have hi1z : i1 ∈ freeA L c A z := by
      by_contra hn; exact hi1_n1 (hf1 ▸ mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    have hi2z : i2 ∈ freeA L c A z := by
      by_contra hn; exact hi2_n2 (hf2 ▸ mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    have hi1_nw1 : i1 ∉ freeA L c A w1 := hcone_split z (hB_ne_v0 z (mem_sdiff.mp hz).1)
      (hB3_info z hz).2.1 u1 i1 hi1 w1 (hB_ne_v0 w1 hw1) hw1u1 hw1z he1 hi1z
    have hi2_nw1 : i2 ∉ freeA L c A w1 := hfw12 ▸ hcone_split z (hB_ne_v0 z (mem_sdiff.mp hz).1)
      (hB3_info z hz).2.1 u2 i2 hi2 w2 (hB_ne_v0 w2 hw2) hw2u2 hw2z he2 hi2z
    have hw1_sub : freeA L c A w1 ⊆ freeA L c A z := fun i hi => by
      by_contra hnz
      exact disjoint_left.mp (hno_add_pair hw1u1.symm he1) (hf1 ▸ mem_sdiff.mpr ⟨mem_univ _, hnz⟩) hi
    have hdiff1 : (freeA L c A z \ freeA L c A w1).card = 1 := by
      rw [card_sdiff_of_subset hw1_sub, (hB3_info z hz).2.2, hcw1]
    obtain ⟨k0, hk0⟩ := card_eq_one.mp hdiff1
    have h1eq : i1 = k0 := mem_singleton.mp (hk0 ▸ mem_sdiff.mpr ⟨hi1z, hi1_nw1⟩)
    have h2eq : i2 = k0 := mem_singleton.mp (hk0 ▸ mem_sdiff.mpr ⟨hi2z, hi2_nw1⟩)
    exact hu12 ((hcone_inj u1 i1 u2 i2 hi1 hi2).1 (h1eq.trans h2eq.symm))
  -- Split on B3 = ∅ vs B3.Nonempty
  by_cases hB3e : B3 = ∅
  · -- B ⊆ R
    have hBR_eq : B = BR := by
      ext x; simp only [BR, mem_inter]
      exact ⟨fun hx => ⟨hx, by by_contra h; exact notMem_empty x (hB3e ▸ mem_sdiff.mpr ⟨hx, h⟩)⟩, And.left⟩
    have hB_le4 : B.card ≤ 4 := (card_le_card (hBR_eq ▸ inter_subset_right)).trans hR_le4
    have hB_ge3 : 3 ≤ B.card := by
      obtain ⟨x, hx⟩ := hBne
      have h2 := hdegB_ge2 x hx; rw [← hB_nb x hx] at h2
      have hsub : B.filter (fun y => y ≠ x ∧ ({x, y} : Block) ∈ E) ⊆ B.erase x :=
        fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).1⟩
      have := (h2.trans (card_le_card hsub)); rw [card_erase_of_mem hx] at this; omega
    by_cases hB3c : B.card = 3
    · -- B is a triangle in R: sum of |freeA| ≥ 2 + 3 + 3 = 8 > 7!
      obtain ⟨u1, u2, u3, h12, h13, h23, hBeq⟩ := card_eq_three.mp hB3c
      have hu1B : u1 ∈ B := by rw [hBeq]; simp
      have hu2B : u2 ∈ B := by rw [hBeq]; simp
      have hu3B : u3 ∈ B := by rw [hBeq]; simp
      have hadj : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ({x, y} : Block) ∈ E := by
        intro x hx y hy hxy
        have h2 := hdegB_ge2 x hx; rw [← hB_nb x hx] at h2
        have hsub : B.filter (fun z => z ≠ x ∧ ({x, z} : Block) ∈ E) ⊆ B.erase x :=
          fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.1, (mem_filter.mp hz).1⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx, hB3c]; omega)
        exact (mem_filter.mp (heq ▸ mem_erase.mpr ⟨hxy.symm, hy⟩)).2.2
      have d12 := hno_add_pair h12 (hadj u1 hu1B u2 hu2B h12)
      have d13 := hno_add_pair h13 (hadj u1 hu1B u3 hu3B h13)
      have d23 := hno_add_pair h23 (hadj u2 hu2B u3 hu3B h23)
      have hsum_le : (freeA L c A u1).card + (freeA L c A u2).card + (freeA L c A u3).card ≤ 7 := by
        have hu123 : (freeA L c A u1 ∪ (freeA L c A u2 ∪ freeA L c A u3)).card ≤ 7 :=
          (card_le_card (subset_univ _)).trans (by simp)
        rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨d12, d13⟩),
          card_union_of_disjoint d23] at hu123; omega
      have hR1_le1 : R₁.card ≤ 1 := by
        rcases hR_case with ⟨h1, _, _⟩ | ⟨h2, _, _⟩
        · exact h1
        · have : B.card ≤ 2 := (card_le_card (hBR_eq ▸ inter_subset_right)).trans h2.le; omega
      have hnot_two1 : ¬ (deg (TSet L) u1 = 1 ∧ deg (TSet L) u2 = 1) ∧
          ¬ (deg (TSet L) u1 = 1 ∧ deg (TSet L) u3 = 1) ∧
          ¬ (deg (TSet L) u2 = 1 ∧ deg (TSet L) u3 = 1) := by
        have hmk : ∀ a b : Point, a ∈ B → b ∈ B → a ≠ b → deg (TSet L) a = 1 → deg (TSet L) b = 1 → False := by
          intro a b ha hb hab hda hdb
          have ha1 : a ∈ R₁ := mem_filter.mpr ⟨mem_erase.mpr ⟨hB_ne_v0 a ha, mem_univ a⟩, hda⟩
          have hb1 : b ∈ R₁ := mem_filter.mpr ⟨mem_erase.mpr ⟨hB_ne_v0 b hb, mem_univ b⟩, hdb⟩
          have := card_le_card (s := {a, b}) (t := R₁) (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          rw [card_pair hab] at this; omega
        exact ⟨fun ⟨a, b⟩ => hmk u1 u2 hu1B hu2B h12 a b,
          fun ⟨a, b⟩ => hmk u1 u3 hu1B hu3B h13 a b,
          fun ⟨a, b⟩ => hmk u2 u3 hu2B hu3B h23 a b⟩
      have c1 := hBR_info u1 (hBR_eq ▸ hu1B)
      have c2 := hBR_info u2 (hBR_eq ▸ hu2B)
      have c3 := hBR_info u3 (hBR_eq ▸ hu3B)
      omega
    · -- B.card = 4 => B = R, R.card = 4, killed by M₀!
      have hB4 : B.card = 4 := by omega
      have hR4 : R.card = 4 := by
        have := card_le_card (hBR_eq ▸ inter_subset_right : B ⊆ R); omega
      have hB_eq_R : B = R := eq_of_subset_of_card_le (hBR_eq ▸ inter_subset_right) (by omega)
      rcases hR_case with ⟨_, _, hM0⟩ | ⟨hR2, _, _⟩
      · obtain ⟨x, hxR, hxle1⟩ := hM0 hR4
        have h2 := hdegB_ge2 x (hB_eq_R ▸ hxR)
        have hsubE : E ⊆ PSet L \ edgesA M₀ := sdiff_subset_sdiff Subset.rfl (image_subset_image hM₀A)
        rw [hB_eq_R] at h2
        have hle := (card_le_card (filter_subset_filter (fun e => x ∈ e ∧ e ⊆ R) hsubE)).trans hxle1
        exact absurd (h2.trans hle) (by decide)
      · omega
  · -- B3 is nonempty!
    obtain ⟨z0, hz0⟩ := nonempty_of_ne_empty hB3e
    have hBR_ge2 : 2 ≤ BR.card := (hB3_nb_BR z0 hz0).trans (card_le_card (filter_subset _ _))
    have hBR_le4 : BR.card ≤ 4 := (card_le_card inter_subset_right).trans hR_le4
    -- Helper: at most 1 element of BR can fail (deg_T u = 2 ∧ u ∈ conePts v₀ A) when R₁.card ≤ 1
    have hgood_R2_cone : ∀ (hR1 : R₁.card ≤ 1) (hR4no1 : R.card = 4 → R₁ = ∅),
        (BR.filter fun u => ¬ (deg (TSet L) u = 2 ∧ u ∈ conePts v₀ A)).card ≤ 1 := by
      intro hR1 hR4no1
      by_contra hgt; push Not at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
      have haBR := (mem_filter.mp ha).1; have haBad := (mem_filter.mp ha).2
      have hbBR := (mem_filter.mp hb).1; have hbBad := (mem_filter.mp hb).2
      have ha_or := (hBR_info a haBR).1; have hb_or := (hBR_info b hbBR).1
      have hnot_both_1 : ¬ (deg (TSet L) a = 1 ∧ deg (TSet L) b = 1) := by
        rintro ⟨ha1, hb1⟩
        have hsub : ({a, b} : Block) ⊆ R₁ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp haBR).2).1, ha1⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hbBR).2).1, hb1⟩
        have := card_le_card hsub; rw [card_pair hab] at this; omega
      have hbad_notcone : ∀ u ∈ BR, deg (TSet L) u = 2 → u ∉ conePts v₀ A →
          R.card = 4 ∧ (R.filter fun x => x ∈ conePts v₀ A).card ≥ 3 := by
        intro u hu hdu hunot
        have htb := hcone_tb_card u hu hunot
        have hfu : (freeA L c A u).card = 3 := by have := (hBR_info u hu).2; omega
        have her : (R.erase u).card = R.card - 1 := card_erase_of_mem (mem_inter.mp hu).2
        have hR4 : R.card = 4 := by omega
        refine ⟨hR4, ?_⟩
        have hsub : (freeA L c A u).image (fun i => Classical.choose (hA_cone i)) ⊆ R.filter fun x => x ∈ conePts v₀ A := by
          intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          have hw := Classical.choose_spec (hA_cone i)
          exact mem_filter.mpr ⟨hcone_tb u (mem_inter.mp hu).2 hunot i hi _ hw,
            mem_filter.mpr ⟨mem_univ _, i, hw⟩⟩
        have hinj : Set.InjOn (fun i => Classical.choose (hA_cone i)) (freeA L c A u) := fun i1 _ i2 _ heq =>
          (hcone_inj _ i1 _ i2 (Classical.choose_spec (hA_cone i1)) (Classical.choose_spec (hA_cone i2))).2 heq
        have := card_le_card hsub; rw [card_image_of_injOn hinj, hfu] at this; exact this
      rcases ha_or with ha1 | ha2 <;> rcases hb_or with hb1 | hb2
      · exact hnot_both_1 ⟨ha1, hb1⟩
      · have hbnc : b ∉ conePts v₀ A := fun h => hbBad hb2 h
        have ⟨hR4, _⟩ := hbad_notcone b hbBR hb2 hbnc
        have haR1 : a ∈ R₁ := mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp haBR).2).1, ha1⟩
        exact notMem_empty a (hR4no1 hR4 ▸ haR1)
      · have hanc : a ∉ conePts v₀ A := fun h => haBad ha2 h
        have ⟨hR4, _⟩ := hbad_notcone a haBR ha2 hanc
        have hbR1 : b ∈ R₁ := mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hbBR).2).1, hb1⟩
        exact notMem_empty b (hR4no1 hR4 ▸ hbR1)
      · have hanc : a ∉ conePts v₀ A := fun h => haBad ha2 h
        have hbnc : b ∉ conePts v₀ A := fun h => hbBad hb2 h
        have ⟨hR4, h3⟩ := hbad_notcone a haBR ha2 hanc
        have hsub : R.filter (fun x => x ∈ conePts v₀ A) ⊆ (R.erase a).erase b := fun x hx => by
          obtain ⟨hxR, hxc⟩ := mem_filter.mp hx
          exact mem_erase.mpr ⟨fun h => hbnc (h ▸ hxc), mem_erase.mpr ⟨fun h => hanc (h ▸ hxc), hxR⟩⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, (mem_inter.mp hbBR).2⟩),
          card_erase_of_mem (mem_inter.mp haBR).2, hR4] at this; omega
    -- Case split on BR.card ∈ {2, 3, 4}
    by_cases hBR2 : BR.card = 2
    · obtain ⟨u1, u2, h12, hBReq⟩ := card_eq_two.mp hBR2
      have hu1BR : u1 ∈ BR := by rw [hBReq]; simp
      have hu2BR : u2 ∈ BR := by rw [hBReq]; simp
      have hnb_z : ∀ z ∈ B3, ({z, u1} : Block) ∈ E ∧ ({z, u2} : Block) ∈ E := by
        intro z hz
        have h2 := hB3_nb_BR z hz
        have hsub : BR.filter (fun u => ({z, u} : Block) ∈ E) ⊆ BR := filter_subset _ _
        have heq := eq_of_subset_of_card_le hsub (by rw [hBR2]; exact h2)
        have h1m : u1 ∈ BR.filter fun u => ({z, u} : Block) ∈ E := heq.symm ▸ hu1BR
        have h2m : u2 ∈ BR.filter fun u => ({z, u} : Block) ∈ E := heq.symm ▸ hu2BR
        exact ⟨(mem_filter.mp h1m).2, (mem_filter.mp h2m).2⟩
      have h12_notE : ({u1, u2} : Block) ∉ E :=
        hB3_nb_indep z0 hz0 u1 hu1BR u2 hu2BR h12 (hnb_z z0 hz0).1 (hnb_z z0 hz0).2
      -- Both u1 and u2 have ≥ 2 neighbors in B3
      have hB3_ge2 : 2 ≤ B3.card := by
        have h2 := hdegB_ge2 u1 (mem_inter.mp hu1BR).1
        rw [← hB_nb u1 (mem_inter.mp hu1BR).1] at h2
        refine h2.trans (card_le_card fun x hx => ?_)
        obtain ⟨hxB, hxu1, hu1xE⟩ := mem_filter.mp hx
        rcases hB_part x hxB with hxBR | hxB3
        · rw [hBReq] at hxBR; simp only [mem_insert, mem_singleton] at hxBR
          rcases hxBR with rfl | rfl
          · exact absurd rfl hxu1
          · exact absurd hu1xE h12_notE
        · exact hxB3
      rcases hR_case with ⟨hR1, hR4no1, _⟩ | ⟨hR2, hM0e, hRpair⟩
      · -- At least one of u1, u2 is in R₂ ∩ conePts => contradicts hR2_cone_le1!
        have hgood := hgood_R2_cone hR1 hR4no1
        have hex : ∃ v ∈ BR, deg (TSet L) v = 2 ∧ v ∈ conePts v₀ A := by
          by_contra hnone; push Not at hnone
          have heq : BR.filter (fun u => ¬ (deg (TSet L) u = 2 ∧ u ∈ conePts v₀ A)) = BR :=
            filter_true_of_mem fun u hu ⟨h2, hc⟩ => hnone u hu h2 hc
          rw [heq, hBR2] at hgood; omega
        obtain ⟨v, hvBR, hdv, hvc⟩ := hex
        have hle1 := hR2_cone_le1 v hvBR hdv hvc
        have heq_f : B3.filter (fun z => ({v, z} : Block) ∈ E) = B3 :=
          filter_true_of_mem fun z hz => by
            rw [hBReq] at hvBR; simp only [mem_insert, mem_singleton] at hvBR
            rcases hvBR with rfl | rfl; exact hE_sym (hnb_z z hz).1; exact hE_sym (hnb_z z hz).2
        rw [heq_f] at hle1; omega
      · -- R = (1, 1) with {u1, u2} ∈ PSet L, M₀ = ∅!
        have hR_eq : R = {u1, u2} := (eq_of_subset_of_card_le (hBReq ▸ inter_subset_right) (by rw [hR2, card_pair h12])).symm
        -- Both u1, u2 are in conePts (since |R \ {u}| = 1 < 2 ≤ |freeA u|)
        have hu1c : u1 ∈ conePts v₀ A := by
          by_contra hn; have htb := (hcone_tb_card u1 hu1BR hn).1
          rw [card_erase_of_mem (mem_inter.mp hu1BR).2, hR2] at htb
          have := hBR_info u1 hu1BR; omega
        have hu2c : u2 ∈ conePts v₀ A := by
          by_contra hn; have htb := (hcone_tb_card u2 hu2BR hn).1
          rw [card_erase_of_mem (mem_inter.mp hu2BR).2, hR2] at htb
          have := hBR_info u2 hu2BR; omega
        by_cases hd1_2 : deg (TSet L) u1 = 2
        · have hle1 := hR2_cone_le1 u1 hu1BR hd1_2 hu1c
          have heq_f : B3.filter (fun z => ({u1, z} : Block) ∈ E) = B3 :=
            filter_true_of_mem fun z hz => hE_sym (hnb_z z hz).1
          rw [heq_f] at hle1; omega
        · by_cases hd2_2 : deg (TSet L) u2 = 2
          · have hle1 := hR2_cone_le1 u2 hu2BR hd2_2 hu2c
            have heq_f : B3.filter (fun z => ({u2, z} : Block) ∈ E) = B3 :=
              filter_true_of_mem fun z hz => hE_sym (hnb_z z hz).2
            rw [heq_f] at hle1; omega
          · -- deg_T u1 = 1 and deg_T u2 = 1 => |freeA u1| = |freeA u2| = 2, and ({u1, u2}, c₀) ∈ A!
            have hd1_1 : deg (TSet L) u1 = 1 := (hBR_info u1 hu1BR).1.resolve_right hd1_2
            have hd2_1 : deg (TSet L) u2 = 1 := (hBR_info u2 hu2BR).1.resolve_right hd2_2
            have hfu1 : (freeA L c A u1).card = 2 := by have := (hBR_info u1 hu1BR).2; omega
            have hfu2 : (freeA L c A u2).card = 2 := by have := (hBR_info u2 hu2BR).2; omega
            have h12P : ({u1, u2} : Block) ∈ PSet L := hRpair u1 (mem_inter.mp hu1BR).2 u2 (mem_inter.mp hu2BR).2 h12
            have h12A : ({u1, u2} : Block) ∈ edgesA A := by
              by_contra hn; exact h12_notE (mem_sdiff.mpr ⟨h12P, hn⟩)
            obtain ⟨⟨e0, c0⟩, hc0A, he0⟩ := mem_image.mp h12A
            dsimp only at he0; subst he0
            obtain ⟨i1, hi1⟩ := (mem_filter.mp hu1c).2
            obtain ⟨i2, hi2⟩ := (mem_filter.mp hu2c).2
            obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp hB3_ge2
            have hne_i12 : i1 ≠ i2 := fun h => h12 ((hcone_inj u1 i1 u2 i2 hi1 hi2).1 h)
            have hne_i1c0 : i1 ≠ c0 := fun h => by
              have hpne : (({v₀, u1} : Block), i1) ≠ ({u1, u2}, c0) := fun heq =>
                pair_ne_of_disj_pt (hB_ne_v0 u1 (mem_inter.mp hu1BR).1).symm (hB_ne_v0 u2 (mem_inter.mp hu2BR).1).symm (congrArg Prod.fst heq)
              exact disjoint_left.mp ((hA_val.2 _ hi1 _ hc0A hpne).2 h) (mem_insert_of_mem (mem_singleton_self u1)) (mem_insert_self u1 _)
            have hne_i2c0 : i2 ≠ c0 := fun h => by
              have hpne : (({v₀, u2} : Block), i2) ≠ ({u1, u2}, c0) := fun heq =>
                pair_ne_of_disj_pt (hB_ne_v0 u1 (mem_inter.mp hu1BR).1).symm (hB_ne_v0 u2 (mem_inter.mp hu2BR).1).symm (congrArg Prod.fst heq)
              exact disjoint_left.mp ((hA_val.2 _ hi2 _ hc0A hpne).2 h) (mem_insert_of_mem (mem_singleton_self u2)) (mem_insert_of_mem (mem_singleton_self u2))
            have hi1_n1 : i1 ∉ freeA L c A u1 := fun h => (mem_sdiff.mp h).2
              (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hi1, by simp⟩, rfl⟩))
            have hi2_n2 : i2 ∉ freeA L c A u2 := fun h => (mem_sdiff.mp h).2
              (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hi2, by simp⟩, rfl⟩))
            have hc0_n1 : c0 ∉ freeA L c A u1 := fun h => (mem_sdiff.mp h).2
              (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hc0A, by simp⟩, rfl⟩))
            have hc0_n2 : c0 ∉ freeA L c A u2 := fun h => (mem_sdiff.mp h).2
              (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hc0A, by simp⟩, rfl⟩))
            have hi1_nz : ¬ (i1 ∈ freeA L c A z1 ∧ i1 ∈ freeA L c A z2) := fun ⟨h1, h2⟩ =>
              hcone_split z1 (hB_ne_v0 z1 (mem_sdiff.mp hz1).1) (hB3_info z1 hz1).2.1 u1 i1 hi1
                z2 (hB_ne_v0 z2 (mem_sdiff.mp hz2).1) (fun h => (mem_sdiff.mp hz2).2 (h ▸ (mem_inter.mp hu1BR).2))
                hz12.symm (hE_sym (hnb_z z2 hz2).1) h1 h2
            have hi2_nz : ¬ (i2 ∈ freeA L c A z1 ∧ i2 ∈ freeA L c A z2) := fun ⟨h1, h2⟩ =>
              hcone_split z1 (hB_ne_v0 z1 (mem_sdiff.mp hz1).1) (hB3_info z1 hz1).2.1 u2 i2 hi2
                z2 (hB_ne_v0 z2 (mem_sdiff.mp hz2).1) (fun h => (mem_sdiff.mp hz2).2 (h ▸ (mem_inter.mp hu2BR).2))
                hz12.symm (hE_sym (hnb_z z2 hz2).2) h1 h2
            have hc0_nz : ¬ (c0 ∈ freeA L c A z1 ∧ c0 ∈ freeA L c A z2) := fun ⟨h1, h2⟩ =>
              hedge_split hM0e u1 u2 c0 hc0A h12 (hB_ne_v0 u1 (mem_inter.mp hu1BR).1) (hB_ne_v0 u2 (mem_inter.mp hu2BR).1)
                z1 z2 hz12 (hB_ne_v0 z1 (mem_sdiff.mp hz1).1) (hB_ne_v0 z2 (mem_sdiff.mp hz2).1)
                (hB3_info z1 hz1).2.1 (hB3_info z2 hz2).2.1 (hE_sym (hnb_z z1 hz1).1) (hE_sym (hnb_z z2 hz2).2) h1 h2
            have hdisj_u1z : ∀ z ∈ B3, Disjoint (freeA L c A u1) (freeA L c A z) := fun z hz =>
              hno_add_pair (fun h => (mem_sdiff.mp hz).2 (h ▸ (mem_inter.mp hu1BR).2)) (hE_sym (hnb_z z hz).1)
            have hdisj_u2z : ∀ z ∈ B3, Disjoint (freeA L c A u2) (freeA L c A z) := fun z hz =>
              hno_add_pair (fun h => (mem_sdiff.mp hz).2 (h ▸ (mem_inter.mp hu2BR).2)) (hE_sym (hnb_z z hz).2)
            by_cases hfeq : freeA L c A u1 = freeA L c A u2
            · -- (univ \ freeA u1) has card 5; freeA z1, freeA z2 ⊆ univ \ freeA u1 of card 4 each =>
              -- |(univ \ freeA u1) \ (freeA z1 ∩ freeA z2)| ≤ 2, yet {i1, i2, c0} ⊆ it (card 3)!
              let U5 := univ \ freeA L c A u1
              have hU5 : U5.card = 5 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hfu1]
              have hz1U : freeA L c A z1 ⊆ U5 := fun i hi => mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp (hdisj_u1z z1 hz1) h hi⟩
              have hz2U : freeA L c A z2 ⊆ U5 := fun i hi => mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp (hdisj_u1z z2 hz2) h hi⟩
              have hle2 : (U5 \ (freeA L c A z1 ∩ freeA L c A z2)).card ≤ 2 := by
                have hsub : U5 \ (freeA L c A z1 ∩ freeA L c A z2) ⊆ (U5 \ freeA L c A z1) ∪ (U5 \ freeA L c A z2) := by
                  intro i hi; obtain ⟨hiU, hin⟩ := mem_sdiff.mp hi
                  by_cases h1 : i ∈ freeA L c A z1
                  · exact mem_union_right _ (mem_sdiff.mpr ⟨hiU, fun h2 => hin (mem_inter.mpr ⟨h1, h2⟩)⟩)
                  · exact mem_union_left _ (mem_sdiff.mpr ⟨hiU, h1⟩)
                calc (U5 \ (freeA L c A z1 ∩ freeA L c A z2)).card
                    ≤ ((U5 \ freeA L c A z1) ∪ (U5 \ freeA L c A z2)).card := card_le_card hsub
                  _ ≤ (U5 \ freeA L c A z1).card + (U5 \ freeA L c A z2).card := card_union_le _ _
                  _ = 2 := by rw [card_sdiff_of_subset hz1U, card_sdiff_of_subset hz2U, hU5, (hB3_info z1 hz1).2.2, (hB3_info z2 hz2).2.2]
              have h3sub : ({i1, i2, c0} : Finset (Fin 7)) ⊆ U5 \ (freeA L c A z1 ∩ freeA L c A z2) := by
                intro i hi; simp only [mem_insert, mem_singleton] at hi
                rcases hi with rfl | rfl | rfl
                · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hi1_n1⟩, fun h => hi1_nz (mem_inter.mp h)⟩
                · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hfeq.symm ▸ hi2_n2⟩, fun h => hi2_nz (mem_inter.mp h)⟩
                · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc0_n1⟩, fun h => hc0_nz (mem_inter.mp h)⟩
              have h3 := card_le_card h3sub
              rw [card_insert_of_notMem (by simp [hne_i12, hne_i1c0]), card_pair hne_i2c0] at h3; omega
            · -- freeA u1 ≠ freeA u2 => |freeA u1 ∪ freeA u2| ≥ 3, so freeA z1 = freeA z2 = univ \ (freeA u1 ∪ freeA u2),
              -- hence c0 ∈ freeA z1 ∩ freeA z2!
              have hge3 : 3 ≤ (freeA L c A u1 ∪ freeA L c A u2).card := by
                by_contra hlt; push Not at hlt
                have hsub : freeA L c A u1 ⊆ freeA L c A u1 ∪ freeA L c A u2 := subset_union_left
                have he1 := eq_of_subset_of_card_le hsub (by omega)
                have he2 := eq_of_subset_of_card_le (subset_union_right : freeA L c A u2 ⊆ freeA L c A u1 ∪ freeA L c A u2) (by omega)
                exact hfeq (he1.trans he2.symm)
              have hsub_z : ∀ z ∈ B3, freeA L c A z ⊆ univ \ (freeA L c A u1 ∪ freeA L c A u2) := fun z hz i hi =>
                mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim
                  (fun h1 => disjoint_left.mp (hdisj_u1z z hz) h1 hi)
                  (fun h2 => disjoint_left.mp (hdisj_u2z z hz) h2 hi)⟩
              have heq_z : ∀ z ∈ B3, freeA L c A z = univ \ (freeA L c A u1 ∪ freeA L c A u2) := fun z hz =>
                eq_of_subset_of_card_le (hsub_z z hz) (by
                  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (hB3_info z hz).2.2]; omega)
              have hc0_in : c0 ∈ univ \ (freeA L c A u1 ∪ freeA L c A u2) :=
                mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hc0_n1 hc0_n2⟩
              exact hc0_nz ⟨(heq_z z1 hz1).symm ▸ hc0_in, (heq_z z2 hz2).symm ▸ hc0_in⟩
    · -- BR.card ∈ {3, 4} => R_case MUST be the first disjunct!
      have hBR_le_R : BR.card ≤ R.card := card_le_card inter_subset_right
      have ⟨hR1, hR4no1, _⟩ : R₁.card ≤ 1 ∧ (R.card = 4 → R₁ = ∅) ∧
          (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M₀).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) :=
        hR_case.resolve_right (fun ⟨hR2, _, _⟩ => by omega)
      have hgood := hgood_R2_cone hR1 hR4no1
      by_cases hBR3 : BR.card = 3
      · -- BR.card = 3: split on |B3| ≥ 2 vs |B3| = 1
        by_cases hB3_ge2 : 2 ≤ B3.card
        · -- If any good vertex v ∈ BR has ≥ 2 neighbors in B3, killed by hR2_cone_le1.
          -- Else at most 1 bad vertex w ∈ BR, and the 2 good vertices x, y ∈ BR each have ≤ 1 neighbor in B3.
          -- Since ∑_{z ∈ B3} deg_{BR}(z) ≥ 2 |B3| ≥ 4, deg_{B3}(x) = deg_{B3}(y) = 1, deg_{B3}(w) = 2, |B3| = 2,
          -- x ≁ w and y ≁ w (by hB3_nb_indep), so {x, y} ∈ E! Then i_x = k₀ = i_y kills it!
          have hno_good2 : ∀ v ∈ BR, deg (TSet L) v = 2 → v ∈ conePts v₀ A →
              (B3.filter fun z => ({v, z} : Block) ∈ E).card ≤ 1 := hR2_cone_le1
          let Good := BR.filter fun u => deg (TSet L) u = 2 ∧ u ∈ conePts v₀ A
          have hGood_ge2 : 2 ≤ Good.card := by
            have hsp := card_filter_add_card_filter_not (s := BR)
              (p := fun u => deg (TSet L) u = 2 ∧ u ∈ conePts v₀ A)
            rw [hBR3] at hsp; change Good.card + _ = 3 at hsp; omega
          obtain ⟨x, hxG, y, hyG, hxy⟩ := one_lt_card.mp hGood_ge2
          have hxBR := (mem_filter.mp hxG).1; have ⟨hdx2, hxc⟩ := (mem_filter.mp hxG).2
          have hyBR := (mem_filter.mp hyG).1; have ⟨hdy2, hyc⟩ := (mem_filter.mp hyG).2
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyBR⟩), card_erase_of_mem hxBR, hBR3] :
            ((BR.erase x).erase y).card = 1)
          have hw_er : w ∈ (BR.erase x).erase y := by rw [hw_eq]; exact mem_singleton_self w
          have hwy : w ≠ y := (mem_erase.mp hw_er).1
          have hwx : w ≠ x := (mem_erase.mp (mem_erase.mp hw_er).2).1
          have hwBR : w ∈ BR := (mem_erase.mp (mem_erase.mp hw_er).2).2
          have hBReq : BR = {x, y, w} := by
            symm; exact eq_of_subset_of_card_le
              (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by rw [card_insert_of_notMem (by simp [hxy, hwx.symm]), card_pair hwy.symm, hBR3])
          -- Double count edges between B3 and BR: 2 * |B3| ≤ deg(x) + deg(y) + deg(w) ≤ 1 + 1 + |B3|
          have hsum_dc : ∑ z ∈ B3, (BR.filter fun u => ({z, u} : Block) ∈ E).card =
              ∑ u ∈ BR, (B3.filter fun z => ({u, z} : Block) ∈ E).card := by
            simp_rw [card_filter]; rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
            rw [pair_comm' z u]
          have hlo : 2 * B3.card ≤ ∑ z ∈ B3, (BR.filter fun u => ({z, u} : Block) ∈ E).card := by
            calc 2 * B3.card = ∑ _z ∈ B3, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
              _ ≤ ∑ z ∈ B3, (BR.filter fun u => ({z, u} : Block) ∈ E).card := sum_le_sum hB3_nb_BR
          have hdx_le1 := hno_good2 x hxBR hdx2 hxc
          have hdy_le1 := hno_good2 y hyBR hdy2 hyc
          have hdw_le : (B3.filter fun z => ({w, z} : Block) ∈ E).card ≤ B3.card := card_le_card (filter_subset _ _)
          rw [hBReq, sum_insert (by simp [hxy, hwx.symm]), sum_pair hwy.symm] at hsum_dc
          rw [hBReq] at hlo
          have hlo2 := hlo.trans_eq hsum_dc
          have hdx_eq1 : (B3.filter fun z => ({x, z} : Block) ∈ E).card = 1 := by omega
          have hdy_eq1 : (B3.filter fun z => ({y, z} : Block) ∈ E).card = 1 := by omega
          have hdw_eq : (B3.filter fun z => ({w, z} : Block) ∈ E).card = B3.card := by omega
          obtain ⟨zx, hzx_eq⟩ := card_eq_one.mp hdx_eq1
          obtain ⟨zy, hzy_eq⟩ := card_eq_one.mp hdy_eq1
          have hzx_m : zx ∈ B3.filter fun z => ({x, z} : Block) ∈ E := by rw [hzx_eq]; simp
          have hzy_m : zy ∈ B3.filter fun z => ({y, z} : Block) ∈ E := by rw [hzy_eq]; simp
          have hzxB3 := (mem_filter.mp hzx_m).1; have hxzx := (mem_filter.mp hzx_m).2
          have hzyB3 := (mem_filter.mp hzy_m).1; have hyzy := (mem_filter.mp hzy_m).2
          have hdw_all : B3.filter (fun z => ({w, z} : Block) ∈ E) = B3 :=
            eq_of_subset_of_card_le (filter_subset _ _) hdw_eq.symm.le
          have hwzxm : zx ∈ B3.filter fun z => ({w, z} : Block) ∈ E := hdw_all.symm ▸ hzxB3
          have hwzx : ({w, zx} : Block) ∈ E := (mem_filter.mp hwzxm).2
          have hxw_notE : ({x, w} : Block) ∉ E :=
            hB3_nb_indep zx hzxB3 x hxBR w hwBR hwx.symm (hE_sym hxzx) (hE_sym hwzx)
          -- x has deg_{E[B]}(x) ≥ 2, only 1 neighbor in B3 (zx), not adjacent to w => {x, y} ∈ E!
          have hxyE : ({x, y} : Block) ∈ E := by
            by_contra hnot
            have h2 := hdegB_ge2 x (mem_inter.mp hxBR).1
            rw [← hB_nb x (mem_inter.mp hxBR).1] at h2
            have hsub : B.filter (fun v => v ≠ x ∧ ({x, v} : Block) ∈ E) ⊆ {zx} := by
              intro v hv; obtain ⟨hvB, hvx, hxvE⟩ := mem_filter.mp hv
              rcases hB_part v hvB with hvBR | hvB3
              · rw [hBReq] at hvBR; simp only [mem_insert, mem_singleton] at hvBR
                rcases hvBR with rfl | rfl | rfl
                · exact absurd rfl hvx
                · exact absurd hxvE hnot
                · exact absurd hxvE hxw_notE
              · exact mem_singleton.mpr (mem_singleton.mp (hzx_eq ▸ mem_filter.mpr ⟨hvB3, hxvE⟩))
            have := h2.trans (card_le_card hsub); simp at this
          -- Now i_x ∈ freeA zx \ freeA y and i_y ∈ freeA zy \ freeA x, and freeA x ∩ freeA y = ∅ (3 + 3 = 6 in Fin 7 => i_x = k₀ = i_y!)
          obtain ⟨ix, hix⟩ := (mem_filter.mp hxc).2
          obtain ⟨iy, hiy⟩ := (mem_filter.mp hyc).2
          have hix_nx : ix ∉ freeA L c A x := fun h => (mem_sdiff.mp h).2
            (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hix, by simp⟩, rfl⟩))
          have hiy_ny : iy ∉ freeA L c A y := fun h => (mem_sdiff.mp h).2
            (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hiy, by simp⟩, rfl⟩))
          have hix_zx : ix ∈ freeA L c A zx := (hfree_compl zx hzxB3 x hxBR hdx2 (hE_sym hxzx)).2 ▸
            mem_sdiff.mpr ⟨mem_univ _, hix_nx⟩
          have hiy_zy : iy ∈ freeA L c A zy := (hfree_compl zy hzyB3 y hyBR hdy2 (hE_sym hyzy)).2 ▸
            mem_sdiff.mpr ⟨mem_univ _, hiy_ny⟩
          have hix_ny : ix ∉ freeA L c A y := hcone_split zx (hB_ne_v0 zx (mem_sdiff.mp hzxB3).1)
            (hB3_info zx hzxB3).2.1 x ix hix y (hB_ne_v0 y (mem_inter.mp hyBR).1) hxy.symm
            (fun h => (mem_sdiff.mp hzxB3).2 (h ▸ (mem_inter.mp hyBR).2)) hxyE hix_zx
          have hiy_nx : iy ∉ freeA L c A x := hcone_split zy (hB_ne_v0 zy (mem_sdiff.mp hzyB3).1)
            (hB3_info zy hzyB3).2.1 y iy hiy x (hB_ne_v0 x (mem_inter.mp hxBR).1) hxy
            (fun h => (mem_sdiff.mp hzyB3).2 (h ▸ (mem_inter.mp hxBR).2)) (hE_sym hxyE) hiy_zy
          have hcx : (freeA L c A x).card = 3 := by have := (hBR_info x hxBR).2; omega
          have hcy : (freeA L c A y).card = 3 := by have := (hBR_info y hyBR).2; omega
          have hrem1 : (univ \ (freeA L c A x ∪ freeA L c A y)).card = 1 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_union_of_disjoint (hno_add_pair hxy hxyE), hcx, hcy]
          obtain ⟨k0, hk0⟩ := card_eq_one.mp hrem1
          have hx_eq : ix = k0 := mem_singleton.mp (hk0 ▸ mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hix_nx hix_ny⟩)
          have hy_eq : iy = k0 := mem_singleton.mp (hk0 ▸ mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hiy_nx hiy_ny⟩)
          exact hxy ((hcone_inj x ix y iy hix hiy).1 (hx_eq.trans hy_eq.symm))
        · -- |B3| = 1: B3 = {z0}, z0 has exactly 2 neighbors u1, u2 in BR, and u3 is adjacent to both u1, u2!
          have hB3_1 : B3.card = 1 := by
            have : 1 ≤ B3.card := card_pos.mpr ⟨z0, hz0⟩; omega
          have hB3_eq : B3 = {z0} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hz0) (by rw [hB3_1, card_singleton]) |>.symm
          have hz0_lt3 : (BR.filter fun u => ({z0, u} : Block) ∈ E).card = 2 := by
            have hge2 := hB3_nb_BR z0 hz0
            have hle3 : (BR.filter fun u => ({z0, u} : Block) ∈ E).card ≤ 3 :=
              (card_le_card (filter_subset _ _)).trans hBR3.le
            by_contra hne2
            have heq3 : BR.filter (fun u => ({z0, u} : Block) ∈ E) = BR :=
              eq_of_subset_of_card_le (filter_subset _ _) (by omega)
            obtain ⟨u, huBR⟩ := card_pos.mp (by omega : 0 < BR.card)
            have h2 := hdegB_ge2 u (mem_inter.mp huBR).1
            rw [← hB_nb u (mem_inter.mp huBR).1] at h2
            have hsub : B.filter (fun v => v ≠ u ∧ ({u, v} : Block) ∈ E) ⊆ {z0} := by
              intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
              rcases hB_part v hvB with hvBR | hvB3
              · have hu3m : u ∈ BR.filter fun x => ({z0, x} : Block) ∈ E := heq3.symm ▸ huBR
                have hv3m : v ∈ BR.filter fun x => ({z0, x} : Block) ∈ E := heq3.symm ▸ hvBR
                exact absurd huvE (hB3_nb_indep z0 hz0 u huBR v hvBR hvu.symm
                  (mem_filter.mp hu3m).2 (mem_filter.mp hv3m).2)
              · exact hB3_eq ▸ hvB3
            have := h2.trans (card_le_card hsub); simp at this
          obtain ⟨u1, u2, h12, hnb_eq⟩ := card_eq_two.mp hz0_lt3
          have hu1_m : u1 ∈ BR.filter fun u => ({z0, u} : Block) ∈ E := by rw [hnb_eq]; simp
          have hu2_m : u2 ∈ BR.filter fun u => ({z0, u} : Block) ∈ E := by rw [hnb_eq]; simp
          have hu1BR := (mem_filter.mp hu1_m).1; have hz0u1 := (mem_filter.mp hu1_m).2
          have hu2BR := (mem_filter.mp hu2_m).1; have hz0u2 := (mem_filter.mp hu2_m).2
          obtain ⟨u3, hu3_eq⟩ := card_eq_one.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hu2BR⟩), card_erase_of_mem hu1BR, hBR3] :
            ((BR.erase u1).erase u2).card = 1)
          have hu3_er : u3 ∈ (BR.erase u1).erase u2 := by rw [hu3_eq]; exact mem_singleton_self u3
          have h23 : u2 ≠ u3 := (mem_erase.mp hu3_er).1.symm
          have h13 : u1 ≠ u3 := (mem_erase.mp (mem_erase.mp hu3_er).2).1.symm
          have hu3BR : u3 ∈ BR := (mem_erase.mp (mem_erase.mp hu3_er).2).2
          have hBReq : BR = {u1, u2, u3} := by
            symm; exact eq_of_subset_of_card_le
              (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hBR3])
          have h12_notE : ({u1, u2} : Block) ∉ E := hB3_nb_indep z0 hz0 u1 hu1BR u2 hu2BR h12 hz0u1 hz0u2
          have h13E : ({u1, u3} : Block) ∈ E := by
            by_contra hnot
            have h2 := hdegB_ge2 u1 (mem_inter.mp hu1BR).1; rw [← hB_nb u1 (mem_inter.mp hu1BR).1] at h2
            have hsub : B.filter (fun v => v ≠ u1 ∧ ({u1, v} : Block) ∈ E) ⊆ {z0} := by
              intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
              rcases hB_part v hvB with hvBR | hvB3
              · rw [hBReq] at hvBR; simp only [mem_insert, mem_singleton] at hvBR
                rcases hvBR with rfl | rfl | rfl
                · exact absurd rfl hvu
                · exact absurd huvE h12_notE
                · exact absurd huvE hnot
              · exact hB3_eq ▸ hvB3
            have := h2.trans (card_le_card hsub); simp at this
          have h23E : ({u2, u3} : Block) ∈ E := by
            by_contra hnot
            have h2 := hdegB_ge2 u2 (mem_inter.mp hu2BR).1; rw [← hB_nb u2 (mem_inter.mp hu2BR).1] at h2
            have hsub : B.filter (fun v => v ≠ u2 ∧ ({u2, v} : Block) ∈ E) ⊆ {z0} := by
              intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
              rcases hB_part v hvB with hvBR | hvB3
              · rw [hBReq] at hvBR; simp only [mem_insert, mem_singleton] at hvBR
                rcases hvBR with rfl | rfl | rfl
                · exact absurd (hE_sym huvE) h12_notE
                · exact absurd rfl hvu
                · exact absurd huvE hnot
              · exact hB3_eq ▸ hvB3
            have := h2.trans (card_le_card hsub); simp at this
          have hz0_ne : ∀ u ∈ BR, u ≠ z0 := fun u hu h => (mem_sdiff.mp hz0).2 (h ▸ (mem_inter.mp hu).2)
          -- Now split on deg_T u1, deg_T u2, deg_T u3 (at most one is 1!)
          by_cases hd12_2 : deg (TSet L) u1 = 2 ∧ deg (TSet L) u2 = 2
          · have hu1c : u1 ∈ conePts v₀ A := hB3_nb_in_cone z0 hz0 u1 hu1BR u2 hu2BR h12 hd12_2.1 hd12_2.2 hz0u1 hz0u2
            have hu2c : u2 ∈ conePts v₀ A := hB3_nb_in_cone z0 hz0 u2 hu2BR u1 hu1BR h12.symm hd12_2.2 hd12_2.1 hz0u2 hz0u1
            have hf1 := (hfree_compl z0 hz0 u1 hu1BR hd12_2.1 hz0u1).1
            have hf2 := (hfree_compl z0 hz0 u2 hu2BR hd12_2.2 hz0u2).1
            rcases (hBR_info u3 hu3BR).1 with hd3_1 | hd3_2
            · -- u3 ∈ R₁ (|freeA u3| = 2), u1, u2 ∈ R₂ ∩ conePts
              have hfu3_c : (freeA L c A u3).card = 2 := by have := (hBR_info u3 hu3BR).2; omega
              obtain ⟨i1, hi1⟩ := (mem_filter.mp hu1c).2
              obtain ⟨i2, hi2⟩ := (mem_filter.mp hu2c).2
              have hne_i12 : i1 ≠ i2 := fun h => h12 ((hcone_inj u1 i1 u2 i2 hi1 hi2).1 h)
              have hi1_n1 : i1 ∉ freeA L c A u1 := fun h => (mem_sdiff.mp h).2
                (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hi1, by simp⟩, rfl⟩))
              have hi2_n2 : i2 ∉ freeA L c A u2 := fun h => (mem_sdiff.mp h).2
                (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hi2, by simp⟩, rfl⟩))
              have hi1z : i1 ∈ freeA L c A z0 := by by_contra hn; exact hi1_n1 (hf1 ▸ mem_sdiff.mpr ⟨mem_univ _, hn⟩)
              have hi2z : i2 ∈ freeA L c A z0 := by by_contra hn; exact hi2_n2 (hf2 ▸ mem_sdiff.mpr ⟨mem_univ _, hn⟩)
              have hi1_n3 : i1 ∉ freeA L c A u3 := hcone_split z0 (hB_ne_v0 z0 (mem_sdiff.mp hz0).1)
                (hB3_info z0 hz0).2.1 u1 i1 hi1 u3 (hB_ne_v0 u3 (mem_inter.mp hu3BR).1) h13.symm (hz0_ne u3 hu3BR) h13E hi1z
              have hi2_n3 : i2 ∉ freeA L c A u3 := hcone_split z0 (hB_ne_v0 z0 (mem_sdiff.mp hz0).1)
                (hB3_info z0 hz0).2.1 u2 i2 hi2 u3 (hB_ne_v0 u3 (mem_inter.mp hu3BR).1) h23.symm (hz0_ne u3 hu3BR) h23E hi2z
              have hu3_sub : freeA L c A u3 ⊆ freeA L c A z0 := fun i hi => by
                by_contra hnz; exact disjoint_left.mp (hno_add_pair h13 h13E) (hf1 ▸ mem_sdiff.mpr ⟨mem_univ _, hnz⟩) hi
              have hdiff_eq : freeA L c A z0 \ freeA L c A u3 = {i1, i2} := by
                symm; exact eq_of_subset_of_card_le
                  (by intro i hi; simp at hi; rcases hi with rfl | rfl
                      · exact mem_sdiff.mpr ⟨hi1z, hi1_n3⟩
                      · exact mem_sdiff.mpr ⟨hi2z, hi2_n3⟩)
                  (by rw [card_sdiff_of_subset hu3_sub, (hB3_info z0 hz0).2.2, hfu3_c, card_pair hne_i12])
              -- Is u3 ∈ conePts?
              by_cases hu3c : u3 ∈ conePts v₀ A
              · obtain ⟨m, hm⟩ := (mem_filter.mp hu3c).2
                have hm_n3 : m ∉ freeA L c A u3 := fun h => (mem_sdiff.mp h).2
                  (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hm, by simp⟩, rfl⟩))
                have hm_nz : m ∉ freeA L c A z0 := fun hmz => by
                  have hm12 : m ∈ ({i1, i2} : Finset (Fin 7)) := hdiff_eq ▸ mem_sdiff.mpr ⟨hmz, hm_n3⟩
                  simp only [mem_insert, mem_singleton] at hm12
                  rcases hm12 with rfl | rfl
                  · exact h13 ((hcone_inj u1 m u3 m hi1 hm).1 rfl)
                  · exact h23 ((hcone_inj u2 m u3 m hi2 hm).1 rfl)
                have hm_u1 : m ∈ freeA L c A u1 := hf1 ▸ mem_sdiff.mpr ⟨mem_univ _, hm_nz⟩
                have hm_u2 : m ∈ freeA L c A u2 := hf2 ▸ mem_sdiff.mpr ⟨mem_univ _, hm_nz⟩
                exact hcone_chain z0 (hB_ne_v0 z0 (mem_sdiff.mp hz0).1) (hB3_info z0 hz0).2.1
                  u1 i1 u3 m hi1 hm h13 u2 (hB_ne_v0 u2 (mem_inter.mp hu2BR).1) h12.symm h23 (hz0_ne u2 hu2BR)
                  (hE_sym h23E) hi1z hm_u1 hm_u2
              · -- u3 ∉ conePts => R.card = 3 (since u3 ∈ R₁ => R.card ≠ 4), so conePt '' freeA u3 = {u1, u2} => i1 ∈ freeA u3!
                have hR3 : R.card = 3 := by
                  have hge3 : 3 ≤ R.card := hBR3 ▸ card_le_card inter_subset_right
                  have hle4 : R.card ≤ 4 := hR_le4
                  have hne4 : R.card ≠ 4 := fun h4 => notMem_empty u3
                    (hR4no1 h4 ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hu3BR).2).1, hd3_1⟩)
                  omega
                have hR_eq : R = {u1, u2, u3} := (eq_of_subset_of_card_le (hBReq ▸ inter_subset_right) (by rw [hR3, ← hBReq, hBR3])).symm
                let f : Fin 7 → Point := fun i => Classical.choose (hA_cone i)
                have hsub : (freeA L c A u3).image f ⊆ R.erase u3 := fun x hx => by
                  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
                  have hw := Classical.choose_spec (hA_cone i)
                  exact mem_erase.mpr ⟨fun h => hu3c (mem_filter.mpr ⟨mem_univ _, i, h ▸ hw⟩),
                    hcone_tb u3 (mem_inter.mp hu3BR).2 hu3c i hi _ hw⟩
                have hinj : Set.InjOn f (freeA L c A u3) := fun a _ b _ heq =>
                  (hcone_inj _ a _ b (Classical.choose_spec (hA_cone a)) (Classical.choose_spec (hA_cone b))).2 heq
                have heq := eq_of_subset_of_card_le hsub (by
                  rw [card_image_of_injOn hinj, hfu3_c, card_erase_of_mem (mem_inter.mp hu3BR).2, hR3])
                have hu1_in : u1 ∈ (freeA L c A u3).image f := heq ▸ mem_erase.mpr ⟨h13, (mem_inter.mp hu1BR).2⟩
                obtain ⟨j, hj, hju1⟩ := mem_image.mp hu1_in
                have hjeq : j = i1 := (hcone_inj u1 j u1 i1 (hju1 ▸ Classical.choose_spec (hA_cone j)) hi1).2 rfl
                exact hi1_n3 (hjeq ▸ hj)
            · -- u3 ∈ R₂ => direct hpair_kill!
              exact hpair_kill z0 hz0 u1 hu1BR u2 hu2BR h12 hd12_2.1 hd12_2.2 hu1c hu2c hf1 hf2
                u3 (mem_inter.mp hu3BR).1 u3 (mem_inter.mp hu3BR).1 h13.symm (hz0_ne u3 hu3BR)
                h23.symm (hz0_ne u3 hu3BR) h13E h23E (by have := (hBR_info u3 hu3BR).2; omega) rfl
          · -- One of u1, u2 is in R₁ (WLOG ua ∈ R₁, ub ∈ R₂, u3 ∈ R₂; R.card = 3, ub, u3 ∈ conePts!)
            have hex_ab : ∃ ua ub : Point, ua ∈ BR ∧ ub ∈ BR ∧ ua ≠ ub ∧ ua ≠ u3 ∧ ub ≠ u3 ∧
                deg (TSet L) ua = 1 ∧ deg (TSet L) ub = 2 ∧ deg (TSet L) u3 = 2 ∧
                ({z0, ua} : Block) ∈ E ∧ ({z0, ub} : Block) ∈ E ∧ ({ua, u3} : Block) ∈ E ∧ ({ub, u3} : Block) ∈ E := by
              have hnot_two1 : ∀ a ∈ BR, ∀ b ∈ BR, a ≠ b → deg (TSet L) a = 1 → deg (TSet L) b = 1 → False := by
                intro a ha b hb hab hda hdb
                have hsub : ({a, b} : Block) ⊆ R₁ := by
                  intro x hx; simp at hx; rcases hx with rfl | rfl
                  · exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp ha).2).1, hda⟩
                  · exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hb).2).1, hdb⟩
                have hR1le : R₁.card ≤ 1 := hR1
                have := card_le_card hsub; rw [card_pair hab] at this; omega
              rcases (hBR_info u1 hu1BR).1 with hd1_1 | hd1_2
              · have hd2_2 : deg (TSet L) u2 = 2 := (hBR_info u2 hu2BR).1.resolve_left (fun h => hnot_two1 u1 hu1BR u2 hu2BR h12 hd1_1 h)
                have hd3_2 : deg (TSet L) u3 = 2 := (hBR_info u3 hu3BR).1.resolve_left (fun h => hnot_two1 u1 hu1BR u3 hu3BR h13 hd1_1 h)
                exact ⟨u1, u2, hu1BR, hu2BR, h12, h13, h23, hd1_1, hd2_2, hd3_2, hz0u1, hz0u2, h13E, h23E⟩
              · have hd2_1 : deg (TSet L) u2 = 1 := (hBR_info u2 hu2BR).1.resolve_right (fun h => hd12_2 ⟨hd1_2, h⟩)
                have hd3_2 : deg (TSet L) u3 = 2 := (hBR_info u3 hu3BR).1.resolve_left (fun h => hnot_two1 u2 hu2BR u3 hu3BR h23 hd2_1 h)
                exact ⟨u2, u1, hu2BR, hu1BR, h12.symm, h23, h13, hd2_1, hd1_2, hd3_2, hz0u2, hz0u1, h23E, h13E⟩
            obtain ⟨ua, ub, huaBR, hubBR, hab, ha3, hb3, hda1, hdb2, hd3_2, hzua, hzub, ha3E, hb3E⟩ := hex_ab
            have hR3 : R.card = 3 := by
              have hge3 : 3 ≤ R.card := hBR3 ▸ card_le_card inter_subset_right
              have hle4 : R.card ≤ 4 := hR_le4
              have hne4 : R.card ≠ 4 := fun h4 => notMem_empty ua
                (hR4no1 h4 ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp huaBR).2).1, hda1⟩)
              omega
            have hubc : ub ∈ conePts v₀ A := by
              by_contra hn; have htb := (hcone_tb_card ub hubBR hn).1
              rw [card_erase_of_mem (mem_inter.mp hubBR).2, hR3] at htb
              have := (hBR_info ub hubBR).2; omega
            have hu3c : u3 ∈ conePts v₀ A := by
              by_contra hn; have htb := (hcone_tb_card u3 hu3BR hn).1
              rw [card_erase_of_mem (mem_inter.mp hu3BR).2, hR3] at htb
              have := (hBR_info u3 hu3BR).2; omega
            obtain ⟨j, hj⟩ := (mem_filter.mp hubc).2
            obtain ⟨m, hm⟩ := (mem_filter.mp hu3c).2
            have hne_jm : j ≠ m := fun h => hb3 ((hcone_inj ub j u3 m hj hm).1 h)
            have hfb := hfree_compl z0 hz0 ub hubBR hdb2 hzub
            have hj_nb : j ∉ freeA L c A ub := fun h => (mem_sdiff.mp h).2
              (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hj, by simp⟩, rfl⟩))
            have hjz : j ∈ freeA L c A z0 := hfb.2 ▸ mem_sdiff.mpr ⟨mem_univ _, hj_nb⟩
            have hj_n3 : j ∉ freeA L c A u3 := hcone_split z0 (hB_ne_v0 z0 (mem_sdiff.mp hz0).1)
              (hB3_info z0 hz0).2.1 ub j hj u3 (hB_ne_v0 u3 (mem_inter.mp hu3BR).1) hb3.symm (hz0_ne u3 hu3BR) hb3E hjz
            have hu3_sub : freeA L c A u3 ⊆ freeA L c A z0 := fun i hi => by
              by_contra hnz; exact disjoint_left.mp (hno_add_pair hb3 hb3E) (hfb.1 ▸ mem_sdiff.mpr ⟨mem_univ _, hnz⟩) hi
            have hcu3 : (freeA L c A u3).card = 3 := by have := (hBR_info u3 hu3BR).2; omega
            have hdiff_j : freeA L c A z0 \ freeA L c A u3 = {j} := by
              symm; exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hjz, hj_n3⟩))
                (by rw [card_sdiff_of_subset hu3_sub, (hB3_info z0 hz0).2.2, hcu3, card_singleton])
            have hm_n3 : m ∉ freeA L c A u3 := fun h => (mem_sdiff.mp h).2
              (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hm, by simp⟩, rfl⟩))
            have hm_nz : m ∉ freeA L c A z0 := fun hmz =>
              hne_jm.symm (mem_singleton.mp (hdiff_j ▸ mem_sdiff.mpr ⟨hmz, hm_n3⟩))
            have hm_ub : m ∈ freeA L c A ub := hfb.1 ▸ mem_sdiff.mpr ⟨mem_univ _, hm_nz⟩
            -- If m ∈ freeA ua, 2-step cone-chain kills it!
            by_cases hm_ua : m ∈ freeA L c A ua
            · exact hcone_chain z0 (hB_ne_v0 z0 (mem_sdiff.mp hz0).1) (hB3_info z0 hz0).2.1
                ub j u3 m hj hm hb3 ua (hB_ne_v0 ua (mem_inter.mp huaBR).1) hab ha3 (hz0_ne ua huaBR)
                (hE_sym ha3E) hjz hm_ub hm_ua
            · -- Else freeA ua ⊆ freeA ub (2 inside 3) and m ∈ freeA ub \ freeA ua => freeA ub = insert m (freeA ua)!
              have hua_sub : freeA L c A ua ⊆ freeA L c A ub := fun i hi =>
                hfb.1 ▸ mem_sdiff.mpr ⟨mem_univ _, fun hiz =>
                  disjoint_left.mp (hno_add_pair (hz0_ne ua huaBR).symm hzua) hiz hi⟩
              have hcua : (freeA L c A ua).card = 2 := by have := (hBR_info ua huaBR).2; omega
              have hcub : (freeA L c A ub).card = 3 := by have := (hBR_info ub hubBR).2; omega
              have hub_eq : freeA L c A ub = insert m (freeA L c A ua) := by
                symm; exact eq_of_subset_of_card_le (insert_subset hm_ub hua_sub)
                  (by rw [card_insert_of_notMem hm_ua, hcua, hcub])
              -- ua must be in conePts (else conePt '' freeA ua = {ub, u3} => j ∈ freeA ua ⊆ freeA ub, impossible!)
              have huac : ua ∈ conePts v₀ A := by
                by_contra hn
                let f : Fin 7 → Point := fun i => Classical.choose (hA_cone i)
                have hsub : (freeA L c A ua).image f ⊆ R.erase ua := fun x hx => by
                  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
                  have hw := Classical.choose_spec (hA_cone i)
                  exact mem_erase.mpr ⟨fun h => hn (mem_filter.mpr ⟨mem_univ _, i, h ▸ hw⟩),
                    hcone_tb ua (mem_inter.mp huaBR).2 hn i hi _ hw⟩
                have hinj : Set.InjOn f (freeA L c A ua) := fun a _ b _ heq =>
                  (hcone_inj _ a _ b (Classical.choose_spec (hA_cone a)) (Classical.choose_spec (hA_cone b))).2 heq
                have heq := eq_of_subset_of_card_le hsub (by
                  rw [card_image_of_injOn hinj, hcua, card_erase_of_mem (mem_inter.mp huaBR).2, hR3])
                have hub_in : ub ∈ (freeA L c A ua).image f := heq ▸ mem_erase.mpr ⟨hab.symm, (mem_inter.mp hubBR).2⟩
                obtain ⟨i, hi, hiub⟩ := mem_image.mp hub_in
                have hij : i = j := (hcone_inj ub i ub j (hiub ▸ Classical.choose_spec (hA_cone i)) hj).2 rfl
                exact hj_nb (hua_sub (hij ▸ hi))
              obtain ⟨ia, hia⟩ := (mem_filter.mp huac).2
              have hia_na : ia ∉ freeA L c A ua := fun h => (mem_sdiff.mp h).2
                (mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hia, by simp⟩, rfl⟩))
              have hia_nz : ia ∉ freeA L c A z0 := fun hiaz => by
                have hia_n3 : ia ∉ freeA L c A u3 := hcone_split z0 (hB_ne_v0 z0 (mem_sdiff.mp hz0).1)
                  (hB3_info z0 hz0).2.1 ua ia hia u3 (hB_ne_v0 u3 (mem_inter.mp hu3BR).1) ha3.symm (hz0_ne u3 hu3BR) ha3E hiaz
                have hiaj : ia = j := mem_singleton.mp (hdiff_j ▸ mem_sdiff.mpr ⟨hiaz, hia_n3⟩)
                exact hab ((hcone_inj ua ia ub j hia hj).1 hiaj)
              have hia_ub : ia ∈ freeA L c A ub := hfb.1 ▸ mem_sdiff.mpr ⟨mem_univ _, hia_nz⟩
              rw [hub_eq, mem_insert] at hia_ub
              exact ha3 ((hcone_inj ua ia u3 m hia hm).1 (hia_ub.resolve_right hia_na))
      · -- BR.card = 4 => R.card = 4, R₁ = ∅, every u ∈ BR has deg_T u = 2!
        have hBR4 : BR.card = 4 := by omega
        have hR4 : R.card = 4 := by
          have hle4 : R.card ≤ 4 := hR_le4
          omega
        have hR1e : R₁ = ∅ := hR4no1 hR4
        have hall2 : ∀ u ∈ BR, deg (TSet L) u = 2 := fun u hu =>
          (hBR_info u hu).1.resolve_left fun h1 =>
            notMem_empty u (hR1e ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hu).2).1, h1⟩)
        -- Every neighbor of any z ∈ B3 is in conePts (by hB3_nb_in_cone!)
        have hnb_in_cone : ∀ z ∈ B3, ∀ u ∈ BR, ({z, u} : Block) ∈ E → u ∈ conePts v₀ A := by
          intro z hz u hu hzu
          have h2 := hB3_nb_BR z hz
          have her : 0 < ((BR.filter fun v => ({z, v} : Block) ∈ E).erase u).card := by
            rw [card_erase_of_mem (mem_filter.mpr ⟨hu, hzu⟩)]; omega
          obtain ⟨v, hv⟩ := card_pos.mp her
          obtain ⟨hvu, hvf⟩ := mem_erase.mp hv
          exact hB3_nb_in_cone z hz u hu v (mem_filter.mp hvf).1 hvu.symm (hall2 u hu)
            (hall2 v (mem_filter.mp hvf).1) hzu (mem_filter.mp hvf).2
        -- Therefore every u ∈ BR has ≤ 1 neighbor in B3!
        have hu_le1 : ∀ u ∈ BR, (B3.filter fun z => ({u, z} : Block) ∈ E).card ≤ 1 := by
          intro u hu
          by_cases h0 : (B3.filter fun z => ({u, z} : Block) ∈ E).card = 0
          · omega
          · obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (B3.filter fun z => ({u, z} : Block) ∈ E).card)
            exact hR2_cone_le1 u hu (hall2 u hu) (hnb_in_cone z (mem_filter.mp hz).1 u hu (hE_sym (mem_filter.mp hz).2))
        -- Double count => 2 |B3| ≤ 4 => |B3| ∈ {1, 2}!
        have hsum_dc : ∑ z ∈ B3, (BR.filter fun u => ({z, u} : Block) ∈ E).card =
            ∑ u ∈ BR, (B3.filter fun z => ({u, z} : Block) ∈ E).card := by
          simp_rw [card_filter]; rw [sum_comm]
          refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => by rw [pair_comm' z u]
        have hlo : 2 * B3.card ≤ ∑ z ∈ B3, (BR.filter fun u => ({z, u} : Block) ∈ E).card := by
          calc 2 * B3.card = ∑ _z ∈ B3, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ z ∈ B3, (BR.filter fun u => ({z, u} : Block) ∈ E).card := sum_le_sum hB3_nb_BR
        have hhi : ∑ u ∈ BR, (B3.filter fun z => ({u, z} : Block) ∈ E).card ≤ 4 := by
          calc ∑ u ∈ BR, (B3.filter fun z => ({u, z} : Block) ∈ E).card ≤ ∑ _u ∈ BR, 1 := sum_le_sum hu_le1
            _ = BR.card := by simp
            _ = 4 := hBR4
        by_cases hB3_2 : B3.card = 2
        · -- |B3| = 2: B3 = {z1, z2}, N(z1) = {u1, u2} and N(z2) = {u3, u4} disjoint in BR!
          obtain ⟨z1, z2, hz12, hB3eq⟩ := card_eq_two.mp hB3_2
          have hz1 : z1 ∈ B3 := by rw [hB3eq]; simp
          have hz2 : z2 ∈ B3 := by rw [hB3eq]; simp
          have hdisj_N : Disjoint (BR.filter fun u => ({z1, u} : Block) ∈ E) (BR.filter fun u => ({z2, u} : Block) ∈ E) := by
            rw [disjoint_left]; intro u h1 h2
            have huBR := (mem_filter.mp h1).1
            have hle1 := hu_le1 u huBR
            have hsub : ({z1, z2} : Block) ⊆ B3.filter fun z => ({u, z} : Block) ∈ E := by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact mem_filter.mpr ⟨hz1, hE_sym (mem_filter.mp h1).2⟩
              · exact mem_filter.mpr ⟨hz2, hE_sym (mem_filter.mp h2).2⟩
            have := (card_le_card hsub).trans hle1; rw [card_pair hz12] at this; omega
          have hN1_card : (BR.filter fun u => ({z1, u} : Block) ∈ E).card = 2 := by
            have h1 := hB3_nb_BR z1 hz1; have h2 := hB3_nb_BR z2 hz2
            have hu := card_union_of_disjoint hdisj_N
            have hle4 : ((BR.filter fun u => ({z1, u} : Block) ∈ E) ∪ (BR.filter fun u => ({z2, u} : Block) ∈ E)).card ≤ 4 :=
              (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hBR4.le
            omega
          have hN2_card : (BR.filter fun u => ({z2, u} : Block) ∈ E).card = 2 := by
            have h1 := hB3_nb_BR z1 hz1; have h2 := hB3_nb_BR z2 hz2
            have hu := card_union_of_disjoint hdisj_N
            have hle4 : ((BR.filter fun u => ({z1, u} : Block) ∈ E) ∪ (BR.filter fun u => ({z2, u} : Block) ∈ E)).card ≤ 4 :=
              (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hBR4.le
            omega
          obtain ⟨u1, u2, h12, hN1eq⟩ := card_eq_two.mp hN1_card
          obtain ⟨u3, u4, h34, hN2eq⟩ := card_eq_two.mp hN2_card
          have hu1m : u1 ∈ BR.filter fun u => ({z1, u} : Block) ∈ E := by rw [hN1eq]; simp
          have hu2m : u2 ∈ BR.filter fun u => ({z1, u} : Block) ∈ E := by rw [hN1eq]; simp
          have hu3m : u3 ∈ BR.filter fun u => ({z2, u} : Block) ∈ E := by rw [hN2eq]; simp
          have hu4m : u4 ∈ BR.filter fun u => ({z2, u} : Block) ∈ E := by rw [hN2eq]; simp
          have hu1BR := (mem_filter.mp hu1m).1; have hz1u1 := (mem_filter.mp hu1m).2
          have hu2BR := (mem_filter.mp hu2m).1; have hz1u2 := (mem_filter.mp hu2m).2
          have hu3BR := (mem_filter.mp hu3m).1; have hz2u3 := (mem_filter.mp hu3m).2
          have hu4BR := (mem_filter.mp hu4m).1; have hz2u4 := (mem_filter.mp hu4m).2
          have h12_notE := hB3_nb_indep z1 hz1 u1 hu1BR u2 hu2BR h12 hz1u1 hz1u2
          have hBReq : BR = {u1, u2} ∪ {u3, u4} := by
            symm; rw [← hN1eq, ← hN2eq]
            exact eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
              (by rw [card_union_of_disjoint hdisj_N, hN1_card, hN2_card, hBR4])
          -- Each of u1, u2 has only 1 neighbor in B3 (z1) and u1 ≁ u2 => each has a neighbor in {u3, u4}!
          have hex_nb : ∀ u ∈ ({u1, u2} : Block), ∃ w ∈ ({u3, u4} : Block), ({u, w} : Block) ∈ E := by
            intro u hu
            have huN1 : u ∈ BR.filter fun x => ({z1, x} : Block) ∈ E := hN1eq.symm ▸ hu
            have huBR := (mem_filter.mp huN1).1
            have hu_notz2 : ({u, z2} : Block) ∉ E := fun h =>
              disjoint_left.mp hdisj_N huN1 (mem_filter.mpr ⟨huBR, hE_sym h⟩)
            by_contra hnone; push Not at hnone
            have h2 := hdegB_ge2 u (mem_inter.mp huBR).1; rw [← hB_nb u (mem_inter.mp huBR).1] at h2
            have hsub : B.filter (fun v => v ≠ u ∧ ({u, v} : Block) ∈ E) ⊆ {z1} := by
              intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
              rcases hB_part v hvB with hvBR | hvB3
              · rw [hBReq, mem_union] at hvBR
                rcases hvBR with hv12 | hv34
                · simp only [mem_insert, mem_singleton] at hu hv12
                  rcases hu with rfl | rfl <;> rcases hv12 with rfl | rfl
                  · exact absurd rfl hvu
                  · exact absurd huvE h12_notE
                  · exact absurd (hE_sym huvE) h12_notE
                  · exact absurd rfl hvu
                · exact absurd huvE (hnone v hv34)
              · rw [hB3eq] at hvB3; simp only [mem_insert, mem_singleton] at hvB3
                exact mem_singleton.mpr (hvB3.resolve_right fun h => hu_notz2 (h ▸ huvE))
            have := h2.trans (card_le_card hsub); simp at this
          obtain ⟨w1, hw1_34, he1⟩ := hex_nb u1 (by simp)
          obtain ⟨w2, hw2_34, he2⟩ := hex_nb u2 (by simp)
          have hw1BR : w1 ∈ BR := hBReq ▸ mem_union_right _ hw1_34
          have hw2BR : w2 ∈ BR := hBReq ▸ mem_union_right _ hw2_34
          have hfw34 : freeA L c A u3 = freeA L c A u4 :=
            (hfree_compl z2 hz2 u3 hu3BR (hall2 u3 hu3BR) hz2u3).1.trans
              (hfree_compl z2 hz2 u4 hu4BR (hall2 u4 hu4BR) hz2u4).1.symm
          have hfw12 : freeA L c A w1 = freeA L c A w2 := by
            simp only [mem_insert, mem_singleton] at hw1_34 hw2_34
            rcases hw1_34 with rfl | rfl <;> rcases hw2_34 with rfl | rfl
            · rfl
            · exact hfw34
            · exact hfw34.symm
            · rfl
          exact hpair_kill z1 hz1 u1 hu1BR u2 hu2BR h12 (hall2 u1 hu1BR) (hall2 u2 hu2BR)
            (hnb_in_cone z1 hz1 u1 hu1BR hz1u1) (hnb_in_cone z1 hz1 u2 hu2BR hz1u2)
            (hfree_compl z1 hz1 u1 hu1BR (hall2 u1 hu1BR) hz1u1).1
            (hfree_compl z1 hz1 u2 hu2BR (hall2 u2 hu2BR) hz1u2).1
            w1 (mem_inter.mp hw1BR).1 w2 (mem_inter.mp hw2BR).1
            (fun h => disjoint_left.mp hdisj_N hu1m (h ▸ (hN2eq.symm ▸ hw1_34)))
            (fun h => (mem_sdiff.mp hz1).2 (h ▸ (mem_inter.mp hw1BR).2))
            (fun h => disjoint_left.mp hdisj_N hu2m (h ▸ (hN2eq.symm ▸ hw2_34)))
            (fun h => (mem_sdiff.mp hz1).2 (h ▸ (mem_inter.mp hw2BR).2))
            he1 he2 (by have := (hBR_info w1 hw1BR).2; have := hall2 w1 hw1BR; omega) hfw12
        · -- |B3| = 1: B3 = {z0}, deg_{BR}(z0) ∈ {2, 3} (cannot be 4!)
          have hB3_1 : B3.card = 1 := by have : 1 ≤ B3.card := card_pos.mpr ⟨z0, hz0⟩; omega
          have hB3eq : B3 = {z0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz0) (by rw [hB3_1, card_singleton])).symm
          let Nz := BR.filter fun u => ({z0, u} : Block) ∈ E
          have hNz_ge2 : 2 ≤ Nz.card := hB3_nb_BR z0 hz0
          have hNz_le3 : Nz.card ≤ 3 := by
            by_contra hgt
            have heq : Nz = BR := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
            obtain ⟨u, huBR⟩ := card_pos.mp (by omega : 0 < BR.card)
            have h2 := hdegB_ge2 u (mem_inter.mp huBR).1; rw [← hB_nb u (mem_inter.mp huBR).1] at h2
            have hsub : B.filter (fun v => v ≠ u ∧ ({u, v} : Block) ∈ E) ⊆ {z0} := by
              intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
              rcases hB_part v hvB with hvBR | hvB3
              · have hum : u ∈ Nz := heq.symm ▸ huBR
                have hvm : v ∈ Nz := heq.symm ▸ hvBR
                exact absurd huvE (hB3_nb_indep z0 hz0 u huBR v hvBR hvu.symm
                  (mem_filter.mp hum).2 (mem_filter.mp hvm).2)
              · exact hB3eq ▸ hvB3
            have := h2.trans (card_le_card hsub); simp at this
          by_cases hNz3 : Nz.card = 3
          · -- Nz has 3 vertices (all independent!), all must connect to the 4th vertex u4 => hpair_kill!
            obtain ⟨u4, hu4_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (filter_subset _ _ : Nz ⊆ BR), hBR4, hNz3] : (BR \ Nz).card = 1)
            have hu4m : u4 ∈ BR \ Nz := by rw [hu4_eq]; simp
            have hu4BR := (mem_sdiff.mp hu4m).1
            obtain ⟨u1, hu1Nz, u2, hu2Nz, h12⟩ := one_lt_card.mp (by omega : 1 < Nz.card)
            have hu1BR := (mem_filter.mp hu1Nz).1; have hz0u1 := (mem_filter.mp hu1Nz).2
            have hu2BR := (mem_filter.mp hu2Nz).1; have hz0u2 := (mem_filter.mp hu2Nz).2
            have hto_u4 : ∀ u ∈ Nz, ({u, u4} : Block) ∈ E := by
              intro u huNz
              have huBR := (mem_filter.mp huNz).1; have hzu := (mem_filter.mp huNz).2
              by_contra hnot
              have h2 := hdegB_ge2 u (mem_inter.mp huBR).1; rw [← hB_nb u (mem_inter.mp huBR).1] at h2
              have hsub : B.filter (fun v => v ≠ u ∧ ({u, v} : Block) ∈ E) ⊆ {z0} := by
                intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
                rcases hB_part v hvB with hvBR | hvB3
                · by_cases hvNz : v ∈ Nz
                  · exact absurd huvE (hB3_nb_indep z0 hz0 u huBR v hvBR hvu.symm hzu (mem_filter.mp hvNz).2)
                  · have hvu4 : v = u4 := mem_singleton.mp (hu4_eq ▸ mem_sdiff.mpr ⟨hvBR, hvNz⟩)
                    exact absurd (hvu4 ▸ huvE) hnot
                · exact hB3eq ▸ hvB3
              have := h2.trans (card_le_card hsub); simp at this
            exact hpair_kill z0 hz0 u1 hu1BR u2 hu2BR h12 (hall2 u1 hu1BR) (hall2 u2 hu2BR)
              (hnb_in_cone z0 hz0 u1 hu1BR hz0u1) (hnb_in_cone z0 hz0 u2 hu2BR hz0u2)
              (hfree_compl z0 hz0 u1 hu1BR (hall2 u1 hu1BR) hz0u1).1
              (hfree_compl z0 hz0 u2 hu2BR (hall2 u2 hu2BR) hz0u2).1
              u4 (mem_inter.mp hu4BR).1 u4 (mem_inter.mp hu4BR).1
              (fun h => (mem_sdiff.mp hu4m).2 (h ▸ hu1Nz))
              (fun h => (mem_sdiff.mp hz0).2 (h ▸ (mem_inter.mp hu4BR).2))
              (fun h => (mem_sdiff.mp hu4m).2 (h ▸ hu2Nz))
              (fun h => (mem_sdiff.mp hz0).2 (h ▸ (mem_inter.mp hu4BR).2))
              (hto_u4 u1 hu1Nz) (hto_u4 u2 hu2Nz)
              (by have := (hBR_info u4 hu4BR).2; have := hall2 u4 hu4BR; omega) rfl
          · -- Nz.card = 2: Nz = {u1, u2}, BR \ Nz = {u3, u4}.
            have hNz2 : Nz.card = 2 := by omega
            obtain ⟨u1, u2, h12, hNzeq⟩ := card_eq_two.mp hNz2
            obtain ⟨u3, u4, h34, hRemeq⟩ := card_eq_two.mp (by rw [card_sdiff_of_subset (filter_subset _ _ : Nz ⊆ BR), hBR4, hNz2] : (BR \ Nz).card = 2)
            have hu1Nz : u1 ∈ Nz := by rw [hNzeq]; simp
            have hu2Nz : u2 ∈ Nz := by rw [hNzeq]; simp
            have hu3m : u3 ∈ BR \ Nz := by rw [hRemeq]; simp
            have hu4m : u4 ∈ BR \ Nz := by rw [hRemeq]; simp
            have hu1BR := (mem_filter.mp hu1Nz).1; have hz0u1 := (mem_filter.mp hu1Nz).2
            have hu2BR := (mem_filter.mp hu2Nz).1; have hz0u2 := (mem_filter.mp hu2Nz).2
            have hu3BR := (mem_sdiff.mp hu3m).1; have hu4BR := (mem_sdiff.mp hu4m).1
            have h12_notE := hB3_nb_indep z0 hz0 u1 hu1BR u2 hu2BR h12 hz0u1 hz0u2
            have hne_13 : u1 ≠ u3 := fun h => (mem_sdiff.mp hu3m).2 (h ▸ hu1Nz)
            have hne_14 : u1 ≠ u4 := fun h => (mem_sdiff.mp hu4m).2 (h ▸ hu1Nz)
            have hne_23 : u2 ≠ u3 := fun h => (mem_sdiff.mp hu3m).2 (h ▸ hu2Nz)
            have hne_24 : u2 ≠ u4 := fun h => (mem_sdiff.mp hu4m).2 (h ▸ hu2Nz)
            have hex_nb : ∀ u ∈ Nz, ∃ w ∈ BR \ Nz, ({u, w} : Block) ∈ E := by
              intro u huNz
              have huBR := (mem_filter.mp huNz).1; have hzu := (mem_filter.mp huNz).2
              by_contra hnone; push Not at hnone
              have h2 := hdegB_ge2 u (mem_inter.mp huBR).1; rw [← hB_nb u (mem_inter.mp huBR).1] at h2
              have hsub : B.filter (fun v => v ≠ u ∧ ({u, v} : Block) ∈ E) ⊆ {z0} := by
                intro v hv; obtain ⟨hvB, hvu, huvE⟩ := mem_filter.mp hv
                rcases hB_part v hvB with hvBR | hvB3
                · by_cases hvNz : v ∈ Nz
                  · exact absurd huvE (hB3_nb_indep z0 hz0 u huBR v hvBR hvu.symm hzu (mem_filter.mp hvNz).2)
                  · exact absurd huvE (hnone v (mem_sdiff.mpr ⟨hvBR, hvNz⟩))
                · exact hB3eq ▸ hvB3
              have := h2.trans (card_le_card hsub); simp at this
            have hkill_same : ∀ w ∈ BR \ Nz, ({u1, w} : Block) ∈ E → ({u2, w} : Block) ∈ E → False := by
              intro w hw h1w h2w
              have hwBR := (mem_sdiff.mp hw).1
              exact hpair_kill z0 hz0 u1 hu1BR u2 hu2BR h12 (hall2 u1 hu1BR) (hall2 u2 hu2BR)
                (hnb_in_cone z0 hz0 u1 hu1BR hz0u1) (hnb_in_cone z0 hz0 u2 hu2BR hz0u2)
                (hfree_compl z0 hz0 u1 hu1BR (hall2 u1 hu1BR) hz0u1).1
                (hfree_compl z0 hz0 u2 hu2BR (hall2 u2 hu2BR) hz0u2).1
                w (mem_inter.mp hwBR).1 w (mem_inter.mp hwBR).1
                (fun h => (mem_sdiff.mp hw).2 (h ▸ hu1Nz))
                (fun h => (mem_sdiff.mp hz0).2 (h ▸ (mem_inter.mp hwBR).2))
                (fun h => (mem_sdiff.mp hw).2 (h ▸ hu2Nz))
                (fun h => (mem_sdiff.mp hz0).2 (h ▸ (mem_inter.mp hwBR).2))
                h1w h2w (by have := (hBR_info w hwBR).2; have := hall2 w hwBR; omega) rfl
            obtain ⟨w1, hw1m, h1w1⟩ := hex_nb u1 hu1Nz
            obtain ⟨w2, hw2m, h2w2⟩ := hex_nb u2 hu2Nz
            by_cases hw12 : w1 = w2
            · exact hkill_same w1 hw1m h1w1 (hw12 ▸ h2w2)
            · -- w1 ≠ w2 in {u3, u4}, neither is adjacent to both u1, u2 => w1 has only 1 neighbor in {z0, u1, u2},
              -- so {w1, w2} ∈ E! Then freeA w1, freeA w2 ⊆ freeA z0 (3 + 3 = 6 > 4)!
              have hw1BR := (mem_sdiff.mp hw1m).1; have hw2BR := (mem_sdiff.mp hw2m).1
              have hw1_not2 : ({u2, w1} : Block) ∉ E := fun h => hkill_same w1 hw1m h1w1 h
              have hw1_notz0 : ({w1, z0} : Block) ∉ E := fun h => (mem_sdiff.mp hw1m).2 (mem_filter.mpr ⟨hw1BR, hE_sym h⟩)
              have hw1w2E : ({w1, w2} : Block) ∈ E := by
                by_contra hnot
                have h2 := hdegB_ge2 w1 (mem_inter.mp hw1BR).1; rw [← hB_nb w1 (mem_inter.mp hw1BR).1] at h2
                have hsub : B.filter (fun v => v ≠ w1 ∧ ({w1, v} : Block) ∈ E) ⊆ {u1} := by
                  intro v hv; obtain ⟨hvB, hvw1, hw1vE⟩ := mem_filter.mp hv
                  rcases hB_part v hvB with hvBR | hvB3
                  · by_cases hvNz : v ∈ Nz
                    · rw [hNzeq] at hvNz; simp only [mem_insert, mem_singleton] at hvNz
                      rcases hvNz with hv1 | hv2
                      · exact mem_singleton.mpr hv1
                      · exact absurd (hv2 ▸ hE_sym hw1vE) hw1_not2
                    · have hvm : v ∈ ({u3, u4} : Block) := hRemeq ▸ mem_sdiff.mpr ⟨hvBR, hvNz⟩
                      have hw1_34 : w1 ∈ ({u3, u4} : Block) := hRemeq ▸ hw1m
                      have hw2_34 : w2 ∈ ({u3, u4} : Block) := hRemeq ▸ hw2m
                      have hvw2 : v = w2 := by
                        simp only [mem_insert, mem_singleton] at hvm hw1_34 hw2_34
                        rcases hw1_34 with rfl | rfl <;> rcases hw2_34 with rfl | rfl <;> rcases hvm with rfl | rfl <;>
                          first | rfl | exact absurd rfl hw12 | exact absurd rfl hvw1
                      exact absurd (hvw2 ▸ hw1vE) hnot
                  · rw [hB3eq] at hvB3; exact absurd (mem_singleton.mp hvB3 ▸ hw1vE) hw1_notz0
                have := h2.trans (card_le_card hsub); simp at this
              have hf1 := (hfree_compl z0 hz0 u1 hu1BR (hall2 u1 hu1BR) hz0u1).1
              have hf2 := (hfree_compl z0 hz0 u2 hu2BR (hall2 u2 hu2BR) hz0u2).1
              have hw1_sub : freeA L c A w1 ⊆ freeA L c A z0 := fun i hi => by
                by_contra hnz; exact disjoint_left.mp (hno_add_pair (fun (h : u1 = w1) => (mem_sdiff.mp hw1m).2 (h ▸ hu1Nz)) h1w1)
                  (hf1 ▸ mem_sdiff.mpr ⟨mem_univ _, hnz⟩) hi
              have hw2_sub : freeA L c A w2 ⊆ freeA L c A z0 := fun i hi => by
                by_contra hnz; exact disjoint_left.mp (hno_add_pair (fun (h : u2 = w2) => (mem_sdiff.mp hw2m).2 (h ▸ hu2Nz)) h2w2)
                  (hf2 ▸ mem_sdiff.mpr ⟨mem_univ _, hnz⟩) hi
              have hu_le := card_le_card (union_subset hw1_sub hw2_sub)
              rw [card_union_of_disjoint (hno_add_pair hw12 hw1w2E), (hB3_info z0 hz0).2.2] at hu_le
              have c1 := (hBR_info w1 hw1BR).2; have c2 := (hBR_info w2 hw2BR).2
              have d1 := hall2 w1 hw1BR; have d2 := hall2 w2 hw2BR; omega

/-- Any `R ⊆ V11 v₀` with `|R| ≤ 4` and `∀ u ∈ R, deg_T u ≤ 2` can be covered by a `7`-star `f : Fin 7 → V11 v₀`
    avoiding each color's triple cover `S_i`. -/
private lemma pick_cone_cover {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (_hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (c : ↑(TSet L) → Fin 7) (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (R : Block) (hRV : R ⊆ V11 v₀) (hR4 : R.card ≤ 4) (hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ f : Fin 7 → Point, Function.Injective f ∧ (∀ i, f i ∈ V11 v₀) ∧ (∀ i, f i ∉ S i) ∧
      R ⊆ univ.image f := by
  intro S
  have hV11 : (V11 v₀).card = 11 := by
    dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ∑ _A ∈ (TSet L).attach.filter fun A => c A = i, 3 :=
          sum_congr rfl fun A _ => triple_card_eq3 hmax A.2
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by simp
      _ ≤ 6 := by have := hc_pair i; omega
  have hS_inter : ∀ i j : Fin 7, i ≠ j → (S i ∩ S j).card ≤ 4 := fun i j hij => by
    apply cover_inter Subtype.val (hc_pair i) (hc_pair j)
    intro A hA B hB
    exact hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1 fun heq =>
      hij ((mem_filter.mp hA).2.symm.trans ((congrArg c (Subtype.ext heq)).trans (mem_filter.mp hB).2))
  have hfreq : ∀ v ∈ V11 v₀, (univ.filter fun i : Fin 7 => v ∈ S i).card ≤ 5 := fun v _ => by
    have hdeg5 : deg (TSet L) v ≤ 5 := by
      have hdisj : ((TSet L).filter fun a => v ∈ a : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
        intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v); rw [disjoint_left]; intro x hxa hxb
        have h2 : 2 ≤ (a ∩ b).card := (card_pair (Ne.symm (mem_erase.mp hxa).1)) ▸ card_le_card (by
          intro z hz; simp at hz; rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
          · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩)
        have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab; omega
      have hc : (((TSet L).filter fun a => v ∈ a).biUnion fun a => a.erase v).card = 2 * deg (TSet L) v := by
        rw [card_biUnion hdisj, sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, triple_card_eq3 hmax (mem_filter.mp ha).1],
          sum_const, smul_eq_mul, Nat.mul_comm]
      have hle : (((TSet L).filter fun a => v ∈ a).biUnion fun a => a.erase v).card ≤ 11 :=
        (card_le_card (fun x hx => by obtain ⟨_, _, hxa⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, mem_univ x⟩)).trans
          (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
      omega
    have hsub : univ.filter (fun i : Fin 7 => v ∈ S i) ⊆ ((TSet L).attach.filter fun A => v ∈ A.1).image c := by
      intro i hi; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hA).2⟩
    have hcard_att : ((TSet L).attach.filter fun A => v ∈ A.1).card = deg (TSet L) v :=
      card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
    exact ((card_le_card hsub).trans card_image_le).trans (by rw [hcard_att]; exact hdeg5)
  obtain ⟨f0, hf0_inj, hf0_all⟩ := pick_cone (by decide : (7 : ℕ) ≤ 8) hV11 S hS_le6 hS_inter hfreq
  let Good (f : Fin 7 → Point) : Prop := Function.Injective f ∧ (∀ i, f i ∈ V11 v₀) ∧ (∀ i, f i ∉ S i)
  let Sf : Finset (Fin 7 → Point) := univ.filter Good
  obtain ⟨f, hf_mem, hf_max⟩ := exists_max_image Sf (fun g => (R.filter fun u => u ∈ univ.image g).card)
    ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0_inj, fun i => (hf0_all i).1, fun i => (hf0_all i).2⟩⟩
  obtain ⟨hf_inj, hf_V, hf_S⟩ := (mem_filter.mp hf_mem).2
  refine ⟨f, hf_inj, hf_V, hf_S, ?_⟩
  intro u huR
  by_contra hunot
  have hGu : 5 ≤ (univ.filter fun i : Fin 7 => u ∉ S i).card := by
    have hsub : univ.filter (fun i : Fin 7 => u ∈ S i) ⊆ ((TSet L).attach.filter fun A => u ∈ A.1).image c := by
      intro i hi; obtain ⟨A, hA, huA⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, huA⟩, (mem_filter.mp hA).2⟩
    have hca : ((TSet L).attach.filter fun A => u ∈ A.1).card = deg (TSet L) u :=
      card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
    have hle2 : (univ.filter fun i : Fin 7 => u ∈ S i).card ≤ 2 :=
      ((card_le_card hsub).trans card_image_le).trans (by rw [hca]; exact hRd2 u huR)
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [card_univ, Fintype.card_fin] at hsp; omega
  have hhitR : (univ.filter fun i : Fin 7 => f i ∈ R).card ≤ 3 := by
    have hsub : (univ.filter fun i : Fin 7 => f i ∈ R).image f ⊆ R.erase u := by
      intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun h => hunot (mem_image.mpr ⟨i, mem_univ _, h⟩), (mem_filter.mp hi).2⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ hf_inj, card_erase_of_mem huR] at this; omega
  have hex_i : ∃ i : Fin 7, u ∉ S i ∧ f i ∉ R := by
    by_contra hnone; push Not at hnone
    have hsub : univ.filter (fun i : Fin 7 => u ∉ S i) ⊆ univ.filter (fun i : Fin 7 => f i ∈ R) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, hnone i (mem_filter.mp hi).2⟩
    have := card_le_card hsub; omega
  obtain ⟨i0, hi0u, hi0R⟩ := hex_i
  let f' : Fin 7 → Point := Function.update f i0 u
  have hf'_inj : Function.Injective f' := by
    intro a b hab
    dsimp only [f'] at hab
    by_cases ha : a = i0 <;> by_cases hb : b = i0
    · exact ha.trans hb.symm
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd (mem_image.mpr ⟨b, mem_univ _, hab.symm⟩) hunot
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd (mem_image.mpr ⟨a, mem_univ _, hab⟩) hunot
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hf_inj hab
  have hf'_V : ∀ i, f' i ∈ V11 v₀ := fun i => by
    dsimp only [f']
    by_cases h : i = i0
    · subst h; simp [hRV huR]
    · rw [Function.update_of_ne h]; exact hf_V i
  have hf'_S : ∀ i, f' i ∉ S i := fun i => by
    dsimp only [f']
    by_cases h : i = i0
    · subst h; simp [hi0u]
    · rw [Function.update_of_ne h]; exact hf_S i
  have hsub_R : insert u (R.filter fun x => x ∈ univ.image f) ⊆ R.filter fun x => x ∈ univ.image f' := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx'
    · exact mem_filter.mpr ⟨huR, mem_image.mpr ⟨i0, mem_univ _, by simp [f']⟩⟩
    · obtain ⟨hxR, hxim⟩ := mem_filter.mp hx'; obtain ⟨j, _, rfl⟩ := mem_image.mp hxim
      have hji0 : j ≠ i0 := fun h => hi0R (h ▸ hxR)
      exact mem_filter.mpr ⟨hxR, mem_image.mpr ⟨j, mem_univ _, by simp [f', hji0]⟩⟩
  have hlt := card_le_card hsub_R
  rw [card_insert_of_notMem (fun h => hunot (mem_filter.mp h).2)] at hlt
  change (R.filter fun x => x ∈ univ.image f).card + 1 ≤ (R.filter fun x => x ∈ univ.image f').card at hlt
  have hmax := hf_max f' (mem_filter.mpr ⟨mem_univ _, hf'_inj, hf'_V, hf'_S⟩)
  change (R.filter fun x => x ∈ univ.image f').card ≤ (R.filter fun x => x ∈ univ.image f).card at hmax
  omega

set_option maxHeartbeats 800000 in
/-- For `u₁, u₂ ∈ V11 v₀` distinct and `c₁, c₂ ∈ Fin 7` distinct with `u₁ ∉ S c₁, u₂ ∉ S c₂`,
    we can extend `c₁ ↦ u₁, c₂ ↦ u₂` to an injective `7`-star `f : Fin 7 → V11 v₀` avoiding `S_i`. -/
private lemma pick_cone_extend_5 {L : Space} {v₀ u₁ u₂ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (c : ↑(TSet L) → Fin 7) (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (h12 : u₁ ≠ u₂)
    (c1 c2 : Fin 7) (hc12 : c1 ≠ c2)
    (hu1S : u₁ ∉ ((TSet L).attach.filter fun A => c A = c1).biUnion Subtype.val)
    (hu2S : u₂ ∉ ((TSet L).attach.filter fun A => c A = c2).biUnion Subtype.val) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ f : Fin 7 → Point, Function.Injective f ∧ (∀ i, f i ∈ V11 v₀) ∧ (∀ i, f i ∉ S i) ∧
      f c1 = u₁ ∧ f c2 = u₂ := by
  intro S
  let Q : Block := V11 v₀ \ {u₁, u₂}
  have hU_sub : ({u₁, u₂} : Block) ⊆ V11 v₀ := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hQ9 : Q.card = 9 := by
    rw [card_sdiff_of_subset hU_sub, card_pair h12]; dsimp only [V11]
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  let I5 : Finset (Fin 7) := (univ.erase c1).erase c2
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ∑ _A ∈ (TSet L).attach.filter fun A => c A = i, 3 :=
          sum_congr rfl fun A _ => triple_card_eq3 hmax A.2
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by simp
      _ ≤ 6 := by have := hc_pair i; omega
  have hhall : ∀ J : Finset ↑I5, J.card ≤ (J.biUnion fun i => Q \ S i.1).card := by
    intro J
    by_cases hJ0 : J.card = 0
    · omega
    by_cases hJ3 : J.card ≤ 3
    · obtain ⟨i, hiJ⟩ := card_pos.mp (by omega : 0 < J.card)
      have h3 : 3 ≤ (Q \ S i.1).card := by
        have := card_sdiff_add_card_inter Q (S i.1)
        have hle : (Q ∩ S i.1).card ≤ 6 := (card_le_card inter_subset_right).trans (hS_le6 i.1)
        omega
      exact (hJ3.trans h3).trans (card_le_card fun x hx => mem_biUnion.mpr ⟨i, hiJ, hx⟩)
    · -- 4 ≤ J.card ≤ 5; suppose |⋃ (Q \ S_i)| < J.card => |⋃| ≤ 4, so W = Q \ ⋃ has card ≥ 5!
      by_contra hlt; push Not at hlt
      let U := J.biUnion fun i => Q \ S i.1
      let W := Q \ U
      have hU_sub : U ⊆ Q := fun x hx => by obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; exact (mem_sdiff.mp hxi).1
      have hW_cov : ∀ i ∈ J, W ⊆ S i.1 := fun i hi x hx => by
        by_contra hns; exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hns⟩⟩)
      have hJ_le5 : J.card ≤ 5 := by
        have : J.card ≤ I5.card := (card_le_card (subset_univ J)).trans (by rw [card_univ, Fintype.card_coe])
        have hI5 : I5.card = 5 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, mem_univ c2⟩), card_erase_of_mem (mem_univ c1), card_univ, Fintype.card_fin]
        omega
      have hU_lt : U.card < J.card := hlt
      have hW_ge5 : 5 ≤ W.card := by rw [card_sdiff_of_subset hU_sub, hQ9]; omega
      -- Every i ∈ J has W ⊆ S i, so |S i ∩ W| = |W| ≥ 5 => ≥ 4 pairs in W (or 6 if |W|=6)!
      by_cases hW5 : W.card = 5
      · -- J.card = 5 and |W| = 5 => each i ∈ J has |S i ∩ W| = 5 => ≥ 4 pairs in W => 5 * 4 = 20 > C(5, 2) = 10!
        have hsum_le := sum_color_pairs_le hlin c (J.image Subtype.val) W
        have hsum_ge : 4 * J.card ≤ ∑ i ∈ J.image Subtype.val,
            ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W).card).choose 2 := by
          rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
          calc 4 * J.card = ∑ _i ∈ J, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i.1, ((A.1 ∩ W).card).choose 2 :=
              sum_le_sum fun i hi => four_pairs_of_five_in_S hmax c hc_pair i.1 W
                (by rw [inter_eq_left.mpr (hW_cov i hi), hW5])
        have hc5 : (5 : ℕ).choose 2 = 10 := by decide
        rw [hW5, hc5] at hsum_le; omega
      · -- |W| ≥ 6 => pick W6 ⊆ W of card 6; J.card ≥ 4 => 4 * 6 = 24 > C(6, 2) = 15!
        obtain ⟨W6, hW6sub, hW6card⟩ := exists_subset_card_eq (by omega : 6 ≤ W.card)
        have hsum_le := sum_color_pairs_le hlin c (J.image Subtype.val) W6
        have hsum_ge : 6 * J.card ≤ ∑ i ∈ J.image Subtype.val,
            ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
          rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
          calc 6 * J.card = ∑ _i ∈ J, 6 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i.1, ((A.1 ∩ W6).card).choose 2 :=
              sum_le_sum fun i hi => six_pairs_of_six_in_S hmax c hc_pair i.1 W6
                (by rw [inter_eq_left.mpr (hW6sub.trans (hW_cov i hi)), hW6card])
        have hc6 : (6 : ℕ).choose 2 = 15 := by decide
        rw [hW6card, hc6] at hsum_le; omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : ↑I5 => Q \ S i.1)).mp hhall
  let f : Fin 7 → Point := fun i =>
    if h1 : i = c1 then u₁
    else if h2 : i = c2 then u₂
    else g ⟨i, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ i⟩⟩⟩
  have hQ_ne : ∀ x ∈ Q, x ≠ u₁ ∧ x ≠ u₂ := fun x hx => by
    have hn := (mem_sdiff.mp hx).2; simp only [mem_insert, mem_singleton, not_or] at hn; exact hn
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; simp only [f] at hab
    by_cases ha1 : a = c1 <;> by_cases hb1 : b = c1
    · exact ha1.trans hb1.symm
    · rw [dif_pos ha1, dif_neg hb1] at hab
      by_cases hb2 : b = c2
      · rw [dif_pos hb2] at hab; exact absurd hab h12
      · rw [dif_neg hb2] at hab
        exact absurd hab.symm (hQ_ne _ (mem_sdiff.mp (hg_mem _)).1).1
    · rw [dif_neg ha1, dif_pos hb1] at hab
      by_cases ha2 : a = c2
      · rw [dif_pos ha2] at hab; exact absurd hab.symm h12
      · rw [dif_neg ha2] at hab
        exact absurd hab (hQ_ne _ (mem_sdiff.mp (hg_mem _)).1).1
    · rw [dif_neg ha1, dif_neg hb1] at hab
      by_cases ha2 : a = c2 <;> by_cases hb2 : b = c2
      · exact ha2.trans hb2.symm
      · rw [dif_pos ha2, dif_neg hb2] at hab
        exact absurd hab.symm (hQ_ne _ (mem_sdiff.mp (hg_mem _)).1).2
      · rw [dif_neg ha2, dif_pos hb2] at hab
        exact absurd hab (hQ_ne _ (mem_sdiff.mp (hg_mem _)).1).2
      · rw [dif_neg ha2, dif_neg hb2] at hab
        exact congrArg Subtype.val (hg_inj hab)
  · intro i; simp only [f]
    split_ifs with h1 h2
    · exact hu1
    · exact hu2
    · exact (mem_sdiff.mp (mem_sdiff.mp (hg_mem ⟨i, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ i⟩⟩⟩)).1).1
  · intro i; simp only [f]
    split_ifs with h1 h2
    · subst h1; exact hu1S
    · subst h2; exact hu2S
    · exact (mem_sdiff.mp (hg_mem ⟨i, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ i⟩⟩⟩)).2
  · dsimp only [f]; rw [dif_pos rfl]
  · dsimp only [f]; rw [dif_neg hc12.symm, dif_pos rfl]

/- ## Section 10: Helpers and All General Paired-7 Profiles (`m ∈ {12, 13}`) -/

/-- `pick_cone_cover` variant that also minimizes `|avoid ∩ im f|` among all `7`-stars covering `R`. -/
private lemma pick_cone_cover_avoid {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (c : ↑(TSet L) → Fin 7) (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (R avoid : Block) (hRV : R ⊆ V11 v₀) (hR4 : R.card ≤ 4) (hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ f : Fin 7 → Point, Function.Injective f ∧ (∀ i, f i ∈ V11 v₀) ∧ (∀ i, f i ∉ S i) ∧
      R ⊆ univ.image f ∧
      ∀ (i : Fin 7) (w : Point), f i ∈ avoid \ R → w ∈ V11 v₀ \ avoid → w ∉ univ.image f → w ∈ S i := by
  intro S
  obtain ⟨f0, hf0_inj, hf0_V, hf0_S, hf0_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hRV hR4 hRd2
  let Good (f : Fin 7 → Point) : Prop :=
    Function.Injective f ∧ (∀ i, f i ∈ V11 v₀) ∧ (∀ i, f i ∉ S i) ∧ R ⊆ univ.image f
  let Sf : Finset (Fin 7 → Point) := univ.filter Good
  have hf0_mem : f0 ∈ Sf := mem_filter.mpr ⟨mem_univ _, hf0_inj, hf0_V, hf0_S, hf0_R⟩
  obtain ⟨f, hf_mem, hf_max⟩ := exists_max_image Sf (fun g => (univ.filter fun i : Fin 7 => g i ∉ avoid).card) ⟨f0, hf0_mem⟩
  obtain ⟨hf_inj, hf_V, hf_S, hf_R⟩ := (mem_filter.mp hf_mem).2
  refine ⟨f, hf_inj, hf_V, hf_S, hf_R, ?_⟩
  intro i0 w hfi0 hwV hwnot
  by_contra hwS
  let f' : Fin 7 → Point := Function.update f i0 w
  have hf'_inj : Function.Injective f' := by
    intro a b hab; dsimp only [f'] at hab
    by_cases ha : a = i0 <;> by_cases hb : b = i0
    · exact ha.trans hb.symm
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd (mem_image.mpr ⟨b, mem_univ _, hab.symm⟩) hwnot
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd (mem_image.mpr ⟨a, mem_univ _, hab⟩) hwnot
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hf_inj hab
  have hf'_V : ∀ i, f' i ∈ V11 v₀ := fun i => by
    dsimp only [f']; by_cases h : i = i0
    · subst h; simp [(mem_sdiff.mp hwV).1]
    · rw [Function.update_of_ne h]; exact hf_V i
  have hf'_S : ∀ i, f' i ∉ S i := fun i => by
    dsimp only [f']; by_cases h : i = i0
    · subst h; simp [hwS]
    · rw [Function.update_of_ne h]; exact hf_S i
  have hf'_R : R ⊆ univ.image f' := fun u hu => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hf_R hu)
    have hji0 : j ≠ i0 := fun h => (mem_sdiff.mp hfi0).2 (h ▸ hu)
    exact mem_image.mpr ⟨j, mem_univ _, by dsimp only [f']; rw [Function.update_of_ne hji0]⟩
  have hsub : insert i0 (univ.filter fun i : Fin 7 => f i ∉ avoid) ⊆
      univ.filter fun i : Fin 7 => f' i ∉ avoid := by
    intro j hj; rcases mem_insert.mp hj with rfl | hj'
    · exact mem_filter.mpr ⟨mem_univ _, by dsimp only [f']; rw [Function.update_self]; exact (mem_sdiff.mp hwV).2⟩
    · have hji0 : j ≠ i0 := fun h => (mem_filter.mp hj').2 (h ▸ (mem_sdiff.mp hfi0).1)
      exact mem_filter.mpr ⟨mem_univ _, by dsimp only [f']; rw [Function.update_of_ne hji0]; exact (mem_filter.mp hj').2⟩
  have hnot_i0 : i0 ∉ univ.filter fun i : Fin 7 => f i ∉ avoid := fun h => (mem_filter.mp h).2 (mem_sdiff.mp hfi0).1
  have hlt := card_le_card hsub
  rw [card_insert_of_notMem hnot_i0] at hlt
  have hmax := hf_max f' (mem_filter.mpr ⟨mem_univ _, hf'_inj, hf'_V, hf'_S, hf'_R⟩)
  change (univ.filter fun i : Fin 7 => f i ∉ avoid).card + 1 ≤ _ at hlt
  omega

set_option maxHeartbeats 800000 in
/-- Extend `c1 ↦ u₁, c2 ↦ u₂, c3 ↦ u₃` to an injective `7`-star `f : Fin 7 → V11 v₀` avoiding `S_i`. -/
private lemma pick_cone_extend_4 {L : Space} {v₀ u₁ u₂ u₃ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (c : ↑(TSet L) → Fin 7) (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (hu3 : u₃ ∈ V11 v₀)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (c1 c2 c3 : Fin 7) (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc23 : c2 ≠ c3)
    (hu1S : u₁ ∉ ((TSet L).attach.filter fun A => c A = c1).biUnion Subtype.val)
    (hu2S : u₂ ∉ ((TSet L).attach.filter fun A => c A = c2).biUnion Subtype.val)
    (hu3S : u₃ ∉ ((TSet L).attach.filter fun A => c A = c3).biUnion Subtype.val) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ f : Fin 7 → Point, Function.Injective f ∧ (∀ i, f i ∈ V11 v₀) ∧ (∀ i, f i ∉ S i) ∧
      f c1 = u₁ ∧ f c2 = u₂ ∧ f c3 = u₃ := by
  intro S
  let Q : Block := V11 v₀ \ {u₁, u₂, u₃}
  have hU_sub : ({u₁, u₂, u₃} : Block) ⊆ V11 v₀ := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hQ8 : Q.card = 8 := by
    rw [card_sdiff_of_subset hU_sub, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  let I4 : Finset (Fin 7) := ((univ.erase c1).erase c2).erase c3
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ∑ _A ∈ (TSet L).attach.filter fun A => c A = i, 3 :=
          sum_congr rfl fun A _ => triple_card_eq3 hmax A.2
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by simp
      _ ≤ 6 := by have := hc_pair i; omega
  have hhall : ∀ J : Finset ↑I4, J.card ≤ (J.biUnion fun i => Q \ S i.1).card := by
    intro J
    by_cases hJ0 : J.card = 0
    · omega
    by_cases hJ2 : J.card ≤ 2
    · obtain ⟨i, hiJ⟩ := card_pos.mp (by omega : 0 < J.card)
      have h2 : 2 ≤ (Q \ S i.1).card := by
        have := card_sdiff_add_card_inter Q (S i.1)
        have hle : (Q ∩ S i.1).card ≤ 6 := (card_le_card inter_subset_right).trans (hS_le6 i.1)
        omega
      exact (hJ2.trans h2).trans (card_le_card fun x hx => mem_biUnion.mpr ⟨i, hiJ, hx⟩)
    · by_contra hlt; push Not at hlt
      let U := J.biUnion fun i => Q \ S i.1
      let W := Q \ U
      have hU_sub' : U ⊆ Q := fun x hx => by obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; exact (mem_sdiff.mp hxi).1
      have hW_cov : ∀ i ∈ J, W ⊆ S i.1 := fun i hi x hx => by
        by_contra hns; exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hns⟩⟩)
      have hJ_le4 : J.card ≤ 4 := by
        have : J.card ≤ I4.card := (card_le_card (subset_univ J)).trans (by rw [card_univ, Fintype.card_coe])
        have hI4 : I4.card = 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hc23.symm, mem_erase.mpr ⟨hc13.symm, mem_univ c3⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, mem_univ c2⟩), card_erase_of_mem (mem_univ c1),
            card_univ, Fintype.card_fin]
        omega
      have hU_lt : U.card < J.card := hlt
      have hW_ge5 : 5 ≤ W.card := by rw [card_sdiff_of_subset hU_sub', hQ8]; omega
      by_cases hW5 : W.card = 5
      · -- J.card = 4 and |W| = 5 => 4 * 4 = 16 > C(5, 2) = 10!
        have hJ4 : J.card = 4 := by rw [card_sdiff_of_subset hU_sub', hQ8] at hW5; omega
        have hsum_le := sum_color_pairs_le hlin c (J.image Subtype.val) W
        have hsum_ge : 4 * J.card ≤ ∑ i ∈ J.image Subtype.val,
            ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W).card).choose 2 := by
          rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
          calc 4 * J.card = ∑ _i ∈ J, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i.1, ((A.1 ∩ W).card).choose 2 :=
              sum_le_sum fun i hi => four_pairs_of_five_in_S hmax c hc_pair i.1 W
                (by rw [inter_eq_left.mpr (hW_cov i hi), hW5])
        have hc5 : (5 : ℕ).choose 2 = 10 := by decide
        rw [hW5, hc5] at hsum_le; omega
      · -- |W| ≥ 6 and J.card ≥ 3 => 3 * 6 = 18 > C(6, 2) = 15!
        obtain ⟨W6, hW6sub, hW6card⟩ := exists_subset_card_eq (by omega : 6 ≤ W.card)
        have hsum_le := sum_color_pairs_le hlin c (J.image Subtype.val) W6
        have hsum_ge : 6 * J.card ≤ ∑ i ∈ J.image Subtype.val,
            ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
          rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
          calc 6 * J.card = ∑ _i ∈ J, 6 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i.1, ((A.1 ∩ W6).card).choose 2 :=
              sum_le_sum fun i hi => six_pairs_of_six_in_S hmax c hc_pair i.1 W6
                (by rw [inter_eq_left.mpr (hW6sub.trans (hW_cov i hi)), hW6card])
        have hc6 : (6 : ℕ).choose 2 = 15 := by decide
        rw [hW6card, hc6] at hsum_le; omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : ↑I4 => Q \ S i.1)).mp hhall
  let f : Fin 7 → Point := fun i =>
    if h1 : i = c1 then u₁
    else if h2 : i = c2 then u₂
    else if h3 : i = c3 then u₃
    else g ⟨i, mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ i⟩⟩⟩⟩
  have hQ_ne : ∀ x ∈ Q, x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃ := fun x hx => by
    have hn := (mem_sdiff.mp hx).2; simp only [mem_insert, mem_singleton, not_or] at hn; exact hn
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; dsimp only [f] at hab
    by_cases ha1 : a = c1 <;> by_cases hb1 : b = c1
    · exact ha1.trans hb1.symm
    · rw [dif_pos ha1, dif_neg hb1] at hab
      by_cases hb2 : b = c2
      · rw [dif_pos hb2] at hab; exact absurd hab h12
      · rw [dif_neg hb2] at hab
        by_cases hb3 : b = c3
        · rw [dif_pos hb3] at hab; exact absurd hab h13
        · rw [dif_neg hb3] at hab
          exact absurd hab.symm (hQ_ne _ (mem_sdiff.mp (hg_mem ⟨b, mem_erase.mpr ⟨hb3, mem_erase.mpr ⟨hb2, mem_erase.mpr ⟨hb1, mem_univ _⟩⟩⟩⟩)).1).1
    · rw [dif_neg ha1, dif_pos hb1] at hab
      by_cases ha2 : a = c2
      · rw [dif_pos ha2] at hab; exact absurd hab.symm h12
      · rw [dif_neg ha2] at hab
        by_cases ha3 : a = c3
        · rw [dif_pos ha3] at hab; exact absurd hab.symm h13
        · rw [dif_neg ha3] at hab
          exact absurd hab (hQ_ne _ (mem_sdiff.mp (hg_mem ⟨a, mem_erase.mpr ⟨ha3, mem_erase.mpr ⟨ha2, mem_erase.mpr ⟨ha1, mem_univ _⟩⟩⟩⟩)).1).1
    · rw [dif_neg ha1, dif_neg hb1] at hab
      by_cases ha2 : a = c2 <;> by_cases hb2 : b = c2
      · exact ha2.trans hb2.symm
      · rw [dif_pos ha2, dif_neg hb2] at hab
        by_cases hb3 : b = c3
        · rw [dif_pos hb3] at hab; exact absurd hab h23
        · rw [dif_neg hb3] at hab
          exact absurd hab.symm (hQ_ne _ (mem_sdiff.mp (hg_mem ⟨b, mem_erase.mpr ⟨hb3, mem_erase.mpr ⟨hb2, mem_erase.mpr ⟨hb1, mem_univ _⟩⟩⟩⟩)).1).2.1
      · rw [dif_neg ha2, dif_pos hb2] at hab
        by_cases ha3 : a = c3
        · rw [dif_pos ha3] at hab; exact absurd hab.symm h23
        · rw [dif_neg ha3] at hab
          exact absurd hab (hQ_ne _ (mem_sdiff.mp (hg_mem ⟨a, mem_erase.mpr ⟨ha3, mem_erase.mpr ⟨ha2, mem_erase.mpr ⟨ha1, mem_univ _⟩⟩⟩⟩)).1).2.1
      · rw [dif_neg ha2, dif_neg hb2] at hab
        by_cases ha3 : a = c3 <;> by_cases hb3 : b = c3
        · exact ha3.trans hb3.symm
        · rw [dif_pos ha3, dif_neg hb3] at hab
          exact absurd hab.symm (hQ_ne _ (mem_sdiff.mp (hg_mem ⟨b, mem_erase.mpr ⟨hb3, mem_erase.mpr ⟨hb2, mem_erase.mpr ⟨hb1, mem_univ _⟩⟩⟩⟩)).1).2.2
        · rw [dif_neg ha3, dif_pos hb3] at hab
          exact absurd hab (hQ_ne _ (mem_sdiff.mp (hg_mem ⟨a, mem_erase.mpr ⟨ha3, mem_erase.mpr ⟨ha2, mem_erase.mpr ⟨ha1, mem_univ _⟩⟩⟩⟩)).1).2.2
        · rw [dif_neg ha3, dif_neg hb3] at hab
          exact congrArg Subtype.val (hg_inj hab)
  · intro i; dsimp only [f]
    split_ifs with h1 h2 h3
    · exact hu1
    · exact hu2
    · exact hu3
    · exact (mem_sdiff.mp (mem_sdiff.mp (hg_mem ⟨i, mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ i⟩⟩⟩⟩)).1).1
  · intro i; dsimp only [f]
    split_ifs with h1 h2 h3
    · subst h1; exact hu1S
    · subst h2; exact hu2S
    · subst h3; exact hu3S
    · exact (mem_sdiff.mp (hg_mem ⟨i, mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ i⟩⟩⟩⟩)).2
  · dsimp only [f]; rw [dif_pos rfl]
  · dsimp only [f]; rw [dif_neg hc12.symm, dif_pos rfl]
  · dsimp only [f]; rw [dif_neg hc13.symm, dif_neg hc23.symm, dif_pos rfl]

/-- Star assignment at `v₀` from an injective `7`-star `f`. -/
private def starA (v₀ : Point) (f : Fin 7 → Point) : Assign :=
  univ.image fun i : Fin 7 => ({v₀, f i}, i)

/-- Combining `starA v₀ f` with non-cone edges `E0` gives a valid `A₀` with explicit residual degree bounds. -/
private lemma valid_starA_union {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (c : ↑(TSet L) → Fin 7) (f : Fin 7 → Point)
    (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
    (hf_S : ∀ i, f i ∉ ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val)
    (E0 : Assign)
    (hE0_ok : ∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧
      (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1)
    (hE0_disj : ∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) :
    let A₀ := starA v₀ f ∪ E0
    Valid L c A₀ ∧
    (∀ i : Fin 7, ∃ u : Point, ({v₀, u}, i) ∈ A₀) ∧
    deg (PSet L \ edgesA A₀) v₀ ≤ 4 ∧
    (∀ v ∈ V11 v₀, deg (PSet L \ edgesA A₀) v + (if v ∈ univ.image f then 1 else 0) +
      (E0.filter fun p => v ∈ p.1).card ≤ deg (PSet L) v) := by
  intro A₀
  have hd0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  have hstar_ok : ∀ p ∈ starA v₀ f, p.1 ∈ PSet L ∧ ∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1 := by
    intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    refine ⟨cone_pair_mem hsize hlin hcov hd0 (mem_erase.mp (hf_V i)).1, fun T hT => ?_⟩
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · intro h; have := hv₀ T.1 (mem_filter.mp T.2).1 h; have := triple_card_eq3 hmax T.2; omega
    · intro h; exact hf_S i (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hval : Valid L c A₀ := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · rcases mem_union.mp hp with hs | he
      · exact hstar_ok p hs
      · exact ⟨(hE0_ok p he).1, (hE0_ok p he).2.2.1⟩
    · rcases mem_union.mp hp with hps | hpe <;> rcases mem_union.mp hq with hqs | hqe
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hps; obtain ⟨j, _, rfl⟩ := mem_image.mp hqs
        have hij : i ≠ j := fun h => hpq (by subst h; rfl)
        exact ⟨pair_ne_of_left_eq (mem_erase.mp (hf_V i)).1 (mem_erase.mp (hf_V j)).1 (fun h => hij (hf_inj h)),
          fun h => absurd h hij⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hps
        refine ⟨fun heq => (hE0_ok q hqe).2.1 (heq ▸ mem_insert_self v₀ _), fun hi => ?_⟩
        rw [disjoint_left]; intro x hx hxq; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hE0_ok q hqe).2.1 hxq
        · exact (hE0_ok q hqe).2.2.2 (hi ▸ hxq)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hqs
        refine ⟨fun heq => (hE0_ok p hpe).2.1 (heq.symm ▸ mem_insert_self v₀ _), fun hi => ?_⟩
        rw [disjoint_right]; intro x hx hxp; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hE0_ok p hpe).2.1 hxp
        · exact (hE0_ok p hpe).2.2.2 (hi.symm ▸ hxp)
      · exact hE0_disj p hpe q hqe hpq
  have hcone : ∀ i : Fin 7, ∃ u : Point, ({v₀, u}, i) ∈ A₀ := fun i =>
    ⟨f i, mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
  have hv0_deg : deg (PSet L \ edgesA A₀) v₀ ≤ 4 := by
    have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v₀
    have hsp := deg_sdiff_add_edgesA hval v₀
    have h7 : 7 ≤ deg (edgesA A₀) v₀ := by
      have hsub : (univ : Finset (Fin 7)).image (fun i => ({v₀, f i} : Block)) ⊆ (edgesA A₀).filter fun e => v₀ ∈ e := by
        intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_image.mpr ⟨({v₀, f i}, i), mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩), rfl⟩, by simp⟩
      have hinj : Function.Injective (fun i : Fin 7 => ({v₀, f i} : Block)) := fun i j heq =>
        hf_inj (insert_inj' (mem_erase.mp (hf_V i)).1 heq)
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hc; exact hc
    omega
  refine ⟨hval, hcone, hv0_deg, fun v hv => ?_⟩
  have hsp := deg_sdiff_add_edgesA hval v
  have hdisj_e : Disjoint ((edgesA (starA v₀ f)).filter fun e => v ∈ e) ((edgesA E0).filter fun e => v ∈ e) := by
    rw [disjoint_left]; intro e h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨q, hq, hqe⟩ := mem_image.mp (mem_filter.mp h2).1
    exact (hE0_ok q hq).2.1 (hqe.symm ▸ mem_insert_self v₀ _)
  have hun : ((edgesA (starA v₀ f)).filter fun e => v ∈ e) ∪ ((edgesA E0).filter fun e => v ∈ e) ⊆
      (edgesA A₀).filter fun e => v ∈ e := by
    intro e he; rcases mem_union.mp he with h1 | h2
    · exact mem_filter.mpr ⟨image_subset_image subset_union_left (mem_filter.mp h1).1, (mem_filter.mp h1).2⟩
    · exact mem_filter.mpr ⟨image_subset_image subset_union_right (mem_filter.mp h2).1, (mem_filter.mp h2).2⟩
  have hE0_card : (E0.filter fun p => v ∈ p.1).card ≤ ((edgesA E0).filter fun e => v ∈ e).card := by
    have hinj : Set.InjOn Prod.fst (↑(E0.filter fun p => v ∈ p.1) : Set Entry) := fun p hp q hq heq => by
      by_contra hne; exact (hE0_disj p (mem_filter.mp (mem_coe.mp hp)).1 q (mem_filter.mp (mem_coe.mp hq)).1 hne).1 heq
    have hsub : (E0.filter fun p => v ∈ p.1).image Prod.fst ⊆ (edgesA E0).filter fun e => v ∈ e := by
      intro e he; obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩, (mem_filter.mp hp).2⟩
    rw [← card_image_of_injOn hinj]; exact card_le_card hsub
  have hstar_card : (if v ∈ univ.image f then 1 else 0) ≤ ((edgesA (starA v₀ f)).filter fun e => v ∈ e).card := by
    split_ifs with hvim
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hvim
      exact card_pos.mpr ⟨{v₀, f i}, mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_image.mpr ⟨i, mem_univ _, rfl⟩, rfl⟩, by simp⟩⟩
    · omega
  have hle : ((edgesA (starA v₀ f)).filter fun e => v ∈ e).card + ((edgesA E0).filter fun e => v ∈ e).card ≤ deg (edgesA A₀) v :=
    (card_union_of_disjoint hdisj_e).symm.trans_le (card_le_card hun)
  omega

/-- Pick one edge `{u, w}` in a color `i ∈ D` (`|D| ≥ 4`) for `u` with `deg_G11 u ≥ 6`. -/
private lemma pick_one_edge {L : Space}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (c : ↑(TSet L) → Fin 7) (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (f : Fin 7 → Point) (D : Finset (Fin 7)) (hD4 : 4 ≤ D.card)
    (U : Block) (hU6 : 6 ≤ U.card) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ i ∈ D, ∃ w ∈ U, w ∉ S i ∧ w ≠ f i := by
  intro S
  by_contra hnone; push Not at hnone
  obtain ⟨U6, hU6sub, hU6c⟩ := exists_subset_card_eq hU6
  obtain ⟨D4, hD4sub, hD4c⟩ := exists_subset_card_eq hD4
  have h4p : ∀ i ∈ D4, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ U6).card).choose 2 := fun i hi => by
    apply four_pairs_of_five_in_S hmax c hc_pair i U6
    have hsub : U6.erase (f i) ⊆ U6 ∩ S i := fun y hy => by
      obtain ⟨hyf, hyU⟩ := mem_erase.mp hy
      exact mem_inter.mpr ⟨hyU, by by_contra hns; exact hyf (hnone i (hD4sub hi) y (hU6sub hyU) hns)⟩
    have h5 : 5 ≤ (U6.erase (f i)).card := by
      by_cases hfi : f i ∈ U6
      · rw [card_erase_of_mem hfi, hU6c]
      · rw [erase_eq_of_notMem hfi, hU6c]; decide
    exact h5.trans (card_le_card hsub)
  have hsum16 : 16 ≤ ∑ i ∈ D4, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ U6).card).choose 2 := by
    calc 16 = ∑ _i ∈ D4, 4 := by simp [hD4c]
      _ ≤ _ := sum_le_sum h4p
  have hle15 := sum_color_pairs_le hlin c D4 U6
  have hc6 : (6 : ℕ).choose 2 = 15 := by decide
  rw [hU6c, hc6] at hle15; omega

/-- Wrapper around `defect_hall` returning an exact-cardinality subset `J` and a total function `g : α → β`. -/
private lemma defect_hall_exact {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited β]
    (G : Finset α) (A : α → Finset β) (d : ℕ)
    (hhall : ∀ K ⊆ G, K.card - d ≤ (K.biUnion A).card) :
    ∃ J ⊆ G, J.card = G.card - d ∧ ∃ g : α → β, Set.InjOn g J ∧ ∀ i ∈ J, g i ∈ A i := by
  obtain ⟨G', hG'G, hG'c, g0, hg0_inj, hg0⟩ := defect_hall G A d hhall
  obtain ⟨J, hJG', hJc⟩ := exists_subset_card_eq hG'c
  let g : α → β := fun a => if h : a ∈ G' then g0 ⟨a, h⟩ else default
  refine ⟨J, hJG'.trans hG'G, hJc, g, fun a ha b hb hab => ?_, fun i hi => ?_⟩
  · have h1 := hJG' (mem_coe.mp ha); have h2 := hJG' (mem_coe.mp hb)
    dsimp only [g] at hab; rw [dif_pos h1, dif_pos h2] at hab
    exact congrArg Subtype.val (hg0_inj hab)
  · dsimp only [g]; rw [dif_pos (hJG' hi)]; exact hg0 ⟨i, hJG' hi⟩

/-- Pick 3 edges for `u ∈ R₁` (`deg_T u = 1`, `|N_u| = 8`) in 3 distinct colors of `D` (`|D| = 5`). -/
private lemma pick_three_edges_R1 {L : Space}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (c : ↑(TSet L) → Fin 7) (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (f : Fin 7 → Point) (D : Finset (Fin 7)) (hD5 : D.card = 5)
    (U : Block) (hU8 : U.card = 8) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ J : Finset (Fin 7), J ⊆ D ∧ J.card = 3 ∧
      ∃ g : Fin 7 → Point, Set.InjOn g J ∧ (∀ i ∈ J, g i ∈ U ∧ g i ∉ S i ∧ g i ≠ f i) := by
  intro S
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ∑ _A ∈ (TSet L).attach.filter fun A => c A = i, 3 :=
          sum_congr rfl fun A _ => triple_card_eq3 hmax A.2
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by simp
      _ ≤ 6 := by have := hc_pair i; omega
  let Av : Fin 7 → Block := fun i => (U \ S i).erase (f i)
  have hAv_pos : ∀ i : Fin 7, 1 ≤ (Av i).card := fun i => by
    have h1 : 2 ≤ (U \ S i).card := by
      have := card_sdiff_add_card_inter U (S i)
      have hle : (U ∩ S i).card ≤ 6 := (card_le_card inter_subset_right).trans (hS_le6 i)
      omega
    by_cases hfi : f i ∈ U \ S i
    · rw [show Av i = (U \ S i).erase (f i) from rfl, card_erase_of_mem hfi]; omega
    · rw [show Av i = (U \ S i).erase (f i) from rfl, erase_eq_of_notMem hfi]; omega
  obtain ⟨J, hJD, hJc, g, hg_inj, hg⟩ := defect_hall_exact D Av 2 (by
    intro J hJD
    by_cases hJ2 : J.card ≤ 2
    · omega
    by_cases hJ3 : J.card = 3
    · obtain ⟨i, hiJ⟩ := card_pos.mp (by omega : 0 < J.card)
      have := (hAv_pos i).trans (card_le_card (subset_biUnion_of_mem Av hiJ)); omega
    by_cases hJ4 : J.card = 4
    · by_contra hlt; push Not at hlt
      let B := J.biUnion Av
      have hB_sub : B ⊆ U := fun x hx => by obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; exact (mem_sdiff.mp (mem_of_mem_erase hxi)).1
      let W := U \ B
      change B.card < J.card - 2 at hlt
      have hW7 : 7 ≤ W.card := by rw [card_sdiff_of_subset hB_sub, hU8]; omega
      obtain ⟨W7, hW7sub, hW7c⟩ := exists_subset_card_eq hW7
      have h6p : ∀ i ∈ J, 6 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W7).card).choose 2 := fun i hi => by
        apply six_pairs_of_six_in_S hmax c hc_pair i W7
        have hsub : W7.erase (f i) ⊆ W7 ∩ S i := fun y hy => by
          obtain ⟨hyf, hyW⟩ := mem_erase.mp hy
          have hyU : y ∈ U := (mem_sdiff.mp (hW7sub hyW)).1
          have hyB : y ∉ B := (mem_sdiff.mp (hW7sub hyW)).2
          refine mem_inter.mpr ⟨hyW, ?_⟩
          by_contra hns; exact hyB (mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨hyf, mem_sdiff.mpr ⟨hyU, hns⟩⟩⟩)
        have h6 : 6 ≤ (W7.erase (f i)).card := by
          by_cases hfi : f i ∈ W7
          · rw [card_erase_of_mem hfi, hW7c]
          · rw [erase_eq_of_notMem hfi, hW7c]; decide
        exact h6.trans (card_le_card hsub)
      have hsum24 : 24 ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W7).card).choose 2 := by
        calc 24 = ∑ _i ∈ J, 6 := by simp [hJ4]
          _ ≤ _ := sum_le_sum h6p
      have hle21 := sum_color_pairs_le hlin c J W7
      have hc7 : (7 : ℕ).choose 2 = 21 := by decide
      rw [hW7c, hc7] at hle21; omega
    · -- J.card = 5 => |W| ≥ 6 => 5 * 4 = 20 > 15!
      have hJ5 : J.card = 5 := by have := card_le_card hJD; omega
      by_contra hlt; push Not at hlt
      let B := J.biUnion Av
      have hB_sub : B ⊆ U := fun x hx => by obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; exact (mem_sdiff.mp (mem_of_mem_erase hxi)).1
      let W := U \ B
      change B.card < J.card - 2 at hlt
      have hW6 : 6 ≤ W.card := by rw [card_sdiff_of_subset hB_sub, hU8]; omega
      obtain ⟨W6, hW6sub, hW6c⟩ := exists_subset_card_eq hW6
      have h4p : ∀ i ∈ J, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := fun i hi => by
        apply four_pairs_of_five_in_S hmax c hc_pair i W6
        have hsub : W6.erase (f i) ⊆ W6 ∩ S i := fun y hy => by
          obtain ⟨hyf, hyW⟩ := mem_erase.mp hy
          have hyU : y ∈ U := (mem_sdiff.mp (hW6sub hyW)).1
          have hyB : y ∉ B := (mem_sdiff.mp (hW6sub hyW)).2
          refine mem_inter.mpr ⟨hyW, ?_⟩
          by_contra hns; exact hyB (mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨hyf, mem_sdiff.mpr ⟨hyU, hns⟩⟩⟩)
        have h5 : 5 ≤ (W6.erase (f i)).card := by
          by_cases hfi : f i ∈ W6
          · rw [card_erase_of_mem hfi, hW6c]
          · rw [erase_eq_of_notMem hfi, hW6c]; decide
        exact h5.trans (card_le_card hsub)
      have hsum20 : 20 ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
        calc 20 = ∑ _i ∈ J, 4 := by simp [hJ5]
          _ ≤ _ := sum_le_sum h4p
      have hle15 := sum_color_pairs_le hlin c J W6
      have hc6 : (6 : ℕ).choose 2 = 15 := by decide
      rw [hW6c, hc6] at hle15; omega)
  refine ⟨J, hJD, by omega, g, hg_inj, fun i hi => ?_⟩
  have hgi := hg i hi
  exact ⟨(mem_sdiff.mp (mem_of_mem_erase hgi)).1, (mem_sdiff.mp (mem_of_mem_erase hgi)).2, (mem_erase.mp hgi).1⟩

/-- Pure `Finset (Fin 7)` 3-edge `K_4` lemma: given four 4-subsets `H1..H4 ⊆ Fin 7`, we can assign
    colors to `{1,2}`, `{3,4}`, and one cross-edge `(a, b) ∈ {1,2} × {3,4}` so that the cross-edge
    color differs from both `{1,2}` and `{3,4}`! -/
private lemma pick_three_edges_K4 (H1 H2 H3 H4 : Finset (Fin 7))
    (h1 : H1.card = 4) (h2 : H2.card = 4) (h3 : H3.card = 4) (h4 : H4.card = 4) :
    ∃ (c12 c34 cab : Fin 7) (a b : Fin 2),
      c12 ∈ H1 ∩ H2 ∧ c34 ∈ H3 ∩ H4 ∧ cab ≠ c12 ∧ cab ≠ c34 ∧
      cab ∈ (if a = 0 then H1 else H2) ∩ (if b = 0 then H3 else H4) := by
  have hinter : ∀ X Y : Finset (Fin 7), X.card = 4 → Y.card = 4 → (X ∩ Y).Nonempty := fun X Y hX hY => by
    apply card_pos.mp
    have := card_union_add_card_inter X Y
    have hu : (X ∪ Y).card ≤ 7 := (card_le_univ _).trans (by simp)
    omega
  obtain ⟨c12, hc12⟩ := hinter H1 H2 h1 h2
  obtain ⟨c34, hc34⟩ := hinter H3 H4 h3 h4
  by_cases hex : ∃ (a b : Fin 2) (cab : Fin 7), cab ≠ c12 ∧ cab ≠ c34 ∧
      cab ∈ (if a = 0 then H1 else H2) ∩ (if b = 0 then H3 else H4)
  · obtain ⟨a, b, cab, hne1, hne2, hmem⟩ := hex
    exact ⟨c12, c34, cab, a, b, hc12, hc34, hne1, hne2, hmem⟩
  · push Not at hex
    let X : Finset (Fin 7) := univ \ {c12, c34}
    let A : Finset (Fin 7) := (H1 ∪ H2) ∩ X
    let B : Finset (Fin 7) := (H3 ∪ H4) ∩ X
    have hAB_disj : Disjoint A B := by
      rw [disjoint_left]; intro c hcA hcB
      obtain ⟨hc12u, hcX⟩ := mem_inter.mp hcA
      obtain ⟨hc34u, _⟩ := mem_inter.mp hcB
      have hne : c ≠ c12 ∧ c ≠ c34 := by
        have := (mem_sdiff.mp hcX).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      rcases mem_union.mp hc12u with h1m | h2m <;> rcases mem_union.mp hc34u with h3m | h4m
      · exact hex 0 0 c hne.1 hne.2 (by simpa using mem_inter.mpr ⟨h1m, h3m⟩)
      · exact hex 0 1 c hne.1 hne.2 (by simpa using mem_inter.mpr ⟨h1m, h4m⟩)
      · exact hex 1 0 c hne.1 hne.2 (by simpa using mem_inter.mpr ⟨h2m, h3m⟩)
      · exact hex 1 1 c hne.1 hne.2 (by simpa using mem_inter.mpr ⟨h2m, h4m⟩)
    have hAB_sum : A.card + B.card ≤ X.card := by
      rw [← card_union_of_disjoint hAB_disj]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    by_cases heq : c12 = c34
    · subst heq
      have hX6 : X.card = 6 := by
        have : ({c12, c12} : Finset (Fin 7)) = {c12} := by ext z; simp
        rw [show X = univ \ {c12, c12} from rfl, this, card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, card_singleton]
      have hH_X : ∀ H : Finset (Fin 7), H.card = 4 → c12 ∈ H → (H ∩ X).card = 3 := fun H hH hc => by
        have : H ∩ X = H.erase c12 := by ext z; simp [X, mem_sdiff, mem_erase, and_comm]
        rw [this, card_erase_of_mem hc, hH]
      have h1X := hH_X H1 h1 (mem_inter.mp hc12).1
      have h2X := hH_X H2 h2 (mem_inter.mp hc12).2
      have h3X := hH_X H3 h3 (mem_inter.mp hc34).1
      have h4X := hH_X H4 h4 (mem_inter.mp hc34).2
      have hA_ge3 : 3 ≤ A.card := h1X ▸ card_le_card (inter_subset_inter_right subset_union_left)
      have hB_ge3 : 3 ≤ B.card := h3X ▸ card_le_card (inter_subset_inter_right subset_union_left)
      have hA3 : A.card = 3 := by omega
      have hB3 : B.card = 3 := by omega
      have h12X : (H1 ∩ X) ∩ (H2 ∩ X) = A := by
        have e1 : H1 ∩ X = A := eq_of_subset_of_card_le (inter_subset_inter_right subset_union_left) (by omega)
        have e2 : H2 ∩ X = A := eq_of_subset_of_card_le (inter_subset_inter_right subset_union_right) (by omega)
        rw [e1, e2, inter_self]
      have h34X : (H3 ∩ X) ∩ (H4 ∩ X) = B := by
        have e3 : H3 ∩ X = B := eq_of_subset_of_card_le (inter_subset_inter_right subset_union_left) (by omega)
        have e4 : H4 ∩ X = B := eq_of_subset_of_card_le (inter_subset_inter_right subset_union_right) (by omega)
        rw [e3, e4, inter_self]
      obtain ⟨x, hxA⟩ := card_pos.mp (by omega : 0 < A.card)
      obtain ⟨y, hyB⟩ := card_pos.mp (by omega : 0 < B.card)
      have hx12 : x ∈ H1 ∩ H2 := by
        have hm := h12X.symm ▸ hxA
        exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hm).1).1, (mem_inter.mp (mem_inter.mp hm).2).1⟩
      have hy34 : y ∈ H3 ∩ H4 := by
        have hm := h34X.symm ▸ hyB
        exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hm).1).1, (mem_inter.mp (mem_inter.mp hm).2).1⟩
      have hxne : x ≠ c12 := fun h => (mem_sdiff.mp (mem_inter.mp hxA).2).2 (by simp [h])
      have hyne : y ≠ c12 := fun h => (mem_sdiff.mp (mem_inter.mp hyB).2).2 (by simp [h])
      exact ⟨x, y, c12, 0, 0, hx12, hy34, hxne.symm, hyne.symm,
        by simpa using mem_inter.mpr ⟨(mem_inter.mp hc12).1, (mem_inter.mp hc34).1⟩⟩
    · have hX5 : X.card = 5 := by
        rw [show X = univ \ {c12, c34} from rfl, card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, card_pair heq]
      have hH_ge2 : ∀ H : Finset (Fin 7), H.card = 4 → 2 ≤ (H ∩ X).card := fun H hH => by
        have := card_sdiff_add_card_inter H {c12, c34}
        have hsub : H \ {c12, c34} = H ∩ X := by ext z; simp [X, mem_sdiff, mem_inter]
        have hle2 : (H ∩ {c12, c34}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair heq])
        rw [← hsub]; omega
      by_cases hA2 : A.card ≤ 2
      · have hc34_in1 : c34 ∈ H1 := by
          by_contra hnot
          have hsub : H1.erase c12 ⊆ H1 ∩ X := fun z hz => by
            obtain ⟨hz12, hz1⟩ := mem_erase.mp hz
            exact mem_inter.mpr ⟨hz1, mem_sdiff.mpr ⟨mem_univ _, by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hz12, fun h => hnot (h ▸ hz1)⟩⟩⟩
          have h1X_le : (H1 ∩ X).card ≤ A.card := card_le_card (inter_subset_inter_right subset_union_left)
          have := card_le_card hsub; rw [card_erase_of_mem (mem_inter.mp hc12).1, h1] at this; omega
        have hB_le3 : B.card ≤ 3 := by
          have hA_ge2 : 2 ≤ A.card := (hH_ge2 H1 h1).trans (card_le_card (inter_subset_inter_right subset_union_left))
          omega
        have h34_non : ((H3 ∩ X) ∩ (H4 ∩ X)).Nonempty := by
          apply card_pos.mp
          have hu := card_union_add_card_inter (H3 ∩ X) (H4 ∩ X)
          have hsub : (H3 ∩ X) ∪ (H4 ∩ X) ⊆ B := union_subset (inter_subset_inter_right subset_union_left) (inter_subset_inter_right subset_union_right)
          have hle := (card_le_card hsub).trans hB_le3
          have := hH_ge2 H3 h3; have := hH_ge2 H4 h4; omega
        obtain ⟨y, hy⟩ := h34_non
        have hy34 : y ∈ H3 ∩ H4 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hy).1).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
        have hyX : y ∈ X := (mem_inter.mp (mem_inter.mp hy).1).2
        have hyne : y ≠ c12 ∧ y ≠ c34 := by
          have := (mem_sdiff.mp hyX).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
        exact ⟨c12, y, c34, 0, 0, hc12, hy34, Ne.symm heq, hyne.2.symm,
          by simpa using mem_inter.mpr ⟨hc34_in1, (mem_inter.mp hc34).1⟩⟩
      · have hB2 : B.card ≤ 2 := by omega
        have hc12_in3 : c12 ∈ H3 := by
          by_contra hnot
          have hsub : H3.erase c34 ⊆ H3 ∩ X := fun z hz => by
            obtain ⟨hz34, hz3⟩ := mem_erase.mp hz
            exact mem_inter.mpr ⟨hz3, mem_sdiff.mpr ⟨mem_univ _, by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hnot (h ▸ hz3), hz34⟩⟩⟩
          have h3X_le : (H3 ∩ X).card ≤ B.card := card_le_card (inter_subset_inter_right subset_union_left)
          have := card_le_card hsub; rw [card_erase_of_mem (mem_inter.mp hc34).1, h3] at this; omega
        have hA_le3 : A.card ≤ 3 := by
          have hB_ge2 : 2 ≤ B.card := (hH_ge2 H3 h3).trans (card_le_card (inter_subset_inter_right subset_union_left))
          omega
        have h12_non : ((H1 ∩ X) ∩ (H2 ∩ X)).Nonempty := by
          apply card_pos.mp
          have hu := card_union_add_card_inter (H1 ∩ X) (H2 ∩ X)
          have hsub : (H1 ∩ X) ∪ (H2 ∩ X) ⊆ A := union_subset (inter_subset_inter_right subset_union_left) (inter_subset_inter_right subset_union_right)
          have hle := (card_le_card hsub).trans hA_le3
          have := hH_ge2 H1 h1; have := hH_ge2 H2 h2; omega
        obtain ⟨x, hx⟩ := h12_non
        have hx12 : x ∈ H1 ∩ H2 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
        have hxX : x ∈ X := (mem_inter.mp (mem_inter.mp hx).1).2
        have hxne : x ≠ c12 ∧ x ≠ c34 := by
          have := (mem_sdiff.mp hxX).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
        exact ⟨x, c34, c12, 0, 0, hx12, hc34, hxne.1.symm, heq,
          by simpa using mem_inter.mpr ⟨(mem_inter.mp hc12).1, hc12_in3⟩⟩

/-- Structural bounds on `R = {v ∈ V11 v₀ : deg_T v ≤ 2}` and `R₁ = {v ∈ V11 v₀ : deg_T v = 1}`
    when `12 ≤ m ≤ 13`, `¬ RigidCase L v₀`, and `L` has a paired `7`-coloring. -/
private lemma R_bounds_m12_13 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2) :
    let R := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    (∀ v ∈ V11 v₀, 1 ≤ deg (TSet L) v) ∧
    R.card ≤ 4 ∧
    (R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12) ∧
    R₁.card ≤ 2 ∧
    (R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧
      ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L) := by
  intro R R₁
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  have hT_sub_V11 : ∀ t ∈ TSet L, t ⊆ V11 v₀ := fun t ht x hx =>
    mem_erase.mpr ⟨fun h0 => by
      have := hv₀ t (mem_filter.mp ht).1 (h0 ▸ hx); have := triple_card_eq3 hmax ht; omega, mem_univ x⟩
  have hbi_eq : (TSet L).biUnion id = V11 v₀ := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx; exact hT_sub_V11 t ht hxt
    · dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, hsupp]
  have hsupp11 : ∀ v ∈ V11 v₀, 1 ≤ deg (TSet L) v := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (hbi_eq.symm ▸ hv)
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩
  have hV11_card : (V11 v₀).card = 11 := by
    dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  let Q : Block := V11 v₀ \ R
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hR1_sub : R₁ ⊆ R := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
  have hQ_card : Q.card = 11 - R.card := by rw [card_sdiff_of_subset hR_sub, hV11_card]
  have hsum_R : ∑ v ∈ R, deg (TSet L) v = 2 * R.card - R₁.card := by
    have hpt : ∀ v ∈ R, deg (TSet L) v + (if v ∈ R₁ then 1 else 0) = 2 := fun v hv => by
      have h1 := hsupp11 v (hR_sub hv); have h2 := (mem_filter.mp hv).2
      split_ifs with hr1
      · have := (mem_filter.mp hr1).2; omega
      · have hne : deg (TSet L) v ≠ 1 := fun h1' => hr1 (mem_filter.mpr ⟨hR_sub hv, h1'⟩)
        omega
    have hs := sum_congr rfl hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, inter_eq_right.mpr hR1_sub, sum_const, smul_eq_mul, mul_one] at hs
    omega
  -- Inequality 1: 3*m = ∑_{V11} deg_T ≤ (2|R| - |R₁|) + 5*(11 - |R|) => |R| ≤ 6
  have hR_le6 : R.card ≤ 6 := by
    have hsum_all : ∑ v : Point, deg (TSet L) v = 3 * (TSet L).card := sum_deg_triples hmax
    have hv0_split : ∑ v : Point, deg (TSet L) v = deg (TSet L) v₀ + ∑ v ∈ V11 v₀, deg (TSet L) v := by
      rw [← add_sum_erase univ _ (mem_univ v₀)]; rfl
    have hdisjRQ : Disjoint R Q := disjoint_sdiff
    have hunRQ : R ∪ Q = V11 v₀ := union_sdiff_of_subset hR_sub
    have hsum_RQ : ∑ v ∈ V11 v₀, deg (TSet L) v = (∑ v ∈ R, deg (TSet L) v) + ∑ v ∈ Q, deg (TSet L) v := by
      rw [← hunRQ, sum_union hdisjRQ]
    have hQ_le5 : ∑ v ∈ Q, deg (TSet L) v ≤ 5 * Q.card := by
      calc ∑ v ∈ Q, deg (TSet L) v ≤ ∑ _v ∈ Q, 5 := sum_le_sum fun v _ => by
            have := deg_pair_add_two_triple hsize hlin hcov hmax v; omega
        _ = 5 * Q.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hR1_leR : R₁.card ≤ R.card := card_le_card hR1_sub
    have hR_le11 : R.card ≤ 11 := (card_le_card hR_sub).trans hV11_card.le
    rw [hv0_split, hd0, zero_add, hsum_RQ, hsum_R] at hsum_all
    omega
  -- Inequality 2 (double count): 2*m + |TQ| ≤ (2|R| - |R₁|) + C(|Q|, 2) and m - |TQ| ≤ 2|R| - |R₁|
  let TQ : Space := (TSet L).filter fun t => t ⊆ Q
  have hsum_tR : ∑ t ∈ TSet L, (t ∩ R).card = ∑ v ∈ R, deg (TSet L) v := by
    simp_rw [card_eq_sum_ones]
    have h1 : ∀ t ∈ TSet L, ∑ _x ∈ t ∩ R, 1 = ∑ v ∈ R, if v ∈ t then 1 else 0 := fun t _ => by
      rw [sum_ite_mem, inter_comm]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter]
  have hpt_dc : ∀ t ∈ TSet L, 2 + (if t ⊆ Q then 1 else 0) ≤ (t ∩ R).card + (t ∩ Q).card.choose 2 := fun t ht => by
    have ht3 : t.card = 3 := triple_card_eq3 hmax ht
    have hpart : (t ∩ R).card + (t ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff),
        ← inter_union_distrib_left, union_sdiff_of_subset hR_sub, inter_eq_left.mpr (hT_sub_V11 t ht), ht3]
    have hsubQ_iff : t ⊆ Q ↔ (t ∩ Q).card = 3 := by
      constructor
      · intro h; rw [inter_eq_left.mpr h, ht3]
      · intro h; have heq := eq_of_subset_of_card_le inter_subset_left (by omega : t.card ≤ (t ∩ Q).card)
        exact heq.symm ▸ inter_subset_right
    split_ifs with hq
    · have h3 := hsubQ_iff.mp hq; rw [h3]
      have : (3 : ℕ).choose 2 = 3 := by decide
      omega
    · have hlt : (t ∩ Q).card < 3 := by
        have hle : (t ∩ Q).card ≤ 3 := by omega
        have hne : (t ∩ Q).card ≠ 3 := fun h3 => hq (hsubQ_iff.mpr h3)
        omega
      interval_cases hq' : (t ∩ Q).card <;> (try norm_num) <;> try omega
  have hdc1 : 2 * (TSet L).card + TQ.card ≤ (2 * R.card - R₁.card) + Q.card.choose 2 := by
    have hL : 2 * (TSet L).card + TQ.card = ∑ t ∈ TSet L, (2 + if t ⊆ Q then 1 else 0) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm, ← card_filter]
    have hR_le : ∑ t ∈ TSet L, ((t ∩ R).card + (t ∩ Q).card.choose 2) ≤ (2 * R.card - R₁.card) + Q.card.choose 2 := by
      rw [sum_add_distrib, hsum_tR, hsum_R]
      exact Nat.add_le_add_left ((sum_le_sum_of_subset (filter_subset _ _)).trans (sum_choose_two_triples_le hlin Q)) _
    exact hL.trans_le ((sum_le_sum hpt_dc).trans hR_le)
  have hdc2 : (TSet L).card ≤ TQ.card + (2 * R.card - R₁.card) := by
    have hsp := card_filter_add_card_filter_not (s := TSet L) (p := fun t => t ⊆ Q)
    change TQ.card + ((TSet L).filter fun t => ¬ t ⊆ Q).card = (TSet L).card at hsp
    have hle : ((TSet L).filter fun t => ¬ t ⊆ Q).card ≤ ∑ t ∈ TSet L, (t ∩ R).card := by
      calc ((TSet L).filter fun t => ¬ t ⊆ Q).card = ∑ _t ∈ (TSet L).filter fun t => ¬ t ⊆ Q, 1 := by simp
        _ ≤ ∑ t ∈ (TSet L).filter fun t => ¬ t ⊆ Q, (t ∩ R).card := sum_le_sum fun t ht => by
            obtain ⟨htT, hntQ⟩ := mem_filter.mp ht
            obtain ⟨x, hxt, hxnQ⟩ := not_subset.mp hntQ
            have hxR : x ∈ R := by
              by_contra hnot; exact hxnQ (mem_sdiff.mpr ⟨hT_sub_V11 t htT hxt, hnot⟩)
            exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, hxR⟩⟩
        _ ≤ ∑ t ∈ TSet L, (t ∩ R).card := sum_le_sum_of_subset (filter_subset _ _)
    rw [hsum_tR, hsum_R] at hle; omega
  have hR1_leR : R₁.card ≤ R.card := card_le_card hR1_sub
  -- From 3*m ≤ 2*(2|R| - |R₁|) + C(11-|R|, 2), rule out |R| = 5, 6 and prove |R| = 4 => R₁ = ∅ ∧ m = 12
  have hR_le4 : R.card ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hcase : R.card = 5 ∨ R.card = 6 := by omega
    rcases hcase with h5 | h6
    · have hQ6 : Q.card = 6 := by omega
      have hc6 : (6 : ℕ).choose 2 = 15 := by decide
      rw [hQ6, hc6] at hdc1; omega
    · have hQ5 : Q.card = 5 := by omega
      have hc5 : (5 : ℕ).choose 2 = 10 := by decide
      rw [hQ5, hc5] at hdc1; omega
  have hR4_imp : R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 := fun h4 => by
    have hQ7 : Q.card = 7 := by omega
    have hc7 : (7 : ℕ).choose 2 = 21 := by decide
    rw [hQ7, hc7] at hdc1
    exact ⟨card_eq_zero.mp (by omega), by omega⟩
  -- Helper: on an 8-pt set Q, at most 8 linear triples lie in Q!
  have hTQ_le8_of_Q8 : Q.card = 8 → TQ.card ≤ 8 := fun hQ8 => by
    have hdeg_le3 : ∀ q ∈ Q, deg TQ q ≤ 3 := fun q hq => by
      let Sq := TQ.filter fun t => q ∈ t
      have hcov_sub : Sq.biUnion (fun t => t.erase q) ⊆ Q.erase q := fun y hy => by
        obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp hy
        exact mem_erase.mpr ⟨(mem_erase.mp hyt).1, (mem_filter.mp (mem_filter.mp ht).1).2 (mem_of_mem_erase hyt)⟩
      have hdisj : (Sq : Set Block).PairwiseDisjoint (fun t => t.erase q) := fun a ha b hb hab => by
        rw [Function.onFun, disjoint_left]; intro y hya hyb
        have h2 : ({q, y} : Block) ⊆ a ∩ b := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
          · exact mem_inter.mpr ⟨mem_of_mem_erase hya, mem_of_mem_erase hyb⟩
        have hle := (card_le_card h2).trans (hlin a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
          b (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 hab)
        rw [card_pair (mem_erase.mp hya).1.symm] at hle; omega
      have hcard := card_le_card hcov_sub
      rw [card_biUnion hdisj, card_erase_of_mem hq, hQ8] at hcard
      have heq : ∑ t ∈ Sq, (t.erase q).card = 2 * deg TQ q := by
        calc ∑ t ∈ Sq, (t.erase q).card = ∑ _t ∈ Sq, 2 := sum_congr rfl fun t ht => by
              rw [card_erase_of_mem (mem_filter.mp ht).2, triple_card_eq3 hmax (mem_filter.mp (mem_filter.mp ht).1).1]
          _ = 2 * deg TQ q := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    have hsum : 3 * TQ.card = ∑ q ∈ Q, deg TQ q := by
      have h1 : 3 * TQ.card = ∑ t ∈ TQ, t.card := by
        rw [sum_congr rfl fun t ht => triple_card_eq3 hmax (mem_filter.mp ht).1, sum_const, smul_eq_mul, Nat.mul_comm]
      rw [h1]; simp_rw [card_eq_sum_ones]
      have h2 : ∀ t ∈ TQ, ∑ _x ∈ t, 1 = ∑ q ∈ Q, if q ∈ t then 1 else 0 := fun t ht => by
        rw [sum_ite_mem, inter_eq_right.mpr (mem_filter.mp ht).2]
      rw [sum_congr rfl h2, sum_comm]
      exact sum_congr rfl fun q _ => by rw [← sum_filter]
    have hle24 : ∑ q ∈ Q, deg TQ q ≤ 24 := by
      calc ∑ q ∈ Q, deg TQ q ≤ ∑ _q ∈ Q, 3 := sum_le_sum hdeg_le3
        _ = 24 := by rw [sum_const, smul_eq_mul, hQ8]
    omega
  -- Rule out R₁.card ≥ 3 and (R.card = 3, R₁.card = 2)
  have hR1_le2 : R₁.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hR3 : R.card = 3 := by
      have : R.card ≠ 4 := fun h4 => by rw [(hR4_imp h4).1, card_empty] at hgt; omega
      omega
    have hR1_3 : R₁.card = 3 := by omega
    have hQ8 : Q.card = 8 := by omega
    have hTQ8 := hTQ_le8_of_Q8 hQ8
    omega
  have hR1_eq2 : R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧
      ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L := fun h12 => by
    have hne4 : R.card ≠ 4 := fun h4 => by rw [(hR4_imp h4).1, card_empty] at h12; omega
    have hne3 : R.card ≠ 3 := fun h3 => by
      have hQ8 : Q.card = 8 := by omega
      have hTQ8 := hTQ_le8_of_Q8 hQ8
      have hm12_eq : (TSet L).card = 12 := by omega
      have hTQ_eq8 : TQ.card = 8 := by omega
      obtain ⟨u₁, u₂, hu12, hR1eq⟩ := card_eq_two.mp h12
      obtain ⟨u₃, hR3eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hR1_sub, h3, h12] : (R \ R₁).card = 1)
      have hu1R1 : u₁ ∈ R₁ := hR1eq ▸ mem_insert_self _ _
      have hu2R1 : u₂ ∈ R₁ := hR1eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hu3m : u₃ ∈ R \ R₁ := hR3eq ▸ mem_singleton_self _
      have hu3R := (mem_sdiff.mp hu3m).1; have hu3n1 := (mem_sdiff.mp hu3m).2
      have hd1 : deg (TSet L) u₁ = 1 := (mem_filter.mp hu1R1).2
      have hd2 : deg (TSet L) u₂ = 1 := (mem_filter.mp hu2R1).2
      have hd3 : deg (TSet L) u₃ = 2 := by
        have := hsupp11 u₃ (hR_sub hu3R); have := (mem_filter.mp hu3R).2
        have hne1 : deg (TSet L) u₃ ≠ 1 := fun h1 => hu3n1 (mem_filter.mpr ⟨hR_sub hu3R, h1⟩)
        omega
      have hu13 : u₁ ≠ u₃ := fun h => hu3n1 (h ▸ hu1R1)
      have hu23 : u₂ ≠ u₃ := fun h => hu3n1 (h ▸ hu2R1)
      have hReq : R = {u₁, u₂, u₃} := by
        symm; exact eq_of_subset_of_card_le
          (insert_subset (hR1_sub hu1R1) (insert_subset (hR1_sub hu2R1) (singleton_subset_iff.mpr hu3R)))
          (by rw [card_insert_of_notMem (by simp [hu12, hu13]), card_pair hu23, h3])
      have hTQ_eq : ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂, u₃}).card = 8 := by
        rwa [← hReq]
      exact hnr (Or.inr (Or.inl ⟨hm12_eq, u₁, u₂, u₃, hR_sub (hR1_sub hu1R1), hR_sub (hR1_sub hu2R1),
        hR_sub hu3R, hu12, hu13, hu23, hd1, hd2, hd3, hTQ_eq⟩))
    have hR2 : R.card = 2 := by omega
    have hReq1 : R₁ = R := eq_of_subset_of_card_le hR1_sub (by omega)
    obtain ⟨u₁, u₂, hu12, hReq⟩ := card_eq_two.mp hR2
    have hu1R : u₁ ∈ R := hReq ▸ mem_insert_self _ _
    have hu2R : u₂ ∈ R := hReq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hu1R1 : u₁ ∈ R₁ := hReq1.symm ▸ hu1R
    have hu2R1 : u₂ ∈ R₁ := hReq1.symm ▸ hu2R
    have hd1 : deg (TSet L) u₁ = 1 := (mem_filter.mp hu1R1).2
    have hd2 : deg (TSet L) u₂ = 1 := (mem_filter.mp hu2R1).2
    have hTQ_ne11 : TQ.card ≠ 11 := fun h11 =>
      hnr (Or.inr (Or.inr ⟨u₁, u₂, hR_sub hu1R, hR_sub hu2R, hu12, hd1, hd2, by rwa [← hReq]⟩))
    -- Also TQ.card ≤ 11 (since 12 triples on 9 pts = AG(2,3) has no paired 7-coloring!)
    have hTQ_le11 : TQ.card ≤ 11 := by
      have hQ9 : Q.card = 9 := by omega
      have hTQ_le12 : TQ.card ≤ 12 := by
        have hle := sum_choose_two_triples_le hlin Q
        have h3 : 3 * TQ.card ≤ ∑ t ∈ L, (t ∩ Q).card.choose 2 := by
          calc 3 * TQ.card = ∑ _t ∈ TQ, 3 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ = ∑ t ∈ TQ, (t ∩ Q).card.choose 2 := sum_congr rfl fun t ht => by
                rw [inter_eq_left.mpr (mem_filter.mp ht).2, triple_card_eq3 hmax (mem_filter.mp ht).1]; decide
            _ ≤ ∑ t ∈ TSet L, (t ∩ Q).card.choose 2 := sum_le_sum_of_subset (filter_subset _ _)
            _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
        have hc9 : (9 : ℕ).choose 2 = 36 := by decide
        rw [hQ9, hc9] at hle; omega
      by_contra hgt; push Not at hgt
      have hTQ12 : TQ.card = 12 := by omega
      have hTQ_3 : ∀ a ∈ TQ, a.card = 3 := fun a ha => triple_card_eq3 hmax (mem_filter.mp ha).1
      have hTQ_lin : Linear TQ := fun a ha b hb =>
        hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1
      have hW9 : (TQ.biUnion id).card ≤ 9 := (card_le_card (fun x hx => by
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx; exact (mem_filter.mp ht).2 hxt)).trans hQ9.le
      obtain ⟨hWcard, _, _, P, hPsub, hPcard, hPdisj, hPcov, _, hPbi⟩ := ag23_four_classes hTQ12 hTQ_3 hTQ_lin hW9
      have hWeqQ : TQ.biUnion id = Q := eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx; exact (mem_filter.mp ht).2 hxt) (by omega)
      -- Every pair of disjoint triples in TQ must belong to the same parallel class P r!
      have hsame_cls : ∀ a ∈ TQ, ∀ b ∈ TQ, a ≠ b → Disjoint a b → ∃ r : Fin 4, a ∈ P r ∧ b ∈ P r := by
        intro a ha b hb hab hdisj
        obtain ⟨r, _, har⟩ := mem_biUnion.mp (hPbi.symm ▸ ha)
        refine ⟨r, har, ?_⟩
        by_contra hbnr
        have hPr_cov : Q ⊆ (P r).biUnion id := fun q hq => (hPcov r).symm ▸ (hWeqQ.symm ▸ hq)
        have hb_in : b ⊆ ((P r).erase a).biUnion id := fun q hq => by
          obtain ⟨t, ht, hqt⟩ := mem_biUnion.mp (hPr_cov ((mem_filter.mp hb).2 hq))
          have hta : t ≠ a := fun h => disjoint_left.mp hdisj (h ▸ hqt) hq
          exact mem_biUnion.mpr ⟨t, mem_erase.mpr ⟨hta, ht⟩, hqt⟩
        have hsum3 : 3 ≤ ∑ t ∈ (P r).erase a, (b ∩ t).card := by
          have hsub : b ⊆ ((P r).erase a).biUnion fun t => b ∩ t := fun q hq => by
            obtain ⟨t, ht, hqt⟩ := mem_biUnion.mp (hb_in hq)
            exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hq, hqt⟩⟩
          exact (hTQ_3 b hb) ▸ (card_le_card hsub).trans card_biUnion_le
        have hle2 : ∑ t ∈ (P r).erase a, (b ∩ t).card ≤ 2 := by
          calc ∑ t ∈ (P r).erase a, (b ∩ t).card ≤ ∑ _t ∈ (P r).erase a, 1 := sum_le_sum fun t ht =>
                hTQ_lin b hb t (hPsub r (mem_of_mem_erase ht)) (fun h => hbnr (h ▸ mem_of_mem_erase ht))
            _ = ((P r).erase a).card := by simp
            _ = 2 := by rw [card_erase_of_mem har, hPcard r]
        omega
      -- At most 4 colors can have 2 triples from TQ (at most 1 per class P r since |P r| = 3)!
      let C2Q := univ.filter fun i : Fin 7 => ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card = 2
      have hC2Q_le4 : C2Q.card ≤ 4 := by
        have hcls : ∀ i ∈ C2Q, ∃ r : Fin 4, ∀ A ∈ (TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i, A.1 ∈ P r := by
          intro i hi
          obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp (mem_filter.mp hi).2
          have hAm := mem_filter.mp (hEq ▸ mem_insert_self _ _)
          have hBm := mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hdisj : Disjoint A.1 B.1 := by
            rw [disjoint_iff_inter_eq_empty]; by_contra hne
            exact hc_prop A B hAB (nonempty_iff_ne_empty.mpr hne) (hAm.2.2.trans hBm.2.2.symm)
          obtain ⟨r, hAr, hBr⟩ := hsame_cls A.1 hAm.2.1 B.1 hBm.2.1 (fun h => hAB (Subtype.ext h)) hdisj
          exact ⟨r, fun X hX => by rw [hEq, mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption⟩
        let fcls : Fin 7 → Fin 4 := fun i => if h : i ∈ C2Q then Classical.choose (hcls i h) else 0
        have hinj : Set.InjOn fcls C2Q := fun i hi j hj heq => by
          by_contra hij
          have hr : Classical.choose (hcls i hi) = Classical.choose (hcls j hj) := by
            have hi' : i ∈ C2Q := hi; have hj' : j ∈ C2Q := hj
            dsimp only [fcls] at heq; rw [dif_pos hi', dif_pos hj'] at heq; exact heq
          let r := Classical.choose (hcls i hi)
          have hi_sub : ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).image Subtype.val ⊆ P r := fun x hx => by
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hx; exact Classical.choose_spec (hcls i hi) A hA
          have hj_sub : ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = j).image Subtype.val ⊆ P r := fun x hx => by
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
            exact show A.1 ∈ P (Classical.choose (hcls i hi)) from hr.symm ▸ Classical.choose_spec (hcls j hj) A hA
          have hdisj_ij : Disjoint (((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).image Subtype.val)
              (((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = j).image Subtype.val) := by
            rw [disjoint_left]; intro x hx1 hx2
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hx1; obtain ⟨B, hB, hAB⟩ := mem_image.mp hx2
            have heqAB : A = B := Subtype.ext hAB.symm
            exact hij ((mem_filter.mp hA).2.2.symm.trans ((congrArg c heqAB).trans (mem_filter.mp hB).2.2))
          have h4 := card_le_card (union_subset hi_sub hj_sub)
          rw [card_union_of_disjoint hdisj_ij, card_image_of_injective _ Subtype.val_injective,
            card_image_of_injective _ Subtype.val_injective, (mem_filter.mp hi).2, (mem_filter.mp hj).2, hPcard r] at h4
          omega
        calc C2Q.card = (C2Q.image fcls).card := (card_image_of_injOn hinj).symm
          _ ≤ (univ : Finset (Fin 4)).card := card_le_univ _
          _ = 4 := by simp
      have hsum_TQ : TQ.card = ∑ i : Fin 7, ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card := by
        have h1 : TQ.card = ((TSet L).attach.filter fun A => A.1 ∈ TQ).card := by
          refine card_bij (fun t ht => ⟨t, (mem_filter.mp ht).1⟩) ?_ ?_ ?_
          · intro t ht; exact mem_filter.mpr ⟨mem_attach _ _, ht⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro A hA; exact ⟨A.1, (mem_filter.mp hA).2, rfl⟩
        rw [h1, ← card_biUnion (fun i _ j _ hij => by
          rw [Function.onFun, disjoint_left]; intro A hA1 hA2
          exact hij ((mem_filter.mp hA1).2.2.symm.trans (mem_filter.mp hA2).2.2))]
        congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun h => ⟨c A, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
      have hsum_le11 : ∑ i : Fin 7, ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card ≤ 11 := by
        have hle_i : ∀ i : Fin 7, ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card ≤
            1 + if i ∈ C2Q then 1 else 0 := fun i => by
          have hle2 : ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card ≤ 2 :=
            (card_le_card (show ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i) ⊆
              (TSet L).attach.filter fun A => c A = i from fun A hA =>
              mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2.2⟩)).trans (hc_pair i)
          split_ifs with hi
          · omega
          · have hne2 : ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card ≠ 2 :=
              fun h2 => hi (mem_filter.mpr ⟨mem_univ _, h2⟩)
            omega
        calc ∑ i : Fin 7, ((TSet L).attach.filter fun A => A.1 ∈ TQ ∧ c A = i).card
            ≤ ∑ i : Fin 7, (1 + if i ∈ C2Q then 1 else 0) := sum_le_sum fun i _ => hle_i i
          _ = 7 + C2Q.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, univ_inter, sum_const, smul_eq_mul]; simp
          _ ≤ 11 := by omega
      omega
    have hm12_eq : (TSet L).card = 12 := by omega
    have hTQ10 : TQ.card = 10 := by omega
    refine ⟨hR2, hm12_eq, fun u hu v hv huv => ?_⟩
    apply pair_mem_of_not_in_triple hsize hlin hcov huv
    intro t ht hsub_uv
    have hut : u ∈ t := hsub_uv (mem_insert_self _ _)
    have hvt : v ∈ t := hsub_uv (mem_insert_of_mem (mem_singleton_self _))
    -- If t contains both u and v (hence both u₁ and u₂), then t is the ONLY triple not in TQ => TQ.card = 11!
    have htu1 : u₁ ∈ t := by rw [hReq] at hu hv; simp at hu hv; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | assumption
    have htu2 : u₂ ∈ t := by rw [hReq] at hu hv; simp at hu hv; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | assumption
    have ht1_eq : (TSet L).filter (fun a => u₁ ∈ a) = {t} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht, htu1⟩)) (by rw [card_singleton]; exact hd1.le)).symm
    have ht2_eq : (TSet L).filter (fun a => u₂ ∈ a) = {t} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht, htu2⟩)) (by rw [card_singleton]; exact hd2.le)).symm
    have hsub : (TSet L).erase t ⊆ TQ := fun a ha => by
      obtain ⟨hat, haT⟩ := mem_erase.mp ha
      refine mem_filter.mpr ⟨haT, fun x hxa => mem_sdiff.mpr ⟨hT_sub_V11 a haT hxa, fun hxR => ?_⟩⟩
      rw [hReq, mem_insert, mem_singleton] at hxR
      rcases hxR with rfl | rfl
      · exact hat (mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨haT, hxa⟩))
      · exact hat (mem_singleton.mp (ht2_eq ▸ mem_filter.mpr ⟨haT, hxa⟩))
    have := card_le_card hsub; rw [card_erase_of_mem ht, hm12_eq, hTQ10] at this; omega
  exact ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩

/-- On an 8-pt subset `Q ⊆ V11 v₀`, at most 8 linear triples lie inside `Q`. -/
private lemma card_triples_in_8_le8 {L : Space} {Q : Block}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (hQ8 : Q.card = 8) :
    ((TSet L).filter fun t => t ⊆ Q).card ≤ 8 := by
  let TQ := (TSet L).filter fun t => t ⊆ Q
  have hdeg_le3 : ∀ q ∈ Q, deg TQ q ≤ 3 := fun q hq => by
    let Sq := TQ.filter fun t => q ∈ t
    have hcov_sub : Sq.biUnion (fun t => t.erase q) ⊆ Q.erase q := fun y hy => by
      obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hyt).1, (mem_filter.mp (mem_filter.mp ht).1).2 (mem_of_mem_erase hyt)⟩
    have hdisj : (Sq : Set Block).PairwiseDisjoint (fun t => t.erase q) := fun a ha b hb hab => by
      rw [Function.onFun, disjoint_left]; intro y hya hyb
      have h2 : ({q, y} : Block) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨mem_of_mem_erase hya, mem_of_mem_erase hyb⟩
      have hle := (card_le_card h2).trans (hlin a (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        b (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 hab)
      rw [card_pair (mem_erase.mp hya).1.symm] at hle; omega
    have hcard := card_le_card hcov_sub
    rw [card_biUnion hdisj, card_erase_of_mem hq, hQ8] at hcard
    have heq : ∑ t ∈ Sq, (t.erase q).card = 2 * deg TQ q := by
      calc ∑ t ∈ Sq, (t.erase q).card = ∑ _t ∈ Sq, 2 := sum_congr rfl fun t ht => by
            rw [card_erase_of_mem (mem_filter.mp ht).2, triple_card_eq3 hmax (mem_filter.mp (mem_filter.mp ht).1).1]
        _ = 2 * deg TQ q := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  have hsum : 3 * TQ.card = ∑ q ∈ Q, deg TQ q := by
    have h1 : 3 * TQ.card = ∑ t ∈ TQ, t.card := by
      rw [sum_congr rfl fun t ht => triple_card_eq3 hmax (mem_filter.mp ht).1, sum_const, smul_eq_mul, Nat.mul_comm]
    rw [h1]; simp_rw [card_eq_sum_ones]
    have h2 : ∀ t ∈ TQ, ∑ _x ∈ t, 1 = ∑ q ∈ Q, if q ∈ t then 1 else 0 := fun t ht => by
      rw [sum_ite_mem, inter_eq_right.mpr (mem_filter.mp ht).2]
    rw [sum_congr rfl h2, sum_comm]
    exact sum_congr rfl fun q _ => by rw [← sum_filter]
  have hle24 : ∑ q ∈ Q, deg TQ q ≤ 24 := by
    calc ∑ q ∈ Q, deg TQ q ≤ ∑ _q ∈ Q, 3 := sum_le_sum hdeg_le3
      _ = 24 := by rw [sum_const, smul_eq_mul, hQ8]
  change TQ.card ≤ 8; omega

/-- If `u₁, u₂, u₃ ∈ V11 v₀` are distinct with `deg_T = 2` and form an `I_3` in `G11`, and `m ≥ 12`,
    then `m = 12`, `{u₁, u₂, u₃} ∈ TSet L`, and `|TQ| = 8` on `Q = V11 v₀ \ {u₁, u₂, u₃}`. -/
private lemma I3_of_deg2_gives_t0_and_TQ8 {L : Space} {v₀ u₁ u₂ u₃ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hm12 : 12 ≤ (TSet L).card)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (hu3 : u₃ ∈ V11 v₀)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd1 : deg (TSet L) u₁ = 2) (hd2 : deg (TSet L) u₂ = 2) (hd3 : deg (TSet L) u₃ = 2)
    (hn12 : ({u₁, u₂} : Block) ∉ G11 L v₀) (hn13 : ({u₁, u₃} : Block) ∉ G11 L v₀)
    (hn23 : ({u₂, u₃} : Block) ∉ G11 L v₀) :
    (TSet L).card = 12 ∧ ({u₁, u₂, u₃} : Block) ∈ TSet L ∧
      ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂, u₃}).card = 8 := by
  have hT_sub_V11 : ∀ t ∈ TSet L, t ⊆ V11 v₀ := fun t ht x hx =>
    mem_erase.mpr ⟨fun h0 => by
      have := hv₀ t (mem_filter.mp ht).1 (h0 ▸ hx); have := triple_card_eq3 hmax ht; omega, mem_univ x⟩
  have hnotP : ∀ a ∈ V11 v₀, ∀ b ∈ V11 v₀, a ≠ b → ({a, b} : Block) ∉ G11 L v₀ →
      ∃ t ∈ TSet L, a ∈ t ∧ b ∈ t := fun a ha b hb hab hng => by
    by_contra hnone; push Not at hnone
    have hP : ({a, b} : Block) ∈ PSet L := pair_mem_of_not_in_triple hsize hlin hcov hab fun t ht hsub =>
      hnone t ht (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _)))
    exact hng (mem_filter.mpr ⟨hP, by simp [(mem_erase.mp ha).1.symm, (mem_erase.mp hb).1.symm]⟩)
  obtain ⟨t12, ht12, hu1_12, hu2_12⟩ := hnotP u₁ hu1 u₂ hu2 h12 hn12
  obtain ⟨t13, ht13, hu1_13, hu3_13⟩ := hnotP u₁ hu1 u₃ hu3 h13 hn13
  obtain ⟨t23, ht23, hu2_23, hu3_23⟩ := hnotP u₂ hu2 u₃ hu3 h23 hn23
  let U : Block := {u₁, u₂, u₃}
  let Q : Block := V11 v₀ \ U
  have hU_sub : U ⊆ V11 v₀ := fun x hx => by simp [U] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hQ8 : Q.card = 8 := by
    rw [card_sdiff_of_subset hU_sub, show U.card = 3 by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]]
    dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  have hTQ_le8 := card_triples_in_8_le8 hlin hmax hQ8
  have hsp := card_filter_add_card_filter_not (s := TSet L) (p := fun t => t ⊆ Q)
  change ((TSet L).filter fun t => t ⊆ Q).card + ((TSet L).filter fun t => ¬ t ⊆ Q).card = (TSet L).card at hsp
  have ht_eq : t12 = t13 := by
    by_contra hne12_13
    have hne12_23 : t12 ≠ t23 := fun h => by
      have h2 : ({u₁, u₃} : Block) ⊆ t12 ∩ t13 := by
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hu1_12, hu1_13⟩
        · exact mem_inter.mpr ⟨h ▸ hu3_23, hu3_13⟩
      have := (card_le_card h2).trans (hlin t12 (mem_filter.mp ht12).1 t13 (mem_filter.mp ht13).1 hne12_13)
      rw [card_pair h13] at this; omega
    have hne13_23 : t13 ≠ t23 := fun h => by
      have h2 : ({u₁, u₂} : Block) ⊆ t12 ∩ t13 := by
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hu1_12, hu1_13⟩
        · exact mem_inter.mpr ⟨hu2_12, h ▸ hu2_23⟩
      have := (card_le_card h2).trans (hlin t12 (mem_filter.mp ht12).1 t13 (mem_filter.mp ht13).1 hne12_13)
      rw [card_pair h12] at this; omega
    have hf1 : (TSet L).filter (fun t => u₁ ∈ t) = {t12, t13} :=
      (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ht12, hu1_12⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht13, hu1_13⟩)))
        (by rw [card_pair hne12_13]; exact hd1.le)).symm
    have hf2 : (TSet L).filter (fun t => u₂ ∈ t) = {t12, t23} :=
      (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ht12, hu2_12⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht23, hu2_23⟩)))
        (by rw [card_pair hne12_23]; exact hd2.le)).symm
    have hf3 : (TSet L).filter (fun t => u₃ ∈ t) = {t13, t23} :=
      (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ht13, hu3_13⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht23, hu3_23⟩)))
        (by rw [card_pair hne13_23]; exact hd3.le)).symm
    have hsub3 : (TSet L).filter (fun t => ¬ t ⊆ Q) ⊆ {t12, t13, t23} := fun t ht => by
      obtain ⟨htT, hntQ⟩ := mem_filter.mp ht
      obtain ⟨x, hxt, hxnQ⟩ := not_subset.mp hntQ
      have hxU : x ∈ U := by by_contra h; exact hxnQ (mem_sdiff.mpr ⟨hT_sub_V11 t htT hxt, h⟩)
      simp only [U, mem_insert, mem_singleton] at hxU
      rcases hxU with rfl | rfl | rfl
      · have hm : t ∈ ({t12, t13} : Space) := hf1 ▸ mem_filter.mpr ⟨htT, hxt⟩; simp at hm ⊢; tauto
      · have hm : t ∈ ({t12, t23} : Space) := hf2 ▸ mem_filter.mpr ⟨htT, hxt⟩; simp at hm ⊢; tauto
      · have hm : t ∈ ({t13, t23} : Space) := hf3 ▸ mem_filter.mpr ⟨htT, hxt⟩; simp at hm ⊢; tauto
    have hle3 : ((TSet L).filter fun t => ¬ t ⊆ Q).card ≤ 3 :=
      (card_le_card hsub3).trans (by rw [card_insert_of_notMem (by simp [hne12_13, hne12_23]), card_pair hne13_23])
    omega
  have ht0_eq : U = t12 := eq_of_subset_of_card_le
    (insert_subset hu1_12 (insert_subset hu2_12 (singleton_subset_iff.mpr (ht_eq ▸ hu3_13))))
    (by rw [triple_card_eq3 hmax ht12, card_insert_of_notMem (by simp [h12, h13]), card_pair h23])
  have ht0T : U ∈ TSet L := ht0_eq ▸ ht12
  have hTU_le4 : ((TSet L).filter fun t => ¬ t ⊆ Q).card ≤ 4 := by
    have hsub : (TSet L).filter (fun t => ¬ t ⊆ Q) ⊆
        insert U (((TSet L).filter (fun t => u₁ ∈ t)).erase U ∪
          (((TSet L).filter (fun t => u₂ ∈ t)).erase U ∪ ((TSet L).filter (fun t => u₃ ∈ t)).erase U)) := fun t ht => by
      obtain ⟨htT, hntQ⟩ := mem_filter.mp ht
      by_cases htU : t = U
      · exact mem_insert.mpr (Or.inl htU)
      · obtain ⟨x, hxt, hxnQ⟩ := not_subset.mp hntQ
        have hxU : x ∈ U := by by_contra h; exact hxnQ (mem_sdiff.mpr ⟨hT_sub_V11 t htT hxt, h⟩)
        apply mem_insert_of_mem
        simp only [U, mem_insert, mem_singleton] at hxU
        rcases hxU with rfl | rfl | rfl
        · exact mem_union_left _ (mem_erase.mpr ⟨htU, mem_filter.mpr ⟨htT, hxt⟩⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨htU, mem_filter.mpr ⟨htT, hxt⟩⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_erase.mpr ⟨htU, mem_filter.mpr ⟨htT, hxt⟩⟩))
    have hc1 : (((TSet L).filter fun t => u₁ ∈ t).erase U).card = 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, by simp [U]⟩)]; exact by change deg (TSet L) u₁ - 1 = 1; omega
    have hc2 : (((TSet L).filter fun t => u₂ ∈ t).erase U).card = 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, by simp [U]⟩)]; exact by change deg (TSet L) u₂ - 1 = 1; omega
    have hc3 : (((TSet L).filter fun t => u₃ ∈ t).erase U).card = 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0T, by simp [U]⟩)]; exact by change deg (TSet L) u₃ - 1 = 1; omega
    have hle := card_le_card hsub
    have hle' := hle.trans (card_insert_le _ _)
    have hu1' := card_union_le (((TSet L).filter fun t => u₁ ∈ t).erase U)
      ((((TSet L).filter fun t => u₂ ∈ t).erase U) ∪ (((TSet L).filter fun t => u₃ ∈ t).erase U))
    have hu2' := card_union_le (((TSet L).filter fun t => u₂ ∈ t).erase U) (((TSet L).filter fun t => u₃ ∈ t).erase U)
    omega
  exact ⟨by omega, ht0T, by change ((TSet L).filter fun t => t ⊆ Q).card = 8; omega⟩

/-- For `R = {u₁, u₂}` with `deg_T = 2` on both and `{u₁, u₂} ∉ G11`, pick compatible edges for `u₁` and `u₂`
    using a `pick_cone_cover_avoid` `7`-star avoiding `nb (G11 L v₀) u₂`. -/
private lemma pick_two_edges_R22_nonadj {L : Space} {v₀ u₁ u₂ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (c : ↑(TSet L) → Fin 7) (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (_h12 : u₁ ≠ u₂)
    (hd1 : deg (TSet L) u₁ = 2) (hd2 : deg (TSet L) u₂ = 2)
    (hn12 : ({u₁, u₂} : Block) ∉ G11 L v₀)
    (f : Fin 7 → Point) (hf_inj : Function.Injective f)
    (hf_V : ∀ i, f i ∈ V11 v₀)
    (hf_S : ∀ i, f i ∉ ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val)
    (c1 c2 : Fin 7) (hf1 : f c1 = u₁) (hf2 : f c2 = u₂)
    (hf_min : ∀ (i : Fin 7) (w : Point), f i ∈ nb (G11 L v₀) u₂ \ {u₁, u₂} →
      w ∈ V11 v₀ \ nb (G11 L v₀) u₂ → w ∉ univ.image f →
      w ∈ ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val) :
    let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
    ∃ (i1 : Fin 7) (w1 : Point) (i2 : Fin 7) (w2 : Point),
      u₁ ∉ S i1 ∧ i1 ≠ c1 ∧ w1 ∈ nb (G11 L v₀) u₁ ∧ w1 ∉ S i1 ∧ w1 ≠ f i1 ∧
      u₂ ∉ S i2 ∧ i2 ≠ c2 ∧ w2 ∈ nb (G11 L v₀) u₂ ∧ w2 ∉ S i2 ∧ w2 ≠ f i2 ∧
      (i1 ≠ i2 ∨ w1 ≠ w2) := by
  intro S
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hV1_6 : (nb (G11 L v₀) u₁).card = 6 := by
    rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hu1).1; omega
  have hV2_6 : (nb (G11 L v₀) u₂).card = 6 := by
    rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hu2).1; omega
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  let D1 : Finset (Fin 7) := univ.filter fun i => u₁ ∉ S i ∧ i ≠ c1
  let D2 : Finset (Fin 7) := univ.filter fun i => u₂ ∉ S i ∧ i ≠ c2
  have hD1_4 : D1.card = 4 := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u₁ ∈ S i)
    rw [hSfreq u₁, hd1, card_univ, Fintype.card_fin] at hsp
    have heq : (univ.filter fun i : Fin 7 => u₁ ∉ S i).erase c1 = D1 := by ext i; simp [D1, and_comm]
    rw [← heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf1 ▸ hf_S c1⟩)]; omega
  have hD2_4 : D2.card = 4 := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u₂ ∈ S i)
    rw [hSfreq u₂, hd2, card_univ, Fintype.card_fin] at hsp
    have heq : (univ.filter fun i : Fin 7 => u₂ ∉ S i).erase c2 = D2 := by ext i; simp [D2, and_comm]
    rw [← heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf2 ▸ hf_S c2⟩)]; omega
  obtain ⟨i1, hi1D1, w1, hw1V1, hw1S, hw1f⟩ :=
    pick_one_edge hlin hmax c hc_pair f D1 (by omega) (nb (G11 L v₀) u₁) (by omega)
  let V2 := nb (G11 L v₀) u₂
  let bad := D2.filter fun i => V2 ⊆ insert (f i) (S i)
  have hbad_le3 : bad.card ≤ 3 := by
    by_contra! h4
    have h4p : ∀ i ∈ bad, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ V2).card).choose 2 := fun i hi => by
      apply four_pairs_of_five_in_S hmax c hc_pair i V2
      have hsub : V2.erase (f i) ⊆ V2 ∩ S i := fun y hy => by
        obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
        exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp hi).2 hyV)).resolve_left hyf⟩
      have h5 : 5 ≤ (V2.erase (f i)).card := by
        by_cases hfi : f i ∈ V2
        · rw [card_erase_of_mem hfi, hV2_6]
        · rw [erase_eq_of_notMem hfi, hV2_6]; decide
      exact h5.trans (card_le_card hsub)
    have hsum16 : 16 ≤ ∑ i ∈ bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ V2).card).choose 2 := by
      calc 16 ≤ bad.card * 4 := by omega
        _ = ∑ _i ∈ bad, 4 := by simp
        _ ≤ _ := sum_le_sum h4p
    have hle15 := sum_color_pairs_le hlin c bad V2
    have hc6 : (6 : ℕ).choose 2 = 15 := by decide
    rw [hV2_6, hc6] at hle15; omega
  have hex2 : ∃ i2 ∈ D2, ∃ w2 ∈ V2, w2 ∉ S i2 ∧ w2 ≠ f i2 ∧ (i1 ≠ i2 ∨ w1 ≠ w2) := by
    by_cases hbad2 : bad.card ≤ 2
    · have hbad_sub : bad ⊆ D2 := filter_subset _ _
      have hgood : 2 ≤ (D2 \ bad).card := by rw [card_sdiff_of_subset hbad_sub, hD2_4]; omega
      obtain ⟨i2, hi2⟩ := card_pos.mp (show 0 < ((D2 \ bad).erase i1).card by
        by_cases h : i1 ∈ D2 \ bad
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega)
      obtain ⟨hi2ne, hi2gb⟩ := mem_erase.mp hi2
      obtain ⟨hi2D2, hi2nb⟩ := mem_sdiff.mp hi2gb
      obtain ⟨w2, hw2V2, hw2not⟩ := not_subset.mp (fun h => hi2nb (mem_filter.mpr ⟨hi2D2, h⟩))
      simp only [mem_insert, not_or] at hw2not
      exact ⟨i2, hi2D2, w2, hw2V2, hw2not.2, hw2not.1, Or.inl hi2ne.symm⟩
    · have hbad3 : bad.card = 3 := by omega
      have hgood1 : (D2 \ bad).card = 1 := by
        have hsub : bad ⊆ D2 := filter_subset _ _
        rw [card_sdiff_of_subset hsub, hD2_4, hbad3]
      obtain ⟨i2, hi2_eq⟩ := card_eq_one.mp hgood1
      obtain ⟨hi2D2, hi2nb⟩ := mem_sdiff.mp (hi2_eq ▸ mem_singleton_self i2)
      by_cases hi12 : i1 ≠ i2
      · obtain ⟨w2, hw2V2, hw2not⟩ := not_subset.mp (fun h => hi2nb (mem_filter.mpr ⟨hi2D2, h⟩))
        simp only [mem_insert, not_or] at hw2not
        exact ⟨i2, hi2D2, w2, hw2V2, hw2not.2, hw2not.1, Or.inl hi12⟩
      · push Not at hi12; subst hi12
        by_contra hno2; push Not at hno2
        have hV2_sub : V2.erase w1 ⊆ insert (f i1) (S i1) := fun y hy => by
          obtain ⟨hyw1, hyV2⟩ := mem_erase.mp hy
          by_contra hnot; simp only [mem_insert, not_or] at hnot
          exact hyw1.symm (hno2 i1 hi2D2 y hyV2 hnot.2 hnot.1).2
        have hV2_ge5 : 5 ≤ (V2 ∩ insert (f i1) (S i1)).card := by
          have hsub : V2.erase w1 ⊆ V2 ∩ insert (f i1) (S i1) := fun y hy =>
            mem_inter.mpr ⟨mem_of_mem_erase hy, hV2_sub hy⟩
          have h5 : 5 ≤ (V2.erase w1).card := by
            by_cases hw : w1 ∈ V2
            · rw [card_erase_of_mem hw, hV2_6]
            · rw [erase_eq_of_notMem hw, hV2_6]; decide
          exact h5.trans (card_le_card hsub)
        have hi1_ge2 : 2 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i1, ((A.1 ∩ V2).card).choose 2 := by
          have h4in : 4 ≤ (V2 ∩ S i1).card := by
            have hsub : (V2 ∩ insert (f i1) (S i1)).erase (f i1) ⊆ V2 ∩ S i1 := fun y hy => by
              obtain ⟨hyf, hyI⟩ := mem_erase.mp hy
              exact mem_inter.mpr ⟨(mem_inter.mp hyI).1, (mem_insert.mp (mem_inter.mp hyI).2).resolve_left hyf⟩
            have hle : (V2 ∩ insert (f i1) (S i1)).card - 1 ≤ ((V2 ∩ insert (f i1) (S i1)).erase (f i1)).card := by
              by_cases hm : f i1 ∈ V2 ∩ insert (f i1) (S i1)
              · rw [card_erase_of_mem hm]
              · rw [erase_eq_of_notMem hm]; omega
            exact (by omega : 4 ≤ (V2 ∩ insert (f i1) (S i1)).card - 1).trans (hle.trans (card_le_card hsub))
          have hcb := color_pairs_bound hlin c hc_pair i1 V2
          change (V2 ∩ S i1).card ≤ 2 + _ at hcb; omega
        have hbad_f_in : ∀ i ∈ bad, f i ∈ V2 := fun i hi => by
          by_contra hnot
          have hi6 : 6 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ V2).card).choose 2 := by
            apply six_pairs_of_six_in_S hmax c hc_pair i V2
            have hsub : V2 ⊆ V2 ∩ S i := fun y hy =>
              mem_inter.mpr ⟨hy, (mem_insert.mp ((mem_filter.mp hi).2 hy)).resolve_left (fun h => hnot (h ▸ hy))⟩
            exact hV2_6 ▸ card_le_card hsub
          have hoth4 : ∀ j ∈ bad.erase i,
              4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := fun j hj => by
            apply four_pairs_of_five_in_S hmax c hc_pair j V2
            have hsub : V2.erase (f j) ⊆ V2 ∩ S j := fun y hy => by
              obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
              exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp (mem_of_mem_erase hj)).2 hyV)).resolve_left hyf⟩
            have h5 : 5 ≤ (V2.erase (f j)).card := by
              by_cases hfj : f j ∈ V2
              · rw [card_erase_of_mem hfj, hV2_6]
              · rw [erase_eq_of_notMem hfj, hV2_6]; decide
            exact h5.trans (card_le_card hsub)
          have hsum_bad : 14 ≤ ∑ j ∈ bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := by
            rw [← add_sum_erase bad _ hi]
            have hrest : 8 ≤ ∑ j ∈ bad.erase i, ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := by
              calc 8 = ∑ _j ∈ bad.erase i, 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi, hbad3]
                _ ≤ _ := sum_le_sum hoth4
            omega
          have hsum16 : 16 ≤ ∑ j ∈ insert i1 bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := by
            rw [sum_insert hi2nb]; omega
          have hle15 := sum_color_pairs_le hlin c (insert i1 bad) V2
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hV2_6, hc6] at hle15; omega
        have hfi1_in : f i1 ∈ V2 := by
          by_contra hnot
          have h5in : 5 ≤ (V2 ∩ S i1).card := by
            have hsub : V2 ∩ insert (f i1) (S i1) ⊆ V2 ∩ S i1 := fun y hy => by
              obtain ⟨hyV, hyI⟩ := mem_inter.mp hy
              exact mem_inter.mpr ⟨hyV, (mem_insert.mp hyI).resolve_left (fun h => hnot (h ▸ hyV))⟩
            exact hV2_ge5.trans (card_le_card hsub)
          have hi1_4 := four_pairs_of_five_in_S hmax c hc_pair i1 V2 h5in
          have h4p : ∀ j ∈ bad, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := fun j hj => by
            apply four_pairs_of_five_in_S hmax c hc_pair j V2
            have hsub : V2.erase (f j) ⊆ V2 ∩ S j := fun y hy => by
              obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
              exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp hj).2 hyV)).resolve_left hyf⟩
            have h5 : 5 ≤ (V2.erase (f j)).card := by
              by_cases hfj : f j ∈ V2
              · rw [card_erase_of_mem hfj, hV2_6]
              · rw [erase_eq_of_notMem hfj, hV2_6]; decide
            exact h5.trans (card_le_card hsub)
          have hsum16 : 16 ≤ ∑ j ∈ insert i1 bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := by
            rw [sum_insert hi2nb]
            have h12 : 12 ≤ ∑ j ∈ bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = j, ((A.1 ∩ V2).card).choose 2 := by
              calc 12 = ∑ _j ∈ bad, 4 := by simp [hbad3]
                _ ≤ _ := sum_le_sum h4p
            omega
          have hle15 := sum_color_pairs_le hlin c (insert i1 bad) V2
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hV2_6, hc6] at hle15; omega
        -- Now all 4 colors of D2 = insert i1 bad map into V2!
        -- So |W \ V2| = |(V11 \ im f) \ V2| ≥ 4 - (6 - 4) = 2, while any i ∈ bad has |S i \ V2| ≤ 1 => contradicts hf_min!
        have himV2_ge4 : 4 ≤ (univ.image f ∩ V2).card := by
          have hsub : (insert i1 bad).image f ⊆ univ.image f ∩ V2 := fun x hx => by
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
            exact mem_inter.mpr ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩,
              (mem_insert.mp hj).elim (fun h => h ▸ hfi1_in) (hbad_f_in j)⟩
          have hc := card_le_card hsub
          rw [card_image_of_injective _ hf_inj, card_insert_of_notMem hi2nb, hbad3] at hc; exact hc
        let W := V11 v₀ \ univ.image f
        have hW4 : W.card = 4 := by
          have hsub : univ.image f ⊆ V11 v₀ := fun x hx => by obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact hf_V j
          rw [card_sdiff_of_subset hsub, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
          dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
        have hWV2_le2 : (W ∩ V2).card ≤ 2 := by
          have hdisj : Disjoint (W ∩ V2) (univ.image f ∩ V2) :=
            Disjoint.mono inter_subset_left inter_subset_left sdiff_disjoint
          have hsub : (W ∩ V2) ∪ (univ.image f ∩ V2) ⊆ V2 := union_subset inter_subset_right inter_subset_right
          have := (card_union_of_disjoint hdisj).symm.trans_le ((card_le_card hsub).trans hV2_6.le); omega
        have hW_out_ge2 : 2 ≤ (W \ V2).card := by
          have := card_sdiff_add_card_inter W V2; omega
        obtain ⟨i0, hi0bad⟩ := card_pos.mp (by omega : 0 < bad.card)
        have hS_le6 : (S i0).card ≤ 6 := by
          calc (S i0).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i0, A.1.card := card_biUnion_le
            _ = ((TSet L).attach.filter fun A => c A = i0).card * 3 := by
                rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
            _ ≤ 6 := by have := hc_pair i0; omega
        have hSi0_in : 5 ≤ (V2 ∩ S i0).card := by
          have hsub : V2.erase (f i0) ⊆ V2 ∩ S i0 := fun y hy => by
            obtain ⟨hyf, hyV⟩ := mem_erase.mp hy
            exact mem_inter.mpr ⟨hyV, (mem_insert.mp ((mem_filter.mp hi0bad).2 hyV)).resolve_left hyf⟩
          have h5 : 5 ≤ (V2.erase (f i0)).card := by rw [card_erase_of_mem (hbad_f_in i0 hi0bad), hV2_6]
          exact h5.trans (card_le_card hsub)
        have hSi0_out : (S i0 \ V2).card ≤ 1 := by
          have := card_sdiff_add_card_inter (S i0) V2; rw [inter_comm] at this; omega
        have hW_sub_S : W \ V2 ⊆ S i0 \ V2 := fun w hw => by
          obtain ⟨hwW, hwV2⟩ := mem_sdiff.mp hw
          obtain ⟨hw11, hwnf⟩ := mem_sdiff.mp hwW
          have hfi0_notR : f i0 ∉ ({u₁, u₂} : Block) := by
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => nb_G11_not_self (h ▸ hbad_f_in i0 hi0bad)⟩
            have : ({u₂, u₁} : Block) ∈ G11 L v₀ := mem_nb.mp (h ▸ hbad_f_in i0 hi0bad)
            exact hn12 (pair_comm' u₂ u₁ ▸ this)
          exact mem_sdiff.mpr ⟨hf_min i0 w (mem_sdiff.mpr ⟨hbad_f_in i0 hi0bad, hfi0_notR⟩)
            (mem_sdiff.mpr ⟨hw11, hwV2⟩) hwnf, hwV2⟩
        have := (hW_out_ge2.trans (card_le_card hW_sub_S)).trans hSi0_out; omega
  obtain ⟨i2, hi2D2, w2, hw2V2, hw2S, hw2f, hne⟩ := hex2
  exact ⟨i1, w1, i2, w2, (mem_filter.mp hi1D1).2.1, (mem_filter.mp hi1D1).2.2, hw1V1, hw1S, hw1f,
    (mem_filter.mp hi2D2).2.1, (mem_filter.mp hi2D2).2.2, hw2V2, hw2S, hw2f, hne⟩

set_option maxHeartbeats 400000 in
private theorem solve_m12_13_R0 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 0) :
    Colorable L := by
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 0 at hRc
  obtain ⟨f, hf_inj, hf_V, hf_S, _⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
  exact hrun_disj1 f hf_inj hf_V hf_S ∅ ∅ Subset.rfl (fun _ h => (notMem_empty _ h).elim)
    (fun _ h => (notMem_empty _ h).elim) (fun u hu => absurd (card_pos.mpr ⟨u, hu⟩) (by omega))
    (by have := card_le_card (show R₁ ⊆ R from fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩); omega)
    (fun h => by omega)

set_option maxHeartbeats 400000 in
private theorem solve_m12_13_R1 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 1) :
    Colorable L := by
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 1 at hRc
  obtain ⟨u, hReq⟩ := card_eq_one.mp hRc
  have huR : u ∈ R := hReq ▸ mem_singleton_self u
  have hu11 : u ∈ V11 v₀ := hR_sub huR
  obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
  obtain ⟨cu, _, hcu⟩ := mem_image.mp (hf_R huR)
  have hR1_le1 : R₁.card ≤ 1 := (card_le_card (show R₁ ⊆ R from fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩)).trans (by omega)
  have hdt_u := deg_pair_add_two_triple hsize hlin hcov hmax u
  have hdu_ge1 := hsupp11 u hu11; have hdu_le2 := hRd2 u huR
  by_cases hdu2 : deg (TSet L) u = 2
  · let Du := univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu
    have hDu4 : Du.card = 4 := by rw [hH_card f u cu hcu (hcu ▸ hf_S cu), hdu2]
    have hNu6 : (nb (G11 L v₀) u).card = 6 := by
      rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hu11).1; omega
    obtain ⟨i0, hi0D, w, hwN, hwS, hwf⟩ := pick_one_edge hlin hmax c hc_pair f Du (by omega) (nb (G11 L v₀) u) (by omega)
    let E0 : Assign := {({u, w}, i0)}
    exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
      rw [mem_singleton.mp hp]; refine ⟨(hP_of_G11 _ (mem_nb.mp hwN)).1, (hP_of_G11 _ (mem_nb.mp hwN)).2,
        havoid_of_notS u w i0 (mem_filter.mp hi0D).2.1 hwS, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => (mem_filter.mp hi0D).2.2 (hf_inj (h.trans hcu.symm)), hwf.symm⟩⟩)
      (fun p hp q hq hpq => absurd ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm) hpq)
      (fun x hx => by
        have hxu : x = u := mem_singleton.mp (hReq ▸ hx)
        subst x; rw [if_pos (hf_R huR)]
        have hc1 : 1 ≤ (E0.filter fun p => u ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_singleton_self _, by simp⟩⟩
        omega)
      hR1_le1 (fun h => by omega)
  · have hdu1 : deg (TSet L) u = 1 := by omega
    let Du := univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu
    have hDu5 : Du.card = 5 := by rw [hH_card f u cu hcu (hcu ▸ hf_S cu), hdu1]
    have hNu8 : (nb (G11 L v₀) u).card = 8 := by
      rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hu11).1; omega
    obtain ⟨J, hJD, hJ3, g, hg_inj, hg⟩ := pick_three_edges_R1 hlin hmax c hc_pair f Du hDu5 (nb (G11 L v₀) u) hNu8
    let E0 : Assign := J.image fun i => ({u, g i}, i)
    have hE0_inj : Set.InjOn (fun i => (({u, g i} : Block), i)) J := fun a _ b _ h => congrArg Prod.snd h
    exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
      obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp
      obtain ⟨hgiN, hgiS, hgif⟩ := hg i hiJ
      refine ⟨(hP_of_G11 _ (mem_nb.mp hgiN)).1, (hP_of_G11 _ (mem_nb.mp hgiN)).2,
        havoid_of_notS u (g i) i (mem_filter.mp (hJD hiJ)).2.1 hgiS, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => (mem_filter.mp (hJD hiJ)).2.2 (hf_inj (h.trans hcu.symm)), hgif.symm⟩⟩)
      (fun p hp q hq hpq => by
        obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq
        have hij : i ≠ j := fun h => hpq (by subst h; rfl)
        have hgi_ne : g i ≠ u := fun h => nb_G11_not_self (h ▸ (hg i hiJ).1)
        have hgj_ne : g j ≠ u := fun h => nb_G11_not_self (h ▸ (hg j hjJ).1)
        exact ⟨pair_ne_of_left_eq hgi_ne hgj_ne (fun h => hij (hg_inj hiJ hjJ h)), fun h => absurd h hij⟩)
      (fun x hx => by
        have hxu : x = u := mem_singleton.mp (hReq ▸ hx)
        subst x; rw [if_pos (hf_R huR)]
        have hfeq : E0.filter (fun p => u ∈ p.1) = E0 := filter_true_of_mem fun p hp => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hp; simp
        rw [hfeq, card_image_of_injOn hE0_inj, hJ3]; omega)
      hR1_le1 (fun h => by omega)

set_option maxHeartbeats 800000 in
private theorem solve_m12_13_R2 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 2) :
    Colorable L := by
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 2 at hRc
  obtain ⟨u₁, u₂, hu12, hReq⟩ := card_eq_two.mp hRc
  have hu1R : u₁ ∈ R := hReq ▸ mem_insert_self _ _
  have hu2R : u₂ ∈ R := hReq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hu1_11 : u₁ ∈ V11 v₀ := hR_sub hu1R; have hu2_11 : u₂ ∈ V11 v₀ := hR_sub hu2R
  have hd1_or : deg (TSet L) u₁ = 1 ∨ deg (TSet L) u₁ = 2 := by have := hsupp11 u₁ hu1_11; have := hRd2 u₁ hu1R; omega
  have hd2_or : deg (TSet L) u₂ = 1 ∨ deg (TSet L) u₂ = 2 := by have := hsupp11 u₂ hu2_11; have := hRd2 u₂ hu2R; omega
  -- Subcase helper for (1, 2) with deg_T a = 1, deg_T b = 2
  have hsolve_12 : ∀ (a b : Point), R = {a, b} → a ≠ b → a ∈ V11 v₀ → b ∈ V11 v₀ →
      deg (TSet L) a = 1 → deg (TSet L) b = 2 → Colorable L := by
    intro a b hRab hab ha11 hb11 hda1 hdb2
    have haR : a ∈ R := hRab ▸ mem_insert_self _ _
    have hbR : b ∈ R := hRab ▸ mem_insert_of_mem (mem_singleton_self _)
    have hR1_le1 : R₁.card ≤ 1 := by
      have hsub : R₁ ⊆ {a} := fun x hx => by
        have hxR : x ∈ R := mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩
        rw [hRab, mem_insert, mem_singleton] at hxR; simp only [eq_comm (a := x)] at hxR
        rcases hxR with rfl | rfl
        · exact mem_singleton_self a
        · have := (mem_filter.mp hx).2; omega
      exact (card_le_card hsub).trans (by simp)
    have hdt_a := deg_pair_add_two_triple hsize hlin hcov hmax a
    have hdt_b := deg_pair_add_two_triple hsize hlin hcov hmax b
    by_cases hadj : ({a, b} : Block) ∈ G11 L v₀
    · -- (1, 2) adjacent!
      obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
      obtain ⟨ca, _, hca⟩ := mem_image.mp (hf_R haR)
      obtain ⟨cb, _, hcb⟩ := mem_image.mp (hf_R hbR)
      let Ha := univ.filter fun i : Fin 7 => a ∉ S i ∧ i ≠ ca
      let Hb := univ.filter fun i : Fin 7 => b ∉ S i ∧ i ≠ cb
      have hHa5 : Ha.card = 5 := by rw [hH_card f a ca hca (hca ▸ hf_S ca), hda1]
      have hHb4 : Hb.card = 4 := by rw [hH_card f b cb hcb (hcb ▸ hf_S cb), hdb2]
      have hHab_ge2 : 2 ≤ (Ha ∩ Hb).card := by
        have := card_union_add_card_inter Ha Hb
        have hu : (Ha ∪ Hb).card ≤ 7 := (card_le_univ _).trans (by simp); omega
      let Na := (nb (G11 L v₀) a).erase b
      have hNa7 : Na.card = 7 := by
        rw [card_erase_of_mem (mem_nb.mpr hadj), nb_card hG11_2]
        have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp ha11).1; omega
      let Av : Fin 7 → Block := fun i => (Na \ S i).erase (f i)
      let Bad := Ha.filter fun i => Av i = ∅
      have hBad_le3 : Bad.card ≤ 3 := by
        by_contra! h4
        have h6p : ∀ i ∈ Bad, 6 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ Na).card).choose 2 := fun i hi => by
          apply six_pairs_of_six_in_S hmax c hc_pair i Na
          have hsub : Na.erase (f i) ⊆ Na ∩ S i := fun y hy => by
            obtain ⟨hyf, hyN⟩ := mem_erase.mp hy
            refine mem_inter.mpr ⟨hyN, ?_⟩
            by_contra hns; exact notMem_empty y ((mem_filter.mp hi).2 ▸ mem_erase.mpr ⟨hyf, mem_sdiff.mpr ⟨hyN, hns⟩⟩)
          have h6 : 6 ≤ (Na.erase (f i)).card := by
            by_cases hfi : f i ∈ Na
            · rw [card_erase_of_mem hfi, hNa7]
            · rw [erase_eq_of_notMem hfi, hNa7]; decide
          exact h6.trans (card_le_card hsub)
        have h24 : 24 ≤ ∑ i ∈ Bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ Na).card).choose 2 := by
          calc 24 ≤ Bad.card * 6 := by omega
            _ = ∑ _i ∈ Bad, 6 := by simp
            _ ≤ _ := sum_le_sum h6p
        have hle21 := sum_color_pairs_le hlin c Bad Na
        have hc7 : (7 : ℕ).choose 2 = 21 := by decide
        rw [hNa7, hc7] at hle21; omega
      have hcb_nBad : cb ∉ Bad := fun hcbB => by
        have hsub : Na ⊆ S cb := fun y hy => by
          by_contra hns
          have hyne : y ≠ f cb := fun h => (mem_erase.mp hy).1 (h.trans hcb)
          exact notMem_empty y ((mem_filter.mp hcbB).2 ▸ mem_erase.mpr ⟨hyne, mem_sdiff.mpr ⟨hy, hns⟩⟩)
        have := (card_le_card hsub).trans (hS_le6 cb); omega
      have hex_c0 : ∃ c0 ∈ Ha ∩ Hb, ((Ha.erase c0) ∩ Bad).card ≤ 2 := by
        by_cases hne : ((Ha ∩ Hb) ∩ Bad).Nonempty
        · obtain ⟨c0, hc0⟩ := hne
          refine ⟨c0, (mem_inter.mp hc0).1, ?_⟩
          have hsub : (Ha.erase c0) ∩ Bad ⊆ Bad.erase c0 := fun x hx =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hc0).2]; omega)
        · obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (Ha ∩ Hb).card)
          refine ⟨c0, hc0, ?_⟩
          have hBad_le2 : Bad.card ≤ 2 := by
            by_contra! h3
            have hdisj : Disjoint (Ha ∩ Hb) Bad := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
            have hsub : (Ha ∩ Hb) ∪ Bad ⊆ Ha := union_subset inter_subset_left (filter_subset _ _)
            have hsum := (card_union_of_disjoint hdisj).symm.trans_le ((card_le_card hsub).trans hHa5.le)
            have hHab2 : (Ha ∩ Hb).card = 2 := by omega
            have hBad3 : Bad.card = 3 := by omega
            have hBad_sub : Bad ⊆ univ \ Hb := fun i hi =>
              mem_sdiff.mpr ⟨mem_univ _, fun hiHb => disjoint_left.mp hdisj (mem_inter.mpr ⟨(mem_filter.mp hi).1, hiHb⟩) hi⟩
            have hnotHb : (univ \ Hb).card = 3 := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hHb4]
            have hBad_eq : Bad = univ \ Hb := eq_of_subset_of_card_le hBad_sub (by omega)
            have hcb_in : cb ∈ univ \ Hb := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.2 rfl⟩
            exact hcb_nBad (hBad_eq.symm ▸ hcb_in)
          exact (card_le_card inter_subset_right).trans hBad_le2
      obtain ⟨c0, hc0ab, hBad_rem⟩ := hex_c0
      let Da := Ha.erase c0
      have hDa4 : Da.card = 4 := by rw [card_erase_of_mem (mem_inter.mp hc0ab).1, hHa5]
      obtain ⟨J, hJD, hJ2, g, hg_inj, hg⟩ := defect_hall_exact Da Av 2 (by
        intro J hJD
        by_cases hJ2 : J.card ≤ 2
        · omega
        by_cases hJ3 : J.card = 3
        · have hgood : (J \ (Da ∩ Bad)).Nonempty := by
            apply card_pos.mp; have := card_sdiff_add_card_inter J (Da ∩ Bad)
            have hle := (card_le_card (inter_subset_right : J ∩ (Da ∩ Bad) ⊆ Da ∩ Bad)).trans hBad_rem; omega
          obtain ⟨i, hi⟩ := hgood
          have hiJ := (mem_sdiff.mp hi).1
          have hinBad : i ∉ Bad := fun h => (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨hJD hiJ, h⟩)
          have hneA : (Av i).Nonempty := nonempty_iff_ne_empty.mpr fun he => hinBad (mem_filter.mpr ⟨mem_of_mem_erase (hJD hiJ), he⟩)
          have := (card_pos.mpr hneA).trans_le (card_le_card (subset_biUnion_of_mem Av hiJ)); omega
        · have hJ4 : J.card = 4 := by have := card_le_card hJD; omega
          by_contra hlt; push Not at hlt
          let B := J.biUnion Av
          change B.card < J.card - 2 at hlt
          have hB_sub : B ⊆ Na := fun x hx => by obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; exact (mem_sdiff.mp (mem_of_mem_erase hxi)).1
          let W := Na \ B
          have hW6 : 6 ≤ W.card := by rw [card_sdiff_of_subset hB_sub, hNa7]; omega
          obtain ⟨W6, hW6sub, hW6c⟩ := exists_subset_card_eq hW6
          have h4p : ∀ i ∈ J, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := fun i hi => by
            apply four_pairs_of_five_in_S hmax c hc_pair i W6
            have hsub : W6.erase (f i) ⊆ W6 ∩ S i := fun y hy => by
              obtain ⟨hyf, hyW⟩ := mem_erase.mp hy
              refine mem_inter.mpr ⟨hyW, ?_⟩
              by_contra hns; exact (mem_sdiff.mp (hW6sub hyW)).2
                (mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨hyf, mem_sdiff.mpr ⟨(mem_sdiff.mp (hW6sub hyW)).1, hns⟩⟩⟩)
            have h5 : 5 ≤ (W6.erase (f i)).card := by
              by_cases hfi : f i ∈ W6
              · rw [card_erase_of_mem hfi, hW6c]
              · rw [erase_eq_of_notMem hfi, hW6c]; decide
            exact h5.trans (card_le_card hsub)
          have h16 : 16 ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
            calc 16 = ∑ _i ∈ J, 4 := by simp [hJ4]
              _ ≤ _ := sum_le_sum h4p
          have hle15 := sum_color_pairs_le hlin c J W6
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hW6c, hc6] at hle15; omega)
      let E0 : Assign := insert ({a, b}, c0) (J.image fun i => ({a, g i}, i))
      have hc0_nJ : c0 ∉ J := fun h => (mem_erase.mp (hJD h)).1 rfl
      have hgi_info : ∀ i ∈ J, g i ∈ Na ∧ g i ∉ S i ∧ g i ≠ f i := fun i hi =>
        ⟨(mem_sdiff.mp (mem_of_mem_erase (hg i hi))).1, (mem_sdiff.mp (mem_of_mem_erase (hg i hi))).2, (mem_erase.mp (hg i hi)).1⟩
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rcases mem_insert.mp hp with rfl | hpJ
        · refine ⟨(hP_of_G11 _ hadj).1, (hP_of_G11 _ hadj).2,
            havoid_of_notS a b c0 (mem_filter.mp (mem_inter.mp hc0ab).1).2.1 (mem_filter.mp (mem_inter.mp hc0ab).2).2.1, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc0ab).1).2.2 (hf_inj (h.trans hca.symm)),
                fun h => (mem_filter.mp (mem_inter.mp hc0ab).2).2.2 (hf_inj (h.trans hcb.symm))⟩⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
          obtain ⟨hgiN, hgiS, hgif⟩ := hgi_info i hiJ
          have hgi_nb : g i ∈ nb (G11 L v₀) a := mem_of_mem_erase hgiN
          refine ⟨(hP_of_G11 _ (mem_nb.mp hgi_nb)).1, (hP_of_G11 _ (mem_nb.mp hgi_nb)).2,
            havoid_of_notS a (g i) i (mem_filter.mp (mem_of_mem_erase (hJD hiJ))).2.1 hgiS, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_filter.mp (mem_of_mem_erase (hJD hiJ))).2.2 (hf_inj (h.trans hca.symm)), hgif.symm⟩⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hpJ <;> rcases mem_insert.mp hq with rfl | hqJ
          · exact absurd rfl hpq
          · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
            have hne : j ≠ c0 := fun h => hc0_nJ (h ▸ hjJ)
            have hgj_ne_a : g j ≠ a := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hgi_info j hjJ).1)
            have hgj_ne_b : g j ≠ b := (mem_erase.mp (hgi_info j hjJ).1).1
            exact ⟨pair_ne_of_left_eq hab.symm hgj_ne_a hgj_ne_b.symm, fun h => absurd h.symm hne⟩
          · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
            have hne : i ≠ c0 := fun h => hc0_nJ (h ▸ hiJ)
            have hgi_ne_a : g i ≠ a := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hgi_info i hiJ).1)
            have hgi_ne_b : g i ≠ b := (mem_erase.mp (hgi_info i hiJ).1).1
            exact ⟨pair_ne_of_left_eq hgi_ne_a hab.symm hgi_ne_b, fun h => absurd h hne⟩
          · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
            have hij : i ≠ j := fun h => hpq (by subst h; rfl)
            have hgi_ne_a : g i ≠ a := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hgi_info i hiJ).1)
            have hgj_ne_a : g j ≠ a := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hgi_info j hjJ).1)
            exact ⟨pair_ne_of_left_eq hgi_ne_a hgj_ne_a (fun h => hij (hg_inj hiJ hjJ h)), fun h => absurd h hij⟩)
        (fun x hx => by
          rw [hRab, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
          rcases hx with rfl | rfl
          · rw [if_pos (hf_R haR)]
            have hfeq : E0.filter (fun p => a ∈ p.1) = E0 := filter_true_of_mem fun p hp => by
              rcases mem_insert.mp hp with rfl | hpJ; · simp
              · obtain ⟨i, _, rfl⟩ := mem_image.mp hpJ; simp
            have hnot_in : (({a, b} : Block), c0) ∉ J.image fun i => ({a, g i}, i) := fun h => by
              obtain ⟨i, hiJ, heq⟩ := mem_image.mp h; have hi : i = c0 := congrArg Prod.snd heq; exact hc0_nJ (hi ▸ hiJ)
            have hinjJ : Set.InjOn (fun i => (({a, g i} : Block), i)) J := fun _ _ _ _ h => congrArg Prod.snd h
            rw [hfeq, card_insert_of_notMem hnot_in, card_image_of_injOn hinjJ]; omega
          · rw [if_pos (hf_R hbR)]
            have hc1 : 1 ≤ (E0.filter fun p => b ∈ p.1).card :=
              card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩
            omega)
        hR1_le1 (fun h => by omega)
    · -- (1, 2) non-adjacent! a and b share t1 (unique triple of a), and b has a 2nd triple t2' with color c1 ∉ Gb!
      have hnotP : ∃ t ∈ TSet L, a ∈ t ∧ b ∈ t := by
        by_contra hnone; push Not at hnone
        exact hadj (mem_filter.mpr ⟨pair_mem_of_not_in_triple hsize hlin hcov hab
          (fun t ht hsub => hnone t ht (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _)))),
          by simp [(mem_erase.mp ha11).1.symm, (mem_erase.mp hb11).1.symm]⟩)
      obtain ⟨t1, ht1T, hat1, hbt1⟩ := hnotP
      have hbt2_pos : 0 < (((TSet L).filter fun t => b ∈ t).erase t1).card := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht1T, hbt1⟩)]; exact by change 0 < deg (TSet L) b - 1; omega
      obtain ⟨t2, ht2_er⟩ := card_pos.mp hbt2_pos
      obtain ⟨ht21, ht2f⟩ := mem_erase.mp ht2_er
      obtain ⟨ht2T, hbt2⟩ := mem_filter.mp ht2f
      let c1 : Fin 7 := c ⟨t2, ht2T⟩
      have ha_nS1 : a ∉ S c1 := fun haS => by
        obtain ⟨T, hT, haT⟩ := mem_biUnion.mp haS
        have hTc : c T = c ⟨t2, ht2T⟩ := (mem_filter.mp hT).2
        have hTt1 : T.1 = t1 := by
          have h1 : (TSet L).filter (fun t => a ∈ t) = {t1} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht1T, hat1⟩)) (by rw [card_singleton]; exact hda1.le)).symm
          exact mem_singleton.mp (h1 ▸ mem_filter.mpr ⟨T.2, haT⟩)
        exact hc_prop T ⟨t2, ht2T⟩ (fun h => ht21 (hTt1.symm.trans (congrArg Subtype.val h)).symm)
          ⟨b, mem_inter.mpr ⟨hTt1 ▸ hbt1, hbt2⟩⟩ hTc
      let Gb := univ.filter fun i : Fin 7 => b ∉ S i
      have hGb5 : Gb.card = 5 := by rw [hG_card b, hdb2]
      have hc1_nGb : c1 ∉ Gb := fun h => (mem_filter.mp h).2
        (mem_biUnion.mpr ⟨⟨t2, ht2T⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hbt2⟩)
      obtain ⟨c2, hc2Gb⟩ := card_pos.mp (by omega : 0 < Gb.card)
      have hc12 : c1 ≠ c2 := fun h => hc1_nGb (h ▸ hc2Gb)
      obtain ⟨f, hf_inj, hf_V, hf_S, hf1, hf2⟩ :=
        pick_cone_extend_5 hlin hmax c hc_pair ha11 hb11 hab c1 c2 hc12 ha_nS1 (mem_filter.mp hc2Gb).2
      have hNb6 : (nb (G11 L v₀) b).card = 6 := by
        rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hb11).1; omega
      obtain ⟨i2, hi2G, y, hyNb, hyS, hyf⟩ :=
        pick_one_edge hlin hmax c hc_pair f (Gb.erase c2) (by rw [card_erase_of_mem hc2Gb, hGb5]) (nb (G11 L v₀) b) (by omega)
      -- For a: pick 3 edges in Gb (|Gb| = 5, all avoid a!) into Na = nb a (|Na| = 8), avoiding y in color i2!
      have hGb_a : ∀ i ∈ Gb, a ∉ S i := fun i hi haS => by
        obtain ⟨T, hT, haT⟩ := mem_biUnion.mp haS
        have h1 : (TSet L).filter (fun t => a ∈ t) = {t1} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht1T, hat1⟩)) (by rw [card_singleton]; exact hda1.le)).symm
        have hTt1 : T.1 = t1 := mem_singleton.mp (h1 ▸ mem_filter.mpr ⟨T.2, haT⟩)
        exact (mem_filter.mp hi).2 (mem_biUnion.mpr ⟨T, hT, hTt1 ▸ hbt1⟩)
      let Na := nb (G11 L v₀) a
      have hNa8 : Na.card = 8 := by
        rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp ha11).1; omega
      have hb_nNa : b ∉ Na := fun h => hadj (mem_nb.mp h)
      let Av : Fin 7 → Block := fun i => if i = i2 then ((Na \ S i).erase (f i)).erase y else (Na \ S i).erase (f i)
      obtain ⟨J, hJGb, hJ3, g, hg_inj, hg⟩ := defect_hall_exact Gb Av 2 (by
        intro J hJGb
        by_cases hJ2 : J.card ≤ 2
        · omega
        by_cases hJ3 : J.card = 3
        · obtain ⟨i, hiJ⟩ := card_pos.mp (show 0 < (J.erase i2).card by
            by_cases h : i2 ∈ J; · rw [card_erase_of_mem h]; omega
            · rw [erase_eq_of_notMem h]; omega)
          obtain ⟨hine, hiJ'⟩ := mem_erase.mp hiJ
          have hpos : 1 ≤ (Av i).card := by
            rw [show Av i = (Na \ S i).erase (f i) by simp [Av, hine]]
            have h2 : 2 ≤ (Na \ S i).card := by
              have := card_sdiff_add_card_inter Na (S i)
              have hle : (Na ∩ S i).card ≤ 6 := (card_le_card inter_subset_right).trans (hS_le6 i); omega
            by_cases hfi : f i ∈ Na \ S i
            · rw [card_erase_of_mem hfi]; omega
            · rw [erase_eq_of_notMem hfi]; omega
          have := hpos.trans (card_le_card (subset_biUnion_of_mem Av hiJ')); omega
        by_cases hJ4 : J.card = 4
        · by_contra hlt; push Not at hlt
          let B := J.biUnion Av
          change B.card < J.card - 2 at hlt
          have hB_sub : B ⊆ Na := fun x hx => by
            obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; dsimp only [Av] at hxi
            split_ifs at hxi
            · exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hxi))).1
            · exact (mem_sdiff.mp (mem_of_mem_erase hxi)).1
          let W := Na \ B
          have hW7 : 7 ≤ W.card := by rw [card_sdiff_of_subset hB_sub, hNa8]; omega
          obtain ⟨W7, hW7sub, hW7c⟩ := exists_subset_card_eq hW7
          have hnot_i2 : ∀ i ∈ J, i ≠ i2 → 6 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W7).card).choose 2 := fun i hi hine => by
            apply six_pairs_of_six_in_S hmax c hc_pair i W7
            have hsub : W7.erase (f i) ⊆ W7 ∩ S i := fun z hz => by
              obtain ⟨hzf, hzW⟩ := mem_erase.mp hz
              refine mem_inter.mpr ⟨hzW, ?_⟩
              by_contra hns; exact (mem_sdiff.mp (hW7sub hzW)).2
                (mem_biUnion.mpr ⟨i, hi, by simp only [Av, if_neg hine]; exact mem_erase.mpr ⟨hzf, mem_sdiff.mpr ⟨(mem_sdiff.mp (hW7sub hzW)).1, hns⟩⟩⟩)
            have h6 : 6 ≤ (W7.erase (f i)).card := by
              by_cases hfi : f i ∈ W7; · rw [card_erase_of_mem hfi, hW7c]
              · rw [erase_eq_of_notMem hfi, hW7c]; decide
            exact h6.trans (card_le_card hsub)
          have hi2_4 : i2 ∈ J → 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i2, ((A.1 ∩ W7).card).choose 2 := fun hi => by
            apply four_pairs_of_five_in_S hmax c hc_pair i2 W7
            have hsub : (W7.erase (f i2)).erase y ⊆ W7 ∩ S i2 := fun z hz => by
              obtain ⟨hzy, hzf⟩ := mem_erase.mp hz; obtain ⟨hzfi, hzW⟩ := mem_erase.mp hzf
              refine mem_inter.mpr ⟨hzW, ?_⟩
              by_contra hns; exact (mem_sdiff.mp (hW7sub hzW)).2
                (mem_biUnion.mpr ⟨i2, hi, by simp only [Av, if_pos rfl]; exact mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzfi, mem_sdiff.mpr ⟨(mem_sdiff.mp (hW7sub hzW)).1, hns⟩⟩⟩⟩)
            have h5 : 5 ≤ ((W7.erase (f i2)).erase y).card := by
              have h1 : 6 ≤ (W7.erase (f i2)).card := by
                by_cases hf' : f i2 ∈ W7; · rw [card_erase_of_mem hf', hW7c]
                · rw [erase_eq_of_notMem hf', hW7c]; decide
              by_cases hy' : y ∈ W7.erase (f i2); · rw [card_erase_of_mem hy']; omega
              · rw [erase_eq_of_notMem hy']; omega
            exact h5.trans (card_le_card hsub)
          have hsum22 : 22 ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W7).card).choose 2 := by
            by_cases hi2J : i2 ∈ J
            · rw [← add_sum_erase J _ hi2J]
              have h18 : 18 ≤ ∑ i ∈ J.erase i2, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W7).card).choose 2 := by
                calc 18 = ∑ _i ∈ J.erase i2, 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi2J, hJ4]
                  _ ≤ _ := sum_le_sum fun i hi => hnot_i2 i (mem_of_mem_erase hi) (mem_erase.mp hi).1
              have := hi2_4 hi2J; omega
            · calc 22 ≤ ∑ _i ∈ J, 6 := by simp [hJ4]
                _ ≤ _ := sum_le_sum fun i hi => hnot_i2 i hi (fun h => hi2J (h ▸ hi))
          have hle21 := sum_color_pairs_le hlin c J W7
          have hc7 : (7 : ℕ).choose 2 = 21 := by decide
          rw [hW7c, hc7] at hle21; omega
        · have hJ5 : J.card = 5 := by have := card_le_card hJGb; omega
          have hJeq : J = Gb := eq_of_subset_of_card_le hJGb (by omega)
          by_contra hlt; push Not at hlt
          let B := J.biUnion Av
          change B.card < J.card - 2 at hlt
          have hB_sub : B ⊆ Na := fun x hx => by
            obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx; dsimp only [Av] at hxi
            split_ifs at hxi
            · exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hxi))).1
            · exact (mem_sdiff.mp (mem_of_mem_erase hxi)).1
          let W := Na \ B
          have hW6 : 6 ≤ W.card := by rw [card_sdiff_of_subset hB_sub, hNa8]; omega
          obtain ⟨W6, hW6sub, hW6c⟩ := exists_subset_card_eq hW6
          -- c2 ∈ J, c2 ≠ i2, and f c2 = b ∉ Na => W6 ⊆ S c2 => 6 pairs!
          -- Plus 3 colors in (J.erase i2).erase c2 each give 4 pairs => 6 + 12 = 18 > 15!
          have hc2J : c2 ∈ J := hJeq ▸ hc2Gb
          have hc2_ne_i2 : c2 ≠ i2 := (mem_erase.mp hi2G).1.symm
          have hc2_6 : 6 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = c2, ((A.1 ∩ W6).card).choose 2 := by
            apply six_pairs_of_six_in_S hmax c hc_pair c2 W6
            have hsub : W6 ⊆ W6 ∩ S c2 := fun z hz => by
              refine mem_inter.mpr ⟨hz, ?_⟩
              by_contra hns
              have hzf : z ≠ f c2 := fun h => hb_nNa ((h.trans hf2) ▸ (mem_sdiff.mp (hW6sub hz)).1)
              exact (mem_sdiff.mp (hW6sub hz)).2 (mem_biUnion.mpr ⟨c2, hc2J, by
                simp only [Av, if_neg hc2_ne_i2]; exact mem_erase.mpr ⟨hzf, mem_sdiff.mpr ⟨(mem_sdiff.mp (hW6sub hz)).1, hns⟩⟩⟩)
            exact hW6c ▸ card_le_card hsub
          have hoth4 : ∀ i ∈ (J.erase i2).erase c2,
              4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := fun i hi => by
            have hic2 := (mem_erase.mp hi).1
            have hii2 := (mem_erase.mp (mem_of_mem_erase hi)).1
            have hiJ := mem_of_mem_erase (mem_of_mem_erase hi)
            apply four_pairs_of_five_in_S hmax c hc_pair i W6
            have hsub : W6.erase (f i) ⊆ W6 ∩ S i := fun z hz => by
              obtain ⟨hzf, hzW⟩ := mem_erase.mp hz
              refine mem_inter.mpr ⟨hzW, ?_⟩
              by_contra hns; exact (mem_sdiff.mp (hW6sub hzW)).2 (mem_biUnion.mpr ⟨i, hiJ, by
                simp only [Av, if_neg hii2]; exact mem_erase.mpr ⟨hzf, mem_sdiff.mpr ⟨(mem_sdiff.mp (hW6sub hzW)).1, hns⟩⟩⟩)
            have h5 : 5 ≤ (W6.erase (f i)).card := by
              by_cases hfi : f i ∈ W6; · rw [card_erase_of_mem hfi, hW6c]
              · rw [erase_eq_of_notMem hfi, hW6c]; decide
            exact h5.trans (card_le_card hsub)
          have hi2J : i2 ∈ J := hJeq ▸ mem_of_mem_erase hi2G
          have h18 : 18 ≤ ∑ i ∈ J.erase i2, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
            rw [← add_sum_erase (J.erase i2) _ (mem_erase.mpr ⟨hc2_ne_i2, hc2J⟩)]
            have h12 : 12 ≤ ∑ i ∈ (J.erase i2).erase c2, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
              calc 12 = ∑ _i ∈ (J.erase i2).erase c2, 4 := by
                    rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hc2_ne_i2, hc2J⟩), card_erase_of_mem hi2J, hJ5]
                _ ≤ _ := sum_le_sum hoth4
            omega
          have hle15 := sum_color_pairs_le hlin c (J.erase i2) W6
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hW6c, hc6] at hle15; omega)
      have hgi_ok : ∀ i ∈ J, g i ∈ Na ∧ g i ∉ S i ∧ g i ≠ f i ∧ (i = i2 → g i ≠ y) := fun i hi => by
        have hgi := hg i hi; dsimp only [Av] at hgi
        split_ifs at hgi with h
        · exact ⟨(mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hgi))).1,
            (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hgi))).2,
            (mem_erase.mp (mem_of_mem_erase hgi)).1, fun _ => (mem_erase.mp hgi).1⟩
        · exact ⟨(mem_sdiff.mp (mem_of_mem_erase hgi)).1, (mem_sdiff.mp (mem_of_mem_erase hgi)).2,
            (mem_erase.mp hgi).1, fun he => absurd he h⟩
      let E0 : Assign := insert ({b, y}, i2) (J.image fun i => ({a, g i}, i))
      have hy_ne_a : y ≠ a := fun h => hadj (pair_comm' b a ▸ mem_nb.mp (h ▸ hyNb))
      have hy_ne_b : y ≠ b := fun h => nb_G11_not_self (h ▸ hyNb)
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rcases mem_insert.mp hp with rfl | hpJ
        · refine ⟨(hP_of_G11 _ (mem_nb.mp hyNb)).1, (hP_of_G11 _ (mem_nb.mp hyNb)).2,
            havoid_of_notS b y i2 (mem_filter.mp (mem_of_mem_erase hi2G)).2 hyS, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_erase.mp hi2G).1 (hf_inj (h.trans hf2.symm)), hyf.symm⟩⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
          obtain ⟨hgiN, hgiS, hgif, _⟩ := hgi_ok i hiJ
          have hic1 : i ≠ c1 := fun h => hc1_nGb (h ▸ hJGb hiJ)
          refine ⟨(hP_of_G11 _ (mem_nb.mp hgiN)).1, (hP_of_G11 _ (mem_nb.mp hgiN)).2,
            havoid_of_notS a (g i) i (hGb_a i (hJGb hiJ)) hgiS, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hic1 (hf_inj (h.trans hf1.symm)), hgif.symm⟩⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hpJ <;> rcases mem_insert.mp hq with rfl | hqJ
          · exact absurd rfl hpq
          · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
            obtain ⟨hgjN, _, _, hgjy⟩ := hgi_ok j hjJ
            have hgj_ne_b : g j ≠ b := fun h => hb_nNa (h ▸ hgjN)
            exact ⟨pair_ne_of_disj_pt hab.symm hgj_ne_b.symm, fun h =>
              disjoint_pair_of_ne hab.symm hgj_ne_b.symm hy_ne_a (hgjy h.symm).symm⟩
          · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
            obtain ⟨hgiN, _, _, hgiy⟩ := hgi_ok i hiJ
            have hgi_ne_b : g i ≠ b := fun h => hb_nNa (h ▸ hgiN)
            exact ⟨pair_ne_of_disj_pt hab hy_ne_a.symm, fun h =>
              disjoint_pair_of_ne hab hy_ne_a.symm hgi_ne_b (hgiy h)⟩
          · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
            have hij : i ≠ j := fun h => hpq (by subst h; rfl)
            have hgi_ne_a : g i ≠ a := fun h => nb_G11_not_self (h ▸ (hgi_ok i hiJ).1)
            have hgj_ne_a : g j ≠ a := fun h => nb_G11_not_self (h ▸ (hgi_ok j hjJ).1)
            exact ⟨pair_ne_of_left_eq hgi_ne_a hgj_ne_a (fun h => hij (hg_inj hiJ hjJ h)), fun h => absurd h hij⟩)
        (fun x hx => by
          rw [hRab, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
          rcases hx with rfl | rfl
          · rw [if_pos (mem_image.mpr ⟨c1, mem_univ _, hf1⟩)]
            have hsub : (J.image fun i => (({a, g i} : Block), i)) ⊆ E0.filter fun p => a ∈ p.1 := fun p hp => by
              obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp
              exact mem_filter.mpr ⟨mem_insert_of_mem hp, by simp⟩
            have hinjJ : Set.InjOn (fun i => (({a, g i} : Block), i)) J := fun _ _ _ _ h => congrArg Prod.snd h
            have hJ3' : J.card = 3 := by rw [hJ3, hGb5]
            have hc3 := card_le_card hsub; rw [card_image_of_injOn hinjJ, hJ3'] at hc3
            have hc3' : 3 ≤ (E0.filter fun p => a ∈ p.1).card := by convert hc3
            omega
          · rw [if_pos (mem_image.mpr ⟨c2, mem_univ _, hf2⟩)]
            have hc1 : 1 ≤ (E0.filter fun p => b ∈ p.1).card :=
              card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩
            omega)
        hR1_le1 (fun h => by omega)
  rcases hd1_or with hd1_1 | hd1_2 <;> rcases hd2_or with hd2_1 | hd2_2
  · -- R = (1, 1): by hR1_eq2, m = 12 and {u₁, u₂} ∈ G11!
    have hR1_eq : R₁ = R := eq_of_subset_of_card_le
      (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩)
      (by
        have hsub : ({u₁, u₂} : Block) ⊆ R₁ := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hu1_11, hd1_1⟩
          · exact mem_filter.mpr ⟨hu2_11, hd2_1⟩
        rw [hRc]; exact (card_pair hu12).symm.trans_le (card_le_card hsub))
    have hR1_2 : R₁.card = 2 := hR1_eq ▸ hRc
    obtain ⟨_, hm12_eq, hRpair⟩ := hR1_eq2 hR1_2
    have h12P : ({u₁, u₂} : Block) ∈ PSet L := hRpair u₁ hu1R u₂ hu2R hu12
    have h12G : ({u₁, u₂} : Block) ∈ G11 L v₀ := mem_filter.mpr ⟨h12P, by simp [(mem_erase.mp hu1_11).1.symm, (mem_erase.mp hu2_11).1.symm]⟩
    -- Count 2-triple colors C2: sum over Fin 7 of class sizes = 12, each ≤ 2 => 5 ≤ |C2| ≤ 6!
    let C2 : Finset (Fin 7) := univ.filter fun i => ((TSet L).attach.filter fun A => c A = i).card = 2
    have hsum_cls : ∑ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card = 12 := by
      rw [← card_biUnion (fun i _ j _ hij => by
        rw [Function.onFun, disjoint_left]; intro A h1 h2
        exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      have heq : (univ : Finset (Fin 7)).biUnion (fun i => (TSet L).attach.filter fun A => c A = i) = (TSet L).attach := by
        ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun _ => trivial, fun _ => ⟨c A, rfl⟩⟩
      rw [heq, card_attach, hm12_eq]
    have hC2_ge5 : 5 ≤ C2.card := by
      have hle : ∑ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 7 + C2.card := by
        calc ∑ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card
            ≤ ∑ i : Fin 7, (1 + if i ∈ C2 then 1 else 0) := sum_le_sum fun i _ => by
              have h2 := hc_pair i
              split_ifs with hi; · omega
              · have : ((TSet L).attach.filter fun A => c A = i).card ≠ 2 := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
                omega
          _ = 7 + C2.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, univ_inter, sum_const, smul_eq_mul]; simp
      omega
    have hC2_le6 : C2.card ≤ 6 := by
      have hge : 2 * C2.card ≤ ∑ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card := by
        calc 2 * C2.card = ∑ _i ∈ C2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ = ∑ i ∈ C2, ((TSet L).attach.filter fun A => c A = i).card := sum_congr rfl fun i hi => (mem_filter.mp hi).2.symm
          _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
      omega
    let G1 := univ.filter fun i : Fin 7 => u₁ ∉ S i
    let G2 := univ.filter fun i : Fin 7 => u₂ ∉ S i
    have hG1_6 : G1.card = 6 := by rw [hG_card u₁, hd1_1]
    have hG2_6 : G2.card = 6 := by rw [hG_card u₂, hd2_1]
    have hG12_ge5 : 5 ≤ (G1 ∩ G2).card := by
      have := card_union_add_card_inter G1 G2; have hu : (G1 ∪ G2).card ≤ 7 := (card_le_univ _).trans (by simp); omega
    have hC2G12_ge3 : 3 ≤ (C2 ∩ (G1 ∩ G2)).card := by
      have := card_union_add_card_inter C2 (G1 ∩ G2); have hu : (C2 ∪ (G1 ∩ G2)).card ≤ 7 := (card_le_univ _).trans (by simp); omega
    have hex3 : ∃ c0 ∈ C2 ∩ (G1 ∩ G2), ∃ c1 ∈ C2 ∩ (G1 ∩ G2), ∃ c2 ∈ C2 ∩ (G1 ∩ G2),
        c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
      obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hC2G12_ge3
      obtain ⟨a, haT3⟩ := card_pos.mp (by omega : 0 < T3.card)
      obtain ⟨b, c', hbc, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem haT3, hT3c] : (T3.erase a).card = 2)
      have hb_er : b ∈ T3.erase a := her ▸ mem_insert_self _ _
      have hc_er : c' ∈ T3.erase a := her ▸ mem_insert_of_mem (mem_singleton_self _)
      exact ⟨a, hT3sub haT3, b, hT3sub (mem_of_mem_erase hb_er), c', hT3sub (mem_of_mem_erase hc_er),
        (mem_erase.mp hb_er).1.symm, (mem_erase.mp hc_er).1.symm, hbc⟩
    obtain ⟨c0, hc0, c1, hc1, c2, hc2, hc01, hc02, hc12⟩ := hex3
    obtain ⟨f, hf_inj, hf_V, hf_S, hf1, hf2⟩ :=
      pick_cone_extend_5 hlin hmax c hc_pair hu1_11 hu2_11 hu12 c1 c2 hc12
        (mem_filter.mp (mem_inter.mp (mem_inter.mp hc1).2).1).2
        (mem_filter.mp (mem_inter.mp (mem_inter.mp hc2).2).2).2
    -- Helper: for ANY vertex u with deg_T u = 1 and any 2-subset {a, b} ⊆ C2 ∩ Gu,
    -- there exists a <2-triple color cs ∈ Gu \ {a, b} with |S cs| ≤ 3!
    have hex_small : ∀ (u : Point) (Gu : Finset (Fin 7)), Gu = univ.filter (fun i => u ∉ S i) → Gu.card = 6 →
        ∀ (a b : Fin 7), a ∈ C2 → b ∈ C2 → ∃ cs ∈ (Gu.erase a).erase b, (S cs).card ≤ 3 := by
      intro u Gu hGu hGu6 a b haC2 hbC2
      have hnotC2_in_Gu : ∃ cs ∈ Gu, cs ∉ C2 := by
        by_cases h6 : C2.card = 6
        · obtain ⟨cs, hcs_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (subset_univ C2), card_univ, Fintype.card_fin, h6] : (univ \ C2).card = 1)
          have hcs_nC2 : cs ∉ C2 := (mem_sdiff.mp (hcs_eq ▸ mem_singleton_self cs)).2
          have hcls0 : ((TSet L).attach.filter fun A => c A = cs).card = 0 := by
            have hsum_C2 : ∑ i ∈ C2, ((TSet L).attach.filter fun A => c A = i).card = 12 := by
              rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, smul_eq_mul, h6]
            have hsp := add_sum_erase (univ : Finset (Fin 7)) (fun i => ((TSet L).attach.filter fun A => c A = i).card) (mem_univ cs)
            have heqC2 : (univ : Finset (Fin 7)).erase cs = C2 := by
              ext x; simp only [mem_erase, mem_univ, and_true]
              constructor
              · intro hx; by_contra hnc
                exact hx (mem_singleton.mp (hcs_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hnc⟩))
              · intro hx h; exact hcs_nC2 (h ▸ hx)
            rw [heqC2, hsum_C2] at hsp; omega
          have hcs_inGu : cs ∈ Gu := by
            rw [hGu]; refine mem_filter.mpr ⟨mem_univ _, fun huS => ?_⟩
            obtain ⟨A, hA, _⟩ := mem_biUnion.mp huS
            exact absurd (card_pos.mpr ⟨A, hA⟩) (by omega)
          exact ⟨cs, hcs_inGu, hcs_nC2⟩
        · have hC2_5 : C2.card = 5 := by omega
          have hne : (Gu \ C2).Nonempty := card_pos.mp (by
            have := card_sdiff_add_card_inter Gu C2
            have hle : (Gu ∩ C2).card ≤ 5 := (card_le_card inter_subset_right).trans hC2_5.le; omega)
          obtain ⟨cs, hcs⟩ := hne; exact ⟨cs, (mem_sdiff.mp hcs).1, (mem_sdiff.mp hcs).2⟩
      obtain ⟨cs, hcsGu, hcs_nC2⟩ := hnotC2_in_Gu
      have hcls_le1 : ((TSet L).attach.filter fun A => c A = cs).card ≤ 1 := by
        have h2 := hc_pair cs; have hne2 : ((TSet L).attach.filter fun A => c A = cs).card ≠ 2 := fun h => hcs_nC2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      refine ⟨cs, mem_erase.mpr ⟨fun h => hcs_nC2 (h ▸ hbC2), mem_erase.mpr ⟨fun h => hcs_nC2 (h ▸ haC2), hcsGu⟩⟩, ?_⟩
      calc (S cs).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = cs, A.1.card := card_biUnion_le
        _ = ((TSet L).attach.filter fun A => c A = cs).card * 3 := by
            rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
        _ ≤ 3 := by omega
    -- Pick 2 edges for u₁ in D1 = (G1.erase c0).erase c1 into N1 = (nb u₁).erase u₂ (|N1| = 7)
    let D1 := (G1.erase c0).erase c1
    let N1 := (nb (G11 L v₀) u₁).erase u₂
    have hD1_4 : D1.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hc01.symm, (mem_inter.mp (mem_inter.mp hc1).2).1⟩),
        card_erase_of_mem (mem_inter.mp (mem_inter.mp hc0).2).1, hG1_6]
    have hN1_7 : N1.card = 7 := by
      rw [card_erase_of_mem (mem_nb.mpr h12G), nb_card hG11_2]
      have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hu1_11).1; omega
    obtain ⟨cs1, hcs1D1, hcs1_le3⟩ := hex_small u₁ G1 rfl hG1_6 c0 c1 (mem_inter.mp hc0).1 (mem_inter.mp hc1).1
    have hc2D1 : c2 ∈ D1 := mem_erase.mpr ⟨hc12.symm, mem_erase.mpr ⟨hc02.symm, (mem_inter.mp (mem_inter.mp hc2).2).1⟩⟩
    have hcs1_ne_c2 : cs1 ≠ c2 := fun h => by
      have hS := hcs1_le3; subst h
      have h2 : ((TSet L).attach.filter fun A => c A = cs1).card = 2 := (mem_filter.mp (mem_inter.mp hc2).1).2
      obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp h2
      have hdisj : Disjoint A.1 B.1 := by
        rw [disjoint_iff_inter_eq_empty]; by_contra hne
        exact hc_prop A B hAB (nonempty_iff_ne_empty.mpr hne)
          ((mem_filter.mp (hEq ▸ mem_insert_self _ _)).2.trans (mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).2.symm)
      have h6 : (S cs1).card = 6 := by
        dsimp only [S]; rw [hEq, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj,
          triple_card_eq3 hmax A.2, triple_card_eq3 hmax B.2]
      omega
    let Av1 : Fin 7 → Block := fun i => (N1 \ S i).erase (f i)
    have hAv1_cs1 : 3 ≤ (Av1 cs1).card := by
      have h4 : 4 ≤ (N1 \ S cs1).card := by
        have := card_sdiff_add_card_inter N1 (S cs1)
        have hle : (N1 ∩ S cs1).card ≤ 3 := (card_le_card inter_subset_right).trans hcs1_le3; omega
      by_cases hf' : f cs1 ∈ N1 \ S cs1; · rw [show Av1 cs1 = (N1 \ S cs1).erase (f cs1) from rfl, card_erase_of_mem hf']; omega
      · rw [show Av1 cs1 = (N1 \ S cs1).erase (f cs1) from rfl, erase_eq_of_notMem hf']; omega
    have hAv1_c2 : 1 ≤ (Av1 c2).card := by
      have h1 : 1 ≤ (N1 \ S c2).card := by
        have := card_sdiff_add_card_inter N1 (S c2)
        have hle : (N1 ∩ S c2).card ≤ 6 := (card_le_card inter_subset_right).trans (hS_le6 c2); omega
      have hfn : f c2 ∉ N1 \ S c2 := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 hf2
      rw [show Av1 c2 = (N1 \ S c2).erase (f c2) from rfl, erase_eq_of_notMem hfn]; exact h1
    obtain ⟨J1, hJ1D1, hJ1c, g1, hg1_inj, hg1⟩ := defect_hall_exact D1 Av1 2 (by
      intro J hJD
      by_cases hJ2 : J.card ≤ 2; · omega
      by_cases hJ3 : J.card = 3
      · by_cases hcs : cs1 ∈ J
        · have := hAv1_cs1.trans (card_le_card (subset_biUnion_of_mem Av1 hcs)); omega
        · have hc2J : c2 ∈ J := by
            by_contra hnc2
            have hsub : J ⊆ (D1.erase cs1).erase c2 := fun i hi =>
              mem_erase.mpr ⟨fun h => hnc2 (h ▸ hi), mem_erase.mpr ⟨fun h => hcs (h ▸ hi), hJD hi⟩⟩
            have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hcs1_ne_c2.symm, hc2D1⟩), card_erase_of_mem hcs1D1, hD1_4] at this; omega
          have := hAv1_c2.trans (card_le_card (subset_biUnion_of_mem Av1 hc2J)); omega
      · have hJeq : J = D1 := eq_of_subset_of_card_le hJD (by omega)
        have hcs1J : cs1 ∈ J := by rw [hJeq]; exact hcs1D1
        have hJ4 : J.card = 4 := by rw [hJeq, hD1_4]
        have := hAv1_cs1.trans (card_le_card (subset_biUnion_of_mem Av1 hcs1J)); omega)
    -- Pick 2 edges for u₂ in D2 = (G2.erase c0).erase c2 into N2 = (nb u₂).erase u₁ (|N2| = 7), avoiding g1 i in color i ∈ J1!
    let D2 := (G2.erase c0).erase c2
    let N2 := (nb (G11 L v₀) u₂).erase u₁
    have hD2_4 : D2.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hc02.symm, (mem_inter.mp (mem_inter.mp hc2).2).2⟩),
        card_erase_of_mem (mem_inter.mp (mem_inter.mp hc0).2).2, hG2_6]
    have hN2_7 : N2.card = 7 := by
      rw [card_erase_of_mem (mem_nb.mpr (pair_comm' u₁ u₂ ▸ h12G)), nb_card hG11_2]
      have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hu2_11).1; omega
    obtain ⟨cs2, hcs2D2, hcs2_le3⟩ := hex_small u₂ G2 rfl hG2_6 c0 c2 (mem_inter.mp hc0).1 (mem_inter.mp hc2).1
    have hc1D2 : c1 ∈ D2 := mem_erase.mpr ⟨hc12, mem_erase.mpr ⟨hc01.symm, (mem_inter.mp (mem_inter.mp hc1).2).2⟩⟩
    have hcs2_ne_c1 : cs2 ≠ c1 := fun h => by
      have hS := hcs2_le3; subst h
      have h2 : ((TSet L).attach.filter fun A => c A = cs2).card = 2 := (mem_filter.mp (mem_inter.mp hc1).1).2
      obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp h2
      have hdisj : Disjoint A.1 B.1 := by
        rw [disjoint_iff_inter_eq_empty]; by_contra hne
        exact hc_prop A B hAB (nonempty_iff_ne_empty.mpr hne)
          ((mem_filter.mp (hEq ▸ mem_insert_self _ _)).2.trans (mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).2.symm)
      have h6 : (S cs2).card = 6 := by
        dsimp only [S]; rw [hEq, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj,
          triple_card_eq3 hmax A.2, triple_card_eq3 hmax B.2]
      omega
    let Av2 : Fin 7 → Block := fun i => if i ∈ J1 then ((N2 \ S i).erase (f i)).erase (g1 i) else (N2 \ S i).erase (f i)
    have hAv2_cs2 : 2 ≤ (Av2 cs2).card := by
      have h4 : 4 ≤ (N2 \ S cs2).card := by
        have := card_sdiff_add_card_inter N2 (S cs2)
        have hle : (N2 ∩ S cs2).card ≤ 3 := (card_le_card inter_subset_right).trans hcs2_le3; omega
      have h3 : 3 ≤ ((N2 \ S cs2).erase (f cs2)).card := by
        by_cases hf' : f cs2 ∈ N2 \ S cs2; · rw [card_erase_of_mem hf']; omega
        · rw [erase_eq_of_notMem hf']; omega
      dsimp only [Av2]; split_ifs
      · by_cases hg' : g1 cs2 ∈ (N2 \ S cs2).erase (f cs2); · rw [card_erase_of_mem hg']; omega
        · rw [erase_eq_of_notMem hg']; omega
      · omega
    have hAv2_c1 : 1 ≤ (Av2 c1).card := by
      have hc1_nJ1 : c1 ∉ J1 := fun h => (mem_erase.mp (hJ1D1 h)).1 rfl
      have h1 : 1 ≤ (N2 \ S c1).card := by
        have := card_sdiff_add_card_inter N2 (S c1)
        have hle : (N2 ∩ S c1).card ≤ 6 := (card_le_card inter_subset_right).trans (hS_le6 c1); omega
      have hfn : f c1 ∉ N2 \ S c1 := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 hf1
      rw [show Av2 c1 = (N2 \ S c1).erase (f c1) by simp [Av2, hc1_nJ1], erase_eq_of_notMem hfn]; exact h1
    obtain ⟨J2, hJ2D2, hJ2c, g2, hg2_inj, hg2⟩ := defect_hall_exact D2 Av2 2 (by
      intro J hJD
      by_cases hJ2 : J.card ≤ 2; · omega
      by_cases hJ3 : J.card = 3
      · by_cases hcs : cs2 ∈ J
        · have := hAv2_cs2.trans (card_le_card (subset_biUnion_of_mem Av2 hcs)); omega
        · have hc1J : c1 ∈ J := by
            by_contra hnc1
            have hsub : J ⊆ (D2.erase cs2).erase c1 := fun i hi =>
              mem_erase.mpr ⟨fun h => hnc1 (h ▸ hi), mem_erase.mpr ⟨fun h => hcs (h ▸ hi), hJD hi⟩⟩
            have := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨hcs2_ne_c1.symm, hc1D2⟩), card_erase_of_mem hcs2D2, hD2_4] at this; omega
          have := hAv2_c1.trans (card_le_card (subset_biUnion_of_mem Av2 hc1J)); omega
      · have hJeq : J = D2 := eq_of_subset_of_card_le hJD (by omega)
        have hcs2J : cs2 ∈ J := by rw [hJeq]; exact hcs2D2
        have hJ4 : J.card = 4 := by rw [hJeq, hD2_4]
        have := hAv2_cs2.trans (card_le_card (subset_biUnion_of_mem Av2 hcs2J)); omega)
    have hg1_ok : ∀ i ∈ J1, g1 i ∈ N1 ∧ g1 i ∉ S i ∧ g1 i ≠ f i := fun i hi =>
      ⟨(mem_sdiff.mp (mem_of_mem_erase (hg1 i hi))).1, (mem_sdiff.mp (mem_of_mem_erase (hg1 i hi))).2, (mem_erase.mp (hg1 i hi)).1⟩
    have hg2_ok : ∀ i ∈ J2, g2 i ∈ N2 ∧ g2 i ∉ S i ∧ g2 i ≠ f i ∧ (i ∈ J1 → g2 i ≠ g1 i) := fun i hi => by
      have h := hg2 i hi; dsimp only [Av2] at h; split_ifs at h with hJ1
      · exact ⟨(mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase h))).1,
          (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase h))).2,
          (mem_erase.mp (mem_of_mem_erase h)).1, fun _ => (mem_erase.mp h).1⟩
      · exact ⟨(mem_sdiff.mp (mem_of_mem_erase h)).1, (mem_sdiff.mp (mem_of_mem_erase h)).2,
          (mem_erase.mp h).1, fun hm => absurd hm hJ1⟩
    let E1 : Assign := J1.image fun i => ({u₁, g1 i}, i)
    let E2 : Assign := J2.image fun i => ({u₂, g2 i}, i)
    let E0 : Assign := insert ({u₁, u₂}, c0) (E1 ∪ E2)
    have hE0_ok : ∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1 := by
      intro p hp; rcases mem_insert.mp hp with rfl | hpu
      · refine ⟨h12P, (hP_of_G11 _ h12G).2,
          havoid_of_notS u₁ u₂ c0 (mem_filter.mp (mem_inter.mp (mem_inter.mp hc0).2).1).2
            (mem_filter.mp (mem_inter.mp (mem_inter.mp hc0).2).2).2, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hc01 (hf_inj (h.trans hf1.symm)), fun h => hc02 (hf_inj (h.trans hf2.symm))⟩⟩
      · rcases mem_union.mp hpu with hp1 | hp2
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp1
          obtain ⟨hgiN, hgiS, hgif⟩ := hg1_ok i hiJ
          have hi1 := hJ1D1 hiJ
          refine ⟨(hP_of_G11 _ (mem_nb.mp (mem_of_mem_erase hgiN))).1, (hP_of_G11 _ (mem_nb.mp (mem_of_mem_erase hgiN))).2,
            havoid_of_notS u₁ (g1 i) i (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hi1))).2 hgiS, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_erase.mp hi1).1 (hf_inj (h.trans hf1.symm)), hgif.symm⟩⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp2
          obtain ⟨hgiN, hgiS, hgif, _⟩ := hg2_ok i hiJ
          have hi2 := hJ2D2 hiJ
          refine ⟨(hP_of_G11 _ (mem_nb.mp (mem_of_mem_erase hgiN))).1, (hP_of_G11 _ (mem_nb.mp (mem_of_mem_erase hgiN))).2,
            havoid_of_notS u₂ (g2 i) i (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hi2))).2 hgiS, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_erase.mp hi2).1 (hf_inj (h.trans hf2.symm)), hgif.symm⟩⟩
    have hE0_disj : ∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
      intro p hp q hq hpq
      rcases mem_insert.mp hp with rfl | hpu <;> rcases mem_insert.mp hq with rfl | hqu
      · exact absurd rfl hpq
      · rcases mem_union.mp hqu with hq1 | hq2
        · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq1
          have hjc0 : j ≠ c0 := (mem_erase.mp (mem_of_mem_erase (hJ1D1 hjJ))).1
          have hgj_ne1 : g1 j ≠ u₁ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg1_ok j hjJ).1)
          have hgj_ne2 : g1 j ≠ u₂ := (mem_erase.mp (hg1_ok j hjJ).1).1
          exact ⟨pair_ne_of_left_eq hu12.symm hgj_ne1 hgj_ne2.symm, fun h => absurd h.symm hjc0⟩
        · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq2
          have hjc0 : j ≠ c0 := (mem_erase.mp (mem_of_mem_erase (hJ2D2 hjJ))).1
          have hgj_ne1 : g2 j ≠ u₁ := (mem_erase.mp (hg2_ok j hjJ).1).1
          have hgj_ne2 : g2 j ≠ u₂ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg2_ok j hjJ).1)
          exact ⟨by rw [pair_comm' u₁ u₂]; exact pair_ne_of_left_eq hu12 hgj_ne2 hgj_ne1.symm, fun h => absurd h.symm hjc0⟩
      · rcases mem_union.mp hpu with hp1 | hp2
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp1
          have hic0 : i ≠ c0 := (mem_erase.mp (mem_of_mem_erase (hJ1D1 hiJ))).1
          have hgi_ne1 : g1 i ≠ u₁ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg1_ok i hiJ).1)
          have hgi_ne2 : g1 i ≠ u₂ := (mem_erase.mp (hg1_ok i hiJ).1).1
          exact ⟨pair_ne_of_left_eq hgi_ne1 hu12.symm hgi_ne2, fun h => absurd h hic0⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp2
          have hic0 : i ≠ c0 := (mem_erase.mp (mem_of_mem_erase (hJ2D2 hiJ))).1
          have hgi_ne1 : g2 i ≠ u₁ := (mem_erase.mp (hg2_ok i hiJ).1).1
          have hgi_ne2 : g2 i ≠ u₂ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg2_ok i hiJ).1)
          exact ⟨by rw [pair_comm' u₁ u₂]; exact pair_ne_of_left_eq hgi_ne2 hu12 hgi_ne1, fun h => absurd h hic0⟩
      · rcases mem_union.mp hpu with hp1 | hp2 <;> rcases mem_union.mp hqu with hq1 | hq2
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp1; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq1
          have hij : i ≠ j := fun h => hpq (by subst h; rfl)
          have hgi_ne : g1 i ≠ u₁ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg1_ok i hiJ).1)
          have hgj_ne : g1 j ≠ u₁ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg1_ok j hjJ).1)
          exact ⟨pair_ne_of_left_eq hgi_ne hgj_ne (fun h => hij (hg1_inj hiJ hjJ h)), fun h => absurd h hij⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp1; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq2
          have hgi_ne2 : g1 i ≠ u₂ := (mem_erase.mp (hg1_ok i hiJ).1).1
          have hgj_ne1 : g2 j ≠ u₁ := (mem_erase.mp (hg2_ok j hjJ).1).1
          exact ⟨pair_ne_of_disj_pt hu12 hgj_ne1.symm, fun hij =>
            disjoint_pair_of_ne hu12 hgj_ne1.symm hgi_ne2 (by subst hij; exact ((hg2_ok i hjJ).2.2.2 hiJ).symm)⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp2; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq1
          have hgi_ne1 : g2 i ≠ u₁ := (mem_erase.mp (hg2_ok i hiJ).1).1
          have hgj_ne2 : g1 j ≠ u₂ := (mem_erase.mp (hg1_ok j hjJ).1).1
          exact ⟨pair_ne_of_disj_pt hu12.symm hgj_ne2.symm, fun hij =>
            disjoint_pair_of_ne hu12.symm hgj_ne2.symm hgi_ne1 (by subst hij; exact (hg2_ok i hiJ).2.2.2 hjJ)⟩
        · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hp2; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hq2
          have hij : i ≠ j := fun h => hpq (by subst h; rfl)
          have hgi_ne : g2 i ≠ u₂ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg2_ok i hiJ).1)
          have hgj_ne : g2 j ≠ u₂ := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (hg2_ok j hjJ).1)
          exact ⟨pair_ne_of_left_eq hgi_ne hgj_ne (fun h => hij (hg2_inj hiJ hjJ h)), fun h => absurd h hij⟩
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) ∅
      (empty_subset _) (fun _ h => (notMem_empty _ h).elim) hval hcone ?_ hR_le4 hsupp11 (Or.inr ⟨hRc, rfl, hRpair⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
        rw [hReq, mem_insert, mem_singleton] at hvR; simp only [eq_comm (a := v)] at hvR
        rcases hvR with rfl | rfl
        · rw [if_pos (mem_image.mpr ⟨c1, mem_univ _, hf1⟩)] at h1
          have hsub : insert (({u₁, u₂} : Block), c0) E1 ⊆ E0.filter fun p => u₁ ∈ p.1 := fun p hp => by
            rcases mem_insert.mp hp with rfl | hp1
            · exact mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩
            · obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
              exact mem_filter.mpr ⟨mem_insert_of_mem (mem_union_left _ hp1), by simp⟩
          have hnot1 : (({u₁, u₂} : Block), c0) ∉ E1 := fun h => by
            obtain ⟨i, hiJ, heq⟩ := mem_image.mp h
            exact (mem_erase.mp (mem_of_mem_erase (hJ1D1 hiJ))).1 (congrArg Prod.snd heq)
          have hinj1 : Set.InjOn (fun i => (({u₁, g1 i} : Block), i)) J1 := fun _ _ _ _ h => congrArg Prod.snd h
          have hc3 := card_le_card hsub; rw [card_insert_of_notMem hnot1, card_image_of_injOn hinj1] at hc3; omega
        · rw [if_pos (mem_image.mpr ⟨c2, mem_univ _, hf2⟩)] at h1
          have hsub : insert (({u₁, u₂} : Block), c0) E2 ⊆ E0.filter fun p => u₂ ∈ p.1 := fun p hp => by
            rcases mem_insert.mp hp with rfl | hp2
            · exact mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩
            · obtain ⟨i, _, rfl⟩ := mem_image.mp hp2
              exact mem_filter.mpr ⟨mem_insert_of_mem (mem_union_right _ hp2), by simp⟩
          have hnot2 : (({u₁, u₂} : Block), c0) ∉ E2 := fun h => by
            obtain ⟨i, hiJ, heq⟩ := mem_image.mp h
            exact (mem_erase.mp (mem_of_mem_erase (hJ2D2 hiJ))).1 (congrArg Prod.snd heq)
          have hinj2 : Set.InjOn (fun i => (({u₂, g2 i} : Block), i)) J2 := fun _ _ _ _ h => congrArg Prod.snd h
          have hc3 := card_le_card hsub; rw [card_insert_of_notMem hnot2, card_image_of_injOn hinj2] at hc3; omega
      · exact hother_deg5 _ v hv11 hvR
  · exact hsolve_12 u₁ u₂ hReq hu12 hu1_11 hu2_11 hd1_1 hd2_2
  · exact hsolve_12 u₂ u₁ (by rw [hReq, pair_comm']) hu12.symm hu2_11 hu1_11 hd2_1 hd1_2
  · -- R = (2, 2)
    have hR1_0 : R₁.card ≤ 1 := by
      have : R₁ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hxR : x ∈ R := mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩
        rw [hReq, mem_insert, mem_singleton] at hxR; have := (mem_filter.mp hx).2
        rcases hxR with rfl | rfl <;> omega
      rw [this, card_empty]; decide
    by_cases hadj : ({u₁, u₂} : Block) ∈ G11 L v₀
    · obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
      obtain ⟨c1, _, hc1⟩ := mem_image.mp (hf_R hu1R)
      obtain ⟨c2, _, hc2⟩ := mem_image.mp (hf_R hu2R)
      let H1 := univ.filter fun i : Fin 7 => u₁ ∉ S i ∧ i ≠ c1
      let H2 := univ.filter fun i : Fin 7 => u₂ ∉ S i ∧ i ≠ c2
      have hH1_4 : H1.card = 4 := by rw [hH_card f u₁ c1 hc1 (hc1 ▸ hf_S c1), hd1_2]
      have hH2_4 : H2.card = 4 := by rw [hH_card f u₂ c2 hc2 (hc2 ▸ hf_S c2), hd2_2]
      obtain ⟨c0, hc0⟩ := card_pos.mp (by
        have := card_union_add_card_inter H1 H2; have hu : (H1 ∪ H2).card ≤ 7 := (card_le_univ _).trans (by simp); omega : 0 < (H1 ∩ H2).card)
      let E0 : Assign := {({u₁, u₂}, c0)}
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rw [mem_singleton.mp hp]; refine ⟨(hP_of_G11 _ hadj).1, (hP_of_G11 _ hadj).2,
          havoid_of_notS u₁ u₂ c0 (mem_filter.mp (mem_inter.mp hc0).1).2.1 (mem_filter.mp (mem_inter.mp hc0).2).2.1, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc0).1).2.2 (hf_inj (h.trans hc1.symm)),
              fun h => (mem_filter.mp (mem_inter.mp hc0).2).2.2 (hf_inj (h.trans hc2.symm))⟩⟩)
        (fun p hp q hq hpq => absurd ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm) hpq)
        (fun x hx => by
          have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x
          rw [hReq, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
          rcases hx with rfl | rfl
          · rw [if_pos (hf_R hu1R)]; have hc1' : 1 ≤ (E0.filter fun p => u₁ ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_singleton_self _, by simp⟩⟩; omega
          · rw [if_pos (hf_R hu2R)]; have hc1' : 1 ≤ (E0.filter fun p => u₂ ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_singleton_self _, by simp⟩⟩; omega)
        hR1_0 (fun h => by omega)
    · -- (2, 2) non-adjacent! Use pick_cone_cover_avoid + pick_two_edges_R22_nonadj!
      obtain ⟨f, hf_inj, hf_V, hf_S, hf_R, hf_min⟩ :=
        pick_cone_cover_avoid hlin hmax hv₀ c hc_pair R (nb (G11 L v₀) u₂) hR_sub (by omega) hRd2
      obtain ⟨c1, _, hc1⟩ := mem_image.mp (hf_R hu1R)
      obtain ⟨c2, _, hc2⟩ := mem_image.mp (hf_R hu2R)
      obtain ⟨i1, w1, i2, w2, hu1S, hi1c1, hw1N, hw1S, hw1f, hu2S, hi2c2, hw2N, hw2S, hw2f, hne12⟩ :=
        pick_two_edges_R22_nonadj hsize hlin hcov hmax hv₀ c hc_prop hc_pair hu1_11 hu2_11 hu12 hd1_2 hd2_2 hadj
          f hf_inj hf_V hf_S c1 c2 hc1 hc2 (by simpa only [hReq] using hf_min)
      let E0 : Assign := {({u₁, w1}, i1), ({u₂, w2}, i2)}
      have hw1_ne2 : w1 ≠ u₂ := fun h => hadj (mem_nb.mp (h ▸ hw1N))
      have hw2_ne1 : w2 ≠ u₁ := fun h => hadj (pair_comm' u₂ u₁ ▸ mem_nb.mp (h ▸ hw2N))
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rcases mem_insert.mp hp with rfl | hp2
        · refine ⟨(hP_of_G11 _ (mem_nb.mp hw1N)).1, (hP_of_G11 _ (mem_nb.mp hw1N)).2, havoid_of_notS u₁ w1 i1 hu1S hw1S, by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hi1c1 (hf_inj (h.trans hc1.symm)), hw1f.symm⟩⟩
        · rw [mem_singleton.mp hp2]
          refine ⟨(hP_of_G11 _ (mem_nb.mp hw2N)).1, (hP_of_G11 _ (mem_nb.mp hw2N)).2, havoid_of_notS u₂ w2 i2 hu2S hw2S, by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hi2c2 (hf_inj (h.trans hc2.symm)), hw2f.symm⟩⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hp2 <;> rcases mem_insert.mp hq with rfl | hq2
          · exact absurd rfl hpq
          · rw [mem_singleton.mp hq2]
            exact ⟨pair_ne_of_disj_pt hu12 hw2_ne1.symm, fun h =>
              disjoint_pair_of_ne hu12 hw2_ne1.symm hw1_ne2 (hne12.resolve_left (not_not.mpr h))⟩
          · rw [mem_singleton.mp hp2]
            exact ⟨pair_ne_of_disj_pt hu12.symm hw1_ne2.symm, fun h =>
              disjoint_pair_of_ne hu12.symm hw1_ne2.symm hw2_ne1 (hne12.resolve_left (not_not.mpr h.symm)).symm⟩
          · exact absurd ((mem_singleton.mp hp2).trans (mem_singleton.mp hq2).symm) hpq)
        (fun x hx => by
          have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x
          rw [hReq, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
          rcases hx with rfl | rfl
          · rw [if_pos (hf_R hu1R)]; have hc1' : 1 ≤ (E0.filter fun p => u₁ ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
          · rw [if_pos (hf_R hu2R)]; have hc1' : 1 ≤ (E0.filter fun p => u₂ ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), by simp⟩⟩; omega)
        hR1_0 (fun h => by omega)

set_option maxHeartbeats 800000 in
private theorem solve_m12_13_R3 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 3) :
    Colorable L := by
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 3 at hRc
  have hR1_le1 : R₁.card ≤ 1 := by
    by_contra! h2; have hR1_2 : R₁.card = 2 := by omega
    have := (hR1_eq2 hR1_2).1; omega
  obtain ⟨u₁, hu1R⟩ := card_pos.mp (by omega : 0 < R.card)
  obtain ⟨u₂, u₃, hu23, hRer⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1R, hRc] : (R.erase u₁).card = 2)
  have hu2_er : u₂ ∈ R.erase u₁ := hRer ▸ mem_insert_self _ _
  have hu3_er : u₃ ∈ R.erase u₁ := hRer ▸ mem_insert_of_mem (mem_singleton_self _)
  have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu2_er).1.symm
  have hu13 : u₁ ≠ u₃ := (mem_erase.mp hu3_er).1.symm
  have hu2R : u₂ ∈ R := mem_of_mem_erase hu2_er; have hu3R : u₃ ∈ R := mem_of_mem_erase hu3_er
  have hReq : R = {u₁, u₂, u₃} := by
    symm; exact eq_of_subset_of_card_le (insert_subset hu1R (insert_subset hu2R (singleton_subset_iff.mpr hu3R)))
      (by rw [card_insert_of_notMem (by simp [hu12, hu13]), card_pair hu23, hRc])
  -- Helper for R = (1, 2, 2) with a ∈ R₁ and b, d ∈ R₂
  have hsolve_122 : ∀ (a b d : Point), R = {a, b, d} → a ≠ b → a ≠ d → b ≠ d →
      a ∈ V11 v₀ → b ∈ V11 v₀ → d ∈ V11 v₀ →
      deg (TSet L) a = 1 → deg (TSet L) b = 2 → deg (TSet L) d = 2 → Colorable L := by
    intro a b d hRabd hab had hbd ha11 hb11 hd11 hda1 hdb2 hdd2
    have haR : a ∈ R := hRabd ▸ mem_insert_self _ _
    have hbR : b ∈ R := hRabd ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hdR : d ∈ R := hRabd ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hT_sub_V11 : ∀ t ∈ TSet L, t ⊆ V11 v₀ := fun t ht x hx =>
      mem_erase.mpr ⟨fun h0 => by
        have := hv₀ t (mem_filter.mp ht).1 (h0 ▸ hx); have := triple_card_eq3 hmax ht; omega, mem_univ x⟩
    -- Subcase helper when {a, b} ∉ G11 (forces {a, d}, {b, d} ∈ G11, m = 12, |TQ| = 8!)
    have hsolve_122_nonadj : ∀ (x y : Point), R = {a, x, y} → a ≠ x → a ≠ y → x ≠ y →
        x ∈ V11 v₀ → y ∈ V11 v₀ → deg (TSet L) x = 2 → deg (TSet L) y = 2 →
        ({a, x} : Block) ∉ G11 L v₀ → Colorable L := by
      intro x y hRaxy hax hay hxy hx11 hy11 hdx2 hdy2 hnax
      have hxR : x ∈ R := hRaxy ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hyR : y ∈ R := hRaxy ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hnotP : ∀ u ∈ V11 v₀, ∀ v ∈ V11 v₀, u ≠ v → ({u, v} : Block) ∉ G11 L v₀ →
          ∃ t ∈ TSet L, u ∈ t ∧ v ∈ t := fun u hu v hv huv hng => by
        by_contra hnone; push Not at hnone
        exact hng (mem_filter.mpr ⟨pair_mem_of_not_in_triple hsize hlin hcov huv
          (fun t ht hsub => hnone t ht (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _)))),
          by simp [(mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm]⟩)
      obtain ⟨t1, ht1T, hat1, hxt1⟩ := hnotP a ha11 x hx11 hax hnax
      let Q := V11 v₀ \ R
      have hQ8 : Q.card = 8 := by
        rw [card_sdiff_of_subset hR_sub, hRc]; dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
      have hTQ_le8 := card_triples_in_8_le8 hlin hmax hQ8
      have hsp_Q := card_filter_add_card_filter_not (s := TSet L) (p := fun t => t ⊆ Q)
      -- Every triple not in Q contains a, x, or y; a's ONLY triple is t1 (which also contains x),
      -- x has 1 other triple tx, y has 2 triples ty1, ty2 => at most 4 triples not in Q!
      -- And if y ∈ t1 or tx contains y, at most 3 triples not in Q => |TQ| ≥ 9 > 8, impossible!
      have hta_eq : (TSet L).filter (fun t => a ∈ t) = {t1} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht1T, hat1⟩)) (by rw [card_singleton]; exact hda1.le)).symm
      have hTU_sub : (TSet L).filter (fun t => ¬ t ⊆ Q) ⊆
          insert t1 (((TSet L).filter (fun t => x ∈ t)).erase t1 ∪ ((TSet L).filter fun t => y ∈ t)) := fun t ht => by
        obtain ⟨htT, hntQ⟩ := mem_filter.mp ht
        by_cases htt1 : t = t1; · exact mem_insert.mpr (Or.inl htt1)
        · obtain ⟨z, hzt, hznQ⟩ := not_subset.mp hntQ
          have hzR : z ∈ R := by by_contra h; exact hznQ (mem_sdiff.mpr ⟨hT_sub_V11 t htT hzt, h⟩)
          rw [hRaxy, mem_insert, mem_insert, mem_singleton] at hzR
          apply mem_insert_of_mem
          rcases hzR with rfl | rfl | rfl
          · exact absurd (mem_singleton.mp (hta_eq ▸ mem_filter.mpr ⟨htT, hzt⟩)) htt1
          · exact mem_union_left _ (mem_erase.mpr ⟨htt1, mem_filter.mpr ⟨htT, hzt⟩⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨htT, hzt⟩)
      have hcx : (((TSet L).filter fun t => x ∈ t).erase t1).card = 1 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨ht1T, hxt1⟩)]; exact by change deg (TSet L) x - 1 = 1; omega
      have hyt1 : y ∉ t1 := fun hyt1' => by
        have hsub3' : (TSet L).filter (fun t => ¬ t ⊆ Q) ⊆
            insert t1 (((TSet L).filter (fun t => x ∈ t)).erase t1 ∪ (((TSet L).filter fun t => y ∈ t).erase t1)) := fun t ht => by
          by_cases htt1 : t = t1; · exact mem_insert.mpr (Or.inl htt1)
          · have hm := hTU_sub ht
            rcases mem_insert.mp hm with h | hmu; · exact absurd h htt1
            · apply mem_insert_of_mem; rcases mem_union.mp hmu with hx' | hy'
              · exact mem_union_left _ hx'
              · exact mem_union_right _ (mem_erase.mpr ⟨htt1, hy'⟩)
        have hcy : (((TSet L).filter fun t => y ∈ t).erase t1).card = 1 := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨ht1T, hyt1'⟩)]; exact by change deg (TSet L) y - 1 = 1; omega
        have hle3 : ((TSet L).filter fun t => ¬ t ⊆ Q).card ≤ 3 :=
          (card_le_card hsub3').trans ((card_insert_le _ _).trans (by
            have := card_union_le (((TSet L).filter fun t => x ∈ t).erase t1) (((TSet L).filter fun t => y ∈ t).erase t1); omega))
        omega
      have hayG : ({a, y} : Block) ∈ G11 L v₀ := by
        by_contra hnay; obtain ⟨t, htT, hat, hyt⟩ := hnotP a ha11 y hy11 hay hnay
        exact hyt1 (mem_singleton.mp (hta_eq ▸ mem_filter.mpr ⟨htT, hat⟩) ▸ hyt)
      have hxyG : ({x, y} : Block) ∈ G11 L v₀ := by
        by_contra hnxy; obtain ⟨t, htT, hxt, hyt⟩ := hnotP x hx11 y hy11 hxy hnxy
        have htt1 : t ≠ t1 := fun h => hyt1 (h ▸ hyt)
        have htx_eq : ((TSet L).filter fun t => x ∈ t).erase t1 = {t} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨htt1, mem_filter.mpr ⟨htT, hxt⟩⟩)) (by rw [card_singleton]; exact hcx.le)).symm
        have hsub3 : (TSet L).filter (fun t => ¬ t ⊆ Q) ⊆ insert t1 ((TSet L).filter fun t => y ∈ t) := fun s hs => by
          rcases mem_insert.mp (hTU_sub hs) with rfl | hmu; · exact mem_insert_self _ _
          · rcases mem_union.mp hmu with hx' | hy'
            · rw [htx_eq, mem_singleton] at hx'; subst hx'; exact mem_insert_of_mem (mem_filter.mpr ⟨htT, hyt⟩)
            · exact mem_insert_of_mem hy'
        have hle3 : ((TSet L).filter fun t => ¬ t ⊆ Q).card ≤ 3 :=
          (card_le_card hsub3).trans ((card_insert_le _ _).trans (by
            have hdy2' : ((TSet L).filter fun t => y ∈ t).card = 2 := hdy2; omega))
        omega
      -- Hence |TQ| = 8 and m = 12! Let w be the 3rd point of t1 (w ∈ Q)!
      have hTU_le4 : ((TSet L).filter fun t => ¬ t ⊆ Q).card ≤ 4 :=
        (card_le_card hTU_sub).trans ((card_insert_le _ _).trans (by
          have := card_union_le (((TSet L).filter fun t => x ∈ t).erase t1) ((TSet L).filter fun t => y ∈ t)
          have hdy2' : ((TSet L).filter fun t => y ∈ t).card = 2 := hdy2; omega))
      have hTQ8 : ((TSet L).filter fun t => t ⊆ Q).card = 8 := by omega
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hax.symm, hxt1⟩), card_erase_of_mem hat1, triple_card_eq3 hmax ht1T] :
        ((t1.erase a).erase x).card = 1)
      have hwm : w ∈ (t1.erase a).erase x := hw_eq ▸ mem_singleton_self w
      have hwx : w ≠ x := (mem_erase.mp hwm).1
      have hwa : w ≠ a := (mem_erase.mp (mem_erase.mp hwm).2).1
      have hwt1 : w ∈ t1 := mem_of_mem_erase (mem_of_mem_erase hwm)
      have hwy : w ≠ y := fun h => hyt1 (h ▸ hwt1)
      have hwQ : w ∈ Q := mem_sdiff.mpr ⟨hT_sub_V11 t1 ht1T hwt1, by rw [hRaxy]; simp [hwa, hwx, hwy]⟩
      -- By eight_on_eight_four_classes, deg_TQ w = 3, so only 8 - 3 = 5 triples of TSet L lie inside Q.erase w!
      let TQ := (TSet L).filter fun t => t ⊆ Q
      have hdeg_TQ := (eight_on_eight_four_classes hTQ8 hQ8 (fun t ht => triple_card_eq3 hmax (mem_filter.mp ht).1)
        (fun t1' ht1' t2' ht2' => hlin t1' (mem_filter.mp (mem_filter.mp ht1').1).1 t2' (mem_filter.mp (mem_filter.mp ht2').1).1)
        (fun t ht => (mem_filter.mp ht).2)).1
      have hdeg_w3 : deg TQ w = 3 := hdeg_TQ w hwQ
      let Na := Q.erase w
      have hNa7 : Na.card = 7 := by rw [card_erase_of_mem hwQ, hQ8]
      have hNa_nb : Na ⊆ nb (G11 L v₀) a := fun z hz => by
        obtain ⟨hzw, hzQ⟩ := mem_erase.mp hz
        have hza : z ≠ a := fun h => (mem_sdiff.mp hzQ).2 (h ▸ haR)
        refine mem_nb.mpr (mem_filter.mpr ⟨pair_mem_of_not_in_triple hsize hlin hcov hza.symm fun t ht hsub => ?_,
          by simp [(mem_erase.mp ha11).1.symm, (mem_erase.mp (mem_sdiff.mp hzQ).1).1.symm]⟩)
        have hat : a ∈ t := hsub (mem_insert_self _ _)
        have hzt : z ∈ t := hsub (mem_insert_of_mem (mem_singleton_self _))
        have htt1 : t = t1 := mem_singleton.mp (hta_eq ▸ mem_filter.mpr ⟨ht, hat⟩)
        have hzx : z ≠ x := fun h => (mem_sdiff.mp hzQ).2 (h ▸ hxR)
        have hzm : z ∈ (t1.erase a).erase x := mem_erase.mpr ⟨hzx, mem_erase.mpr ⟨hza, htt1 ▸ hzt⟩⟩
        exact hzw (mem_singleton.mp (hw_eq ▸ hzm))
      have hT_in_Na_le5 : ((TSet L).filter fun t => t ⊆ Na).card ≤ 5 := by
        have hsub : (TSet L).filter (fun t => t ⊆ Na) ⊆ TQ.filter (fun t => w ∉ t) := fun t ht => by
          obtain ⟨htT, htNa⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨htT, htNa.trans (erase_subset _ _)⟩, fun hw => (mem_erase.mp (htNa hw)).1 rfl⟩
        have hsp := card_filter_add_card_filter_not (s := TQ) (p := fun t => w ∈ t)
        rw [show (TQ.filter fun t => w ∈ t).card = 3 from hdeg_w3, show TQ.card = 8 from hTQ8] at hsp
        have hle5 : (TQ.filter fun t => w ∉ t).card ≤ 5 := by omega
        exact (card_le_card hsub).trans hle5
      -- Now pick 7-star covering R, put {x, y} in c_xy ∈ Hx ∩ Hy, {a, y} in c_ay ∈ (Ha ∩ Hy).erase c_xy,
      -- and 2 edges for a in Da = Ha.erase c_ay into Na (size 7) via defect_hall!
      obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
      obtain ⟨ca, _, hca⟩ := mem_image.mp (hf_R haR)
      obtain ⟨cx, _, hcx'⟩ := mem_image.mp (hf_R hxR)
      obtain ⟨cy, _, hcy⟩ := mem_image.mp (hf_R hyR)
      let Ha := univ.filter fun i : Fin 7 => a ∉ S i ∧ i ≠ ca
      let Hx := univ.filter fun i : Fin 7 => x ∉ S i ∧ i ≠ cx
      let Hy := univ.filter fun i : Fin 7 => y ∉ S i ∧ i ≠ cy
      have hHa5 : Ha.card = 5 := by rw [hH_card f a ca hca (hca ▸ hf_S ca), hda1]
      have hHx4 : Hx.card = 4 := by rw [hH_card f x cx hcx' (hcx' ▸ hf_S cx), hdx2]
      have hHy4 : Hy.card = 4 := by rw [hH_card f y cy hcy (hcy ▸ hf_S cy), hdy2]
      obtain ⟨cxy, hcxy⟩ := card_pos.mp (by
        have := card_union_add_card_inter Hx Hy; have hu : (Hx ∪ Hy).card ≤ 7 := (card_le_univ _).trans (by simp); omega : 0 < (Hx ∩ Hy).card)
      have hHay_ge2 : 2 ≤ (Ha ∩ Hy).card := by
        have := card_union_add_card_inter Ha Hy; have hu : (Ha ∪ Hy).card ≤ 7 := (card_le_univ _).trans (by simp); omega
      obtain ⟨cay, hcay_er⟩ := card_pos.mp (show 0 < ((Ha ∩ Hy).erase cxy).card by
        by_cases h : cxy ∈ Ha ∩ Hy; · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega)
      obtain ⟨hcay_ne, hcay⟩ := mem_erase.mp hcay_er
      let Da := Ha.erase cay
      have hDa4 : Da.card = 4 := by rw [card_erase_of_mem (mem_inter.mp hcay).1, hHa5]
      let Av : Fin 7 → Block := fun i => (Na \ S i).erase (f i)
      obtain ⟨J, hJD, hJ2, g, hg_inj, hg⟩ := defect_hall_exact Da Av 2 (by
        intro J hJD
        by_cases hJ2 : J.card ≤ 2; · omega
        by_cases hJ3 : J.card = 3
        · by_contra hlt; push Not at hlt
          have h0 : J.biUnion Av = ∅ := card_eq_zero.mp (by omega)
          -- Every i ∈ J has Av i = ∅ => Na.erase (f i) ⊆ S i => |Na ∩ S i| ≥ 6 => color i has 2 triples inside Na!
          have h2in : ∀ i ∈ J, ((TSet L).attach.filter fun A => c A = i ∧ A.1 ⊆ Na).card = 2 := fun i hi => by
            have hsub : Na.erase (f i) ⊆ Na ∩ S i := fun z hz => by
              obtain ⟨hzf, hzN⟩ := mem_erase.mp hz; refine mem_inter.mpr ⟨hzN, ?_⟩
              by_contra hns; exact notMem_empty z (h0 ▸ mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨hzf, mem_sdiff.mpr ⟨hzN, hns⟩⟩⟩)
            have h6 : 6 ≤ (Na ∩ S i).card := by
              have : 6 ≤ (Na.erase (f i)).card := by
                by_cases hfi : f i ∈ Na; · rw [card_erase_of_mem hfi, hNa7]
                · rw [erase_eq_of_notMem hfi, hNa7]; decide
              exact this.trans (card_le_card hsub)
            let Ci := (TSet L).attach.filter fun A => c A = i
            have hsum6 : 6 ≤ ∑ A ∈ Ci, (A.1 ∩ Na).card := by
              have hs : Na ∩ S i ⊆ Ci.biUnion fun A => A.1 ∩ Na := fun z hz => by
                obtain ⟨hzN, hzS⟩ := mem_inter.mp hz; obtain ⟨A, hA, hzA⟩ := mem_biUnion.mp hzS
                exact mem_biUnion.mpr ⟨A, hA, mem_inter.mpr ⟨hzA, hzN⟩⟩
              exact h6.trans ((card_le_card hs).trans card_biUnion_le)
            have hle3 : ∀ A ∈ Ci, (A.1 ∩ Na).card ≤ 3 := fun A _ =>
              (card_le_card inter_subset_left).trans (triple_card_eq3 hmax A.2).le
            have hCi2 : Ci.card = 2 := by
              have h2 : Ci.card ≤ 2 := hc_pair i
              by_contra hne2
              have h1 : Ci.card ≤ 1 := by omega
              have := (sum_le_sum hle3).trans (by rw [sum_const, smul_eq_mul]; omega : ∑ _A ∈ Ci, 3 ≤ 3); omega
            have hall3 : ∀ A ∈ Ci, A.1 ⊆ Na := fun A hA => by
              have hA3 : (A.1 ∩ Na).card = 3 := by
                by_contra hne3
                have hlt3 : (A.1 ∩ Na).card ≤ 2 := by have := hle3 A hA; omega
                have hsp := add_sum_erase Ci (fun B => (B.1 ∩ Na).card) hA
                have hrest : ∑ B ∈ Ci.erase A, (B.1 ∩ Na).card ≤ 3 := by
                  calc _ ≤ ∑ _B ∈ Ci.erase A, 3 := sum_le_sum fun B hB => hle3 B (mem_of_mem_erase hB)
                    _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hA, hCi2]
                omega
              have heq := eq_of_subset_of_card_le inter_subset_left (by rw [triple_card_eq3 hmax A.2, hA3])
              exact heq.symm ▸ inter_subset_right
            have hfeq : (TSet L).attach.filter (fun A => c A = i ∧ A.1 ⊆ Na) = Ci := by
              ext A; simp only [Ci, mem_filter, mem_attach, true_and]
              exact ⟨fun h => h.1, fun h => ⟨h, hall3 A (mem_filter.mpr ⟨mem_attach _ _, h⟩)⟩⟩
            rw [hfeq, hCi2]
          have h6 : 6 ≤ ((TSet L).filter fun t => t ⊆ Na).card := by
            have hsub : (J.biUnion fun i => (TSet L).attach.filter fun A => c A = i ∧ A.1 ⊆ Na).image Subtype.val ⊆
                (TSet L).filter fun t => t ⊆ Na := fun t ht => by
              obtain ⟨A, hA, rfl⟩ := mem_image.mp ht; obtain ⟨i, _, hiA⟩ := mem_biUnion.mp hA
              exact mem_filter.mpr ⟨A.2, (mem_filter.mp hiA).2.2⟩
            have hc := card_le_card hsub
            rw [card_image_of_injective _ Subtype.val_injective,
              card_biUnion (fun i _ j _ hij => by
                rw [Function.onFun, disjoint_left]; intro A h1 h2
                exact hij ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))] at hc
            rw [sum_congr rfl h2in, sum_const, smul_eq_mul, hJ3] at hc; exact hc
          omega
        · have hJ4 : J.card = 4 := by have := card_le_card hJD; omega
          by_contra hlt; push Not at hlt
          let B := J.biUnion Av
          change B.card < J.card - 2 at hlt
          have hB_sub : B ⊆ Na := fun z hz => by obtain ⟨i, _, hzi⟩ := mem_biUnion.mp hz; exact (mem_sdiff.mp (mem_of_mem_erase hzi)).1
          let W := Na \ B
          have hW6 : 6 ≤ W.card := by rw [card_sdiff_of_subset hB_sub, hNa7]; omega
          obtain ⟨W6, hW6sub, hW6c⟩ := exists_subset_card_eq hW6
          have h4p : ∀ i ∈ J, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := fun i hi => by
            apply four_pairs_of_five_in_S hmax c hc_pair i W6
            have hsub : W6.erase (f i) ⊆ W6 ∩ S i := fun z hz => by
              obtain ⟨hzf, hzW⟩ := mem_erase.mp hz; refine mem_inter.mpr ⟨hzW, ?_⟩
              by_contra hns; exact (mem_sdiff.mp (hW6sub hzW)).2
                (mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨hzf, mem_sdiff.mpr ⟨(mem_sdiff.mp (hW6sub hzW)).1, hns⟩⟩⟩)
            have h5 : 5 ≤ (W6.erase (f i)).card := by
              by_cases hfi : f i ∈ W6; · rw [card_erase_of_mem hfi, hW6c]
              · rw [erase_eq_of_notMem hfi, hW6c]; decide
            exact h5.trans (card_le_card hsub)
          have h16 : 16 ≤ ∑ i ∈ J, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ W6).card).choose 2 := by
            calc 16 = ∑ _i ∈ J, 4 := by simp [hJ4]
              _ ≤ _ := sum_le_sum h4p
          have hle15 := sum_color_pairs_le hlin c J W6
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hW6c, hc6] at hle15; omega)
      have hgi_ok : ∀ i ∈ J, g i ∈ Na ∧ g i ∉ S i ∧ g i ≠ f i := fun i hi =>
        ⟨(mem_sdiff.mp (mem_of_mem_erase (hg i hi))).1, (mem_sdiff.mp (mem_of_mem_erase (hg i hi))).2, (mem_erase.mp (hg i hi)).1⟩
      have hNa_notR : ∀ z ∈ Na, z ≠ a ∧ z ≠ x ∧ z ≠ y := fun z hz => by
        have hnR := (mem_sdiff.mp (mem_of_mem_erase hz)).2; rw [hRaxy] at hnR
        simp only [mem_insert, mem_singleton, not_or] at hnR; exact ⟨hnR.1, hnR.2.1, hnR.2.2⟩
      let E0 : Assign := insert ({x, y}, cxy) (insert ({a, y}, cay) (J.image fun i => ({a, g i}, i)))
      have hcay_nJ : cay ∉ J := fun h => (mem_erase.mp (hJD h)).1 rfl
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rcases mem_insert.mp hp with rfl | hp1
        · refine ⟨(hP_of_G11 _ hxyG).1, (hP_of_G11 _ hxyG).2,
            havoid_of_notS x y cxy (mem_filter.mp (mem_inter.mp hcxy).1).2.1 (mem_filter.mp (mem_inter.mp hcxy).2).2.1, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_filter.mp (mem_inter.mp hcxy).1).2.2 (hf_inj (h.trans hcx'.symm)),
                fun h => (mem_filter.mp (mem_inter.mp hcxy).2).2.2 (hf_inj (h.trans hcy.symm))⟩⟩
        · rcases mem_insert.mp hp1 with rfl | hpJ
          · refine ⟨(hP_of_G11 _ hayG).1, (hP_of_G11 _ hayG).2,
              havoid_of_notS a y cay (mem_filter.mp (mem_inter.mp hcay).1).2.1 (mem_filter.mp (mem_inter.mp hcay).2).2.1, by
                simp only [mem_insert, mem_singleton, not_or]
                exact ⟨fun h => (mem_filter.mp (mem_inter.mp hcay).1).2.2 (hf_inj (h.trans hca.symm)),
                  fun h => (mem_filter.mp (mem_inter.mp hcay).2).2.2 (hf_inj (h.trans hcy.symm))⟩⟩
          · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
            obtain ⟨hgiN, hgiS, hgif⟩ := hgi_ok i hiJ
            refine ⟨(hP_of_G11 _ (mem_nb.mp (hNa_nb hgiN))).1, (hP_of_G11 _ (mem_nb.mp (hNa_nb hgiN))).2,
              havoid_of_notS a (g i) i (mem_filter.mp (mem_of_mem_erase (hJD hiJ))).2.1 hgiS, by
                simp only [mem_insert, mem_singleton, not_or]
                exact ⟨fun h => (mem_filter.mp (mem_of_mem_erase (hJD hiJ))).2.2 (hf_inj (h.trans hca.symm)), hgif.symm⟩⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hp1 <;> rcases mem_insert.mp hq with rfl | hq1
          · exact absurd rfl hpq
          · rcases mem_insert.mp hq1 with rfl | hqJ
            · exact ⟨pair_ne_of_disj_pt hax.symm hxy, fun h => absurd h.symm hcay_ne⟩
            · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
              have hgj := hNa_notR (g j) (hgi_ok j hjJ).1
              exact ⟨pair_ne_of_disj_pt hax.symm hgj.2.1.symm, fun _ =>
                disjoint_pair_of_ne hax.symm hgj.2.1.symm hay.symm hgj.2.2.symm⟩
          · rcases mem_insert.mp hp1 with rfl | hpJ
            · exact ⟨pair_ne_of_disj_pt hax hay, fun h => absurd h hcay_ne⟩
            · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
              have hgi := hNa_notR (g i) (hgi_ok i hiJ).1
              exact ⟨pair_ne_of_disj_pt hax hay, fun _ =>
                disjoint_pair_of_ne hax hay hgi.2.1 hgi.2.2⟩
          · rcases mem_insert.mp hp1 with rfl | hpJ <;> rcases mem_insert.mp hq1 with rfl | hqJ
            · exact absurd rfl hpq
            · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
              have hgj := hNa_notR (g j) (hgi_ok j hjJ).1
              exact ⟨pair_ne_of_left_eq hay.symm hgj.1 hgj.2.2.symm, fun h => (hcay_nJ ((show j = cay from h.symm) ▸ hjJ)).elim⟩
            · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ
              have hgi := hNa_notR (g i) (hgi_ok i hiJ).1
              exact ⟨pair_ne_of_left_eq hgi.1 hay.symm hgi.2.2, fun h => (hcay_nJ ((show i = cay from h) ▸ hiJ)).elim⟩
            · obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hpJ; obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hqJ
              have hij : i ≠ j := fun h => hpq (by subst h; rfl)
              have hgi := hNa_notR (g i) (hgi_ok i hiJ).1; have hgj := hNa_notR (g j) (hgi_ok j hjJ).1
              exact ⟨pair_ne_of_left_eq hgi.1 hgj.1 (fun h => hij (hg_inj hiJ hjJ h)), fun h => absurd h hij⟩)
        (fun z hz => by
          have hdt := deg_pair_add_two_triple hsize hlin hcov hmax z
          rw [hRaxy, mem_insert, mem_insert, mem_singleton] at hz; simp only [eq_comm (a := z)] at hz
          rcases hz with rfl | rfl | rfl
          · rw [if_pos (hf_R haR)]
            have hsub : insert (({a, y} : Block), cay) (J.image fun i => ({a, g i}, i)) ⊆ E0.filter fun p => a ∈ p.1 := fun p hp => by
              rcases mem_insert.mp hp with rfl | hpJ
              · exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), by simp⟩
              · obtain ⟨i, _, rfl⟩ := mem_image.mp hpJ
                exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hpJ), by simp⟩
            have hnot : (({a, y} : Block), cay) ∉ J.image fun i => ({a, g i}, i) := fun h => by
              obtain ⟨i, hiJ, heq⟩ := mem_image.mp h; have hi : i = cay := congrArg Prod.snd heq; exact hcay_nJ (hi ▸ hiJ)
            have hinjJ : Set.InjOn (fun i => (({a, g i} : Block), i)) J := fun _ _ _ _ h => congrArg Prod.snd h
            have hJ2' : J.card = 2 := by rw [hJ2, hDa4]
            have hc3 := card_le_card hsub; rw [card_insert_of_notMem hnot, card_image_of_injOn hinjJ, hJ2'] at hc3
            have hc3' : 3 ≤ (E0.filter fun p => a ∈ p.1).card := by convert hc3
            omega
          · rw [if_pos (hf_R hxR)]
            have hc1 : 1 ≤ (E0.filter fun p => x ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
          · rw [if_pos (hf_R hyR)]
            have hc1 : 1 ≤ (E0.filter fun p => y ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega)
        hR1_le1 (fun h => by omega)
    by_cases habG : ({a, b} : Block) ∈ G11 L v₀
    · by_cases hadG : ({a, d} : Block) ∈ G11 L v₀
      · -- Case A: BOTH {a, b} and {a, d} ∈ G11!
        obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
        obtain ⟨ca, _, hca⟩ := mem_image.mp (hf_R haR)
        obtain ⟨cb, _, hcb⟩ := mem_image.mp (hf_R hbR)
        obtain ⟨cd, _, hcd⟩ := mem_image.mp (hf_R hdR)
        let Ha := univ.filter fun i : Fin 7 => a ∉ S i ∧ i ≠ ca
        let Hb := univ.filter fun i : Fin 7 => b ∉ S i ∧ i ≠ cb
        let Hd := univ.filter fun i : Fin 7 => d ∉ S i ∧ i ≠ cd
        have hHa5 : Ha.card = 5 := by rw [hH_card f a ca hca (hca ▸ hf_S ca), hda1]
        have hHb4 : Hb.card = 4 := by rw [hH_card f b cb hcb (hcb ▸ hf_S cb), hdb2]
        have hHd4 : Hd.card = 4 := by rw [hH_card f d cd hcd (hcd ▸ hf_S cd), hdd2]
        have hHab2 : 2 ≤ (Ha ∩ Hb).card := by
          have := card_union_add_card_inter Ha Hb; have hu : (Ha ∪ Hb).card ≤ 7 := (card_le_univ _).trans (by simp); omega
        have hHad2 : 2 ≤ (Ha ∩ Hd).card := by
          have := card_union_add_card_inter Ha Hd; have hu : (Ha ∪ Hd).card ≤ 7 := (card_le_univ _).trans (by simp); omega
        let Na := ((nb (G11 L v₀) a).erase b).erase d
        have hNa6 : Na.card = 6 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hbd.symm, mem_nb.mpr hadG⟩),
            card_erase_of_mem (mem_nb.mpr habG), nb_card hG11_2]
          have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp ha11).1; omega
        let Av : Fin 7 → Block := fun i => (Na \ S i).erase (f i)
        let Bad := Ha.filter fun i => Av i = ∅
        have hBad_4p : ∀ i ∈ Bad, 4 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ Na).card).choose 2 := fun i hi => by
          apply four_pairs_of_five_in_S hmax c hc_pair i Na
          have hsub : Na.erase (f i) ⊆ Na ∩ S i := fun y hy => by
            obtain ⟨hyf, hyN⟩ := mem_erase.mp hy; refine mem_inter.mpr ⟨hyN, ?_⟩
            by_contra hns; exact notMem_empty y ((mem_filter.mp hi).2 ▸ mem_erase.mpr ⟨hyf, mem_sdiff.mpr ⟨hyN, hns⟩⟩)
          have h5 : 5 ≤ (Na.erase (f i)).card := by
            by_cases hfi : f i ∈ Na; · rw [card_erase_of_mem hfi, hNa6]
            · rw [erase_eq_of_notMem hfi, hNa6]; decide
          exact h5.trans (card_le_card hsub)
        have hBad_le3 : Bad.card ≤ 3 := by
          by_contra! h4
          have h16 : 16 ≤ ∑ i ∈ Bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ Na).card).choose 2 := by
            calc 16 ≤ Bad.card * 4 := by omega
              _ = ∑ _i ∈ Bad, 4 := by simp
              _ ≤ _ := sum_le_sum hBad_4p
          have hle15 := sum_color_pairs_le hlin c Bad Na
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hNa6, hc6] at hle15; omega
        -- Pick c_ab ∈ Ha ∩ Hb preferring Bad, c_ad ∈ (Ha ∩ Hd).erase c_ab preferring Bad
        obtain ⟨cab, hcab_mem, hcab_pref⟩ : ∃ cab ∈ Ha ∩ Hb, ((Ha ∩ Hb) ∩ Bad).Nonempty → cab ∈ Bad := by
          by_cases h : ((Ha ∩ Hb) ∩ Bad).Nonempty
          · obtain ⟨x, hx⟩ := h; exact ⟨x, (mem_inter.mp hx).1, fun _ => (mem_inter.mp hx).2⟩
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Ha ∩ Hb).card); exact ⟨x, hx, fun h' => absurd h' h⟩
        obtain ⟨cad, hcad_er, hcad_pref⟩ : ∃ cad ∈ (Ha ∩ Hd).erase cab, (((Ha ∩ Hd).erase cab) ∩ Bad).Nonempty → cad ∈ Bad := by
          by_cases h : (((Ha ∩ Hd).erase cab) ∩ Bad).Nonempty
          · obtain ⟨x, hx⟩ := h; exact ⟨x, (mem_inter.mp hx).1, fun _ => (mem_inter.mp hx).2⟩
          · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((Ha ∩ Hd).erase cab).card by
              by_cases hm : cab ∈ Ha ∩ Hd; · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega)
            exact ⟨x, hx, fun h' => absurd h' h⟩
        obtain ⟨hcad_ne, hcad_mem⟩ := mem_erase.mp hcad_er
        have hex_g0 : ∃ g0 ∈ (Ha.erase cab).erase cad, g0 ∉ Bad := by
          by_contra hnone; push Not at hnone
          have hsub : (Ha.erase cab).erase cad ⊆ Bad := fun i hi => hnone i hi
          have hc3 : ((Ha.erase cab).erase cad).card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hcad_ne, (mem_inter.mp hcad_mem).1⟩),
              card_erase_of_mem (mem_inter.mp hcab_mem).1, hHa5]
          have hBad3 : Bad.card = 3 := by have := card_le_card hsub; omega
          have hBad_eq : Bad = (Ha.erase cab).erase cad := (eq_of_subset_of_card_le hsub (by omega)).symm
          have hcab_nB : cab ∉ Bad := fun h => (mem_erase.mp (mem_of_mem_erase (hBad_eq ▸ h))).1 rfl
          have hcad_nB : cad ∉ Bad := fun h => (mem_erase.mp (hBad_eq ▸ h)).1 rfl
          -- Hence Bad is disjoint from Ha ∩ Hb AND from Ha ∩ Hd => Bad = univ \ Hb = univ \ Hd => cb, cd ∈ Bad!
          have hdisj_b : Disjoint Bad Hb := by
            rw [disjoint_left]; intro i hiB hiHb
            exact hcab_nB (hcab_pref ⟨i, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hiB).1, hiHb⟩, hiB⟩⟩)
          have hdisj_d : Disjoint Bad Hd := by
            rw [disjoint_left]; intro i hiB hiHd
            have hne : i ≠ cab := fun h => hcab_nB (h ▸ hiB)
            exact hcad_nB (hcad_pref ⟨i, mem_inter.mpr ⟨mem_erase.mpr ⟨hne, mem_inter.mpr ⟨(mem_filter.mp hiB).1, hiHd⟩⟩, hiB⟩⟩)
          have hBad_eq_nb : Bad = univ \ Hb := eq_of_subset_of_card_le
            (fun i hi => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdisj_b hi⟩)
            (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hHb4, hBad3])
          have hBad_eq_nd : Bad = univ \ Hd := eq_of_subset_of_card_le
            (fun i hi => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdisj_d hi⟩)
            (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hHd4, hBad3])
          have hcbB : cb ∈ Bad := hBad_eq_nb.symm ▸ mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.2 rfl⟩
          have hcdB : cd ∈ Bad := hBad_eq_nd.symm ▸ mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp h).2.2 rfl⟩
          have hcbd : cb ≠ cd := fun h => hbd (hcb.symm.trans (h ▸ hcd))
          have h6_of_notNa : ∀ i ∈ Bad, f i ∉ Na → 6 ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ Na).card).choose 2 :=
            fun i hi hnf => by
              apply six_pairs_of_six_in_S hmax c hc_pair i Na
              have hsub' : Na ⊆ Na ∩ S i := fun y hy => mem_inter.mpr ⟨hy, by
                by_contra hns; exact notMem_empty y ((mem_filter.mp hi).2 ▸ mem_erase.mpr ⟨fun h => hnf (h ▸ hy), mem_sdiff.mpr ⟨hy, hns⟩⟩)⟩
              exact hNa6 ▸ card_le_card hsub'
          have hcb6 := h6_of_notNa cb hcbB (fun h => (mem_erase.mp (mem_of_mem_erase h)).1 hcb)
          have hcd6 := h6_of_notNa cd hcdB (fun h => (mem_erase.mp h).1 hcd)
          obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hcbd.symm, hcdB⟩), card_erase_of_mem hcbB, hBad3] :
            ((Bad.erase cb).erase cd).card = 1)
          have hc3m : c3 ∈ (Bad.erase cb).erase cd := hc3_eq ▸ mem_singleton_self c3
          have hc34 := hBad_4p c3 (mem_of_mem_erase (mem_of_mem_erase hc3m))
          have hsum16 : 16 ≤ ∑ i ∈ Bad, ∑ A ∈ (TSet L).attach.filter fun A => c A = i, ((A.1 ∩ Na).card).choose 2 := by
            rw [← add_sum_erase Bad _ hcbB, ← add_sum_erase (Bad.erase cb) _ (mem_erase.mpr ⟨hcbd.symm, hcdB⟩), hc3_eq, sum_singleton]; omega
          have hle15 := sum_color_pairs_le hlin c Bad Na
          have hc6 : (6 : ℕ).choose 2 = 15 := by decide
          rw [hNa6, hc6] at hle15; omega
        obtain ⟨g0, hg0_er, hg0_nB⟩ := hex_g0
        obtain ⟨hg0_ne_d, hg0_er1⟩ := mem_erase.mp hg0_er
        obtain ⟨hg0_ne_b, hg0_Ha⟩ := mem_erase.mp hg0_er1
        obtain ⟨w, hwAv⟩ := nonempty_iff_ne_empty.mpr (fun he => hg0_nB (mem_filter.mpr ⟨hg0_Ha, he⟩))
        obtain ⟨hwf, hwNs⟩ := mem_erase.mp hwAv
        obtain ⟨hwNa, hwS⟩ := mem_sdiff.mp hwNs
        have hwd : w ≠ d := (mem_erase.mp hwNa).1
        have hwb : w ≠ b := (mem_erase.mp (mem_of_mem_erase hwNa)).1
        have hwa : w ≠ a := fun h => nb_G11_not_self (h ▸ mem_of_mem_erase (mem_of_mem_erase hwNa))
        let E0 : Assign := {({a, b}, cab), ({a, d}, cad), ({a, w}, g0)}
        exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
          rcases mem_insert.mp hp with rfl | hp1
          · refine ⟨(hP_of_G11 _ habG).1, (hP_of_G11 _ habG).2,
              havoid_of_notS a b cab (mem_filter.mp (mem_inter.mp hcab_mem).1).2.1 (mem_filter.mp (mem_inter.mp hcab_mem).2).2.1, by
                simp only [mem_insert, mem_singleton, not_or]
                exact ⟨fun h => (mem_filter.mp (mem_inter.mp hcab_mem).1).2.2 (hf_inj (h.trans hca.symm)),
                  fun h => (mem_filter.mp (mem_inter.mp hcab_mem).2).2.2 (hf_inj (h.trans hcb.symm))⟩⟩
          · rcases mem_insert.mp hp1 with rfl | hp2
            · refine ⟨(hP_of_G11 _ hadG).1, (hP_of_G11 _ hadG).2,
                havoid_of_notS a d cad (mem_filter.mp (mem_inter.mp hcad_mem).1).2.1 (mem_filter.mp (mem_inter.mp hcad_mem).2).2.1, by
                  simp only [mem_insert, mem_singleton, not_or]
                  exact ⟨fun h => (mem_filter.mp (mem_inter.mp hcad_mem).1).2.2 (hf_inj (h.trans hca.symm)),
                    fun h => (mem_filter.mp (mem_inter.mp hcad_mem).2).2.2 (hf_inj (h.trans hcd.symm))⟩⟩
            · rw [mem_singleton.mp hp2]
              have hwG : ({a, w} : Block) ∈ G11 L v₀ := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hwNa))
              refine ⟨(hP_of_G11 _ hwG).1, (hP_of_G11 _ hwG).2,
                havoid_of_notS a w g0 (mem_filter.mp hg0_Ha).2.1 hwS, by
                  simp only [mem_insert, mem_singleton, not_or]
                  exact ⟨fun h => (mem_filter.mp hg0_Ha).2.2 (hf_inj (h.trans hca.symm)), hwf.symm⟩⟩)
          (fun p hp q hq hpq => by
            simp only [E0, mem_insert, mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · exact absurd rfl hpq
            · exact ⟨pair_ne_of_left_eq hab.symm had.symm hbd, fun h => absurd h.symm hcad_ne⟩
            · exact ⟨pair_ne_of_left_eq hab.symm hwa hwb.symm, fun h => absurd h.symm hg0_ne_b⟩
            · exact ⟨pair_ne_of_left_eq had.symm hab.symm hbd.symm, fun h => absurd h hcad_ne⟩
            · exact absurd rfl hpq
            · exact ⟨pair_ne_of_left_eq had.symm hwa hwd.symm, fun h => absurd h.symm hg0_ne_d⟩
            · exact ⟨pair_ne_of_left_eq hwa hab.symm hwb, fun h => absurd h hg0_ne_b⟩
            · exact ⟨pair_ne_of_left_eq hwa had.symm hwd, fun h => absurd h hg0_ne_d⟩
            · exact absurd rfl hpq)
          (fun x hx => by
            have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x
            rw [hRabd, mem_insert, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
            rcases hx with rfl | rfl | rfl
            · rw [if_pos (hf_R haR)]
              have hfeq : E0.filter (fun p => a ∈ p.1) = E0 := filter_true_of_mem fun p hp => by
                simp only [E0, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> simp
              have hc3 : E0.card = 3 := by
                rw [card_insert_of_notMem (by simp [hcad_ne.symm, hg0_ne_b.symm]),
                  card_insert_of_notMem (by simp [hg0_ne_d.symm]), card_singleton]
              rw [hfeq, hc3]; omega
            · rw [if_pos (hf_R hbR)]
              have hc1 : 1 ≤ (E0.filter fun p => b ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
            · rw [if_pos (hf_R hdR)]
              have hc1 : 1 ≤ (E0.filter fun p => d ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), by simp⟩⟩; omega)
          hR1_le1 (fun h => by omega)
      · exact hsolve_122_nonadj d b (by rw [hRabd]; ext z; simp; tauto) had hab hbd.symm hd11 hb11 hdd2 hdb2 hadG
    · exact hsolve_122_nonadj b d hRabd hab had hbd hb11 hd11 hdb2 hdd2 habG
  -- Split R.card = 3 on whether R₁ is nonempty!
  by_cases hR1_0 : R₁ = ∅
  · -- R = (2, 2, 2)!
    have hall2 : ∀ u ∈ R, deg (TSet L) u = 2 := fun u hu => by
      have h1 := hsupp11 u (hR_sub hu); have h2 := hRd2 u hu
      have hne1 : deg (TSet L) u ≠ 1 := fun h => notMem_empty u (hR1_0 ▸ mem_filter.mpr ⟨hR_sub hu, h⟩)
      omega
    have hd1 := hall2 u₁ hu1R; have hd2 := hall2 u₂ hu2R; have hd3 := hall2 u₃ hu3R
    -- Helper for ≥ 2 edges in G11[R]: {a, b}, {b, d} ∈ G11!
    have hsolve_222_P3 : ∀ (a b d : Point), R = {a, b, d} → a ≠ b → a ≠ d → b ≠ d →
        a ∈ V11 v₀ → b ∈ V11 v₀ → d ∈ V11 v₀ →
        ({a, b} : Block) ∈ G11 L v₀ → ({b, d} : Block) ∈ G11 L v₀ → Colorable L := by
      intro a b d hRabd hab had hbd ha11 hb11 hd11 habG hbdG
      have haR : a ∈ R := hRabd ▸ mem_insert_self _ _
      have hbR : b ∈ R := hRabd ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hdR : d ∈ R := hRabd ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      let Ga := univ.filter fun i : Fin 7 => a ∉ S i
      let Gb := univ.filter fun i : Fin 7 => b ∉ S i
      let Gd := univ.filter fun i : Fin 7 => d ∉ S i
      have hGa5 : Ga.card = 5 := by rw [hG_card a, hall2 a haR]
      have hGb5 : Gb.card = 5 := by rw [hG_card b, hall2 b hbR]
      have hGd5 : Gd.card = 5 := by rw [hG_card d, hall2 d hdR]
      have hGab3 : 3 ≤ (Ga ∩ Gb).card := by
        have := card_union_add_card_inter Ga Gb; have hu : (Ga ∪ Gb).card ≤ 7 := (card_le_univ _).trans (by simp); omega
      have hGbd3 : 3 ≤ (Gb ∩ Gd).card := by
        have := card_union_add_card_inter Gb Gd; have hu : (Gb ∪ Gd).card ≤ 7 := (card_le_univ _).trans (by simp); omega
      obtain ⟨ca, hca⟩ := card_pos.mp (by omega : 0 < (Ga ∩ Gb).card)
      obtain ⟨cb, hcb_er⟩ := card_pos.mp (show 0 < ((Gb ∩ Gd).erase ca).card by
        by_cases h : ca ∈ Gb ∩ Gd; · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega)
      obtain ⟨hcb_ne_ca, hcb⟩ := mem_erase.mp hcb_er
      obtain ⟨c2, hc2_er⟩ := card_pos.mp (show 0 < ((Gb.erase ca).erase cb).card by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hcb_ne_ca, (mem_inter.mp hcb).1⟩),
          card_erase_of_mem (mem_inter.mp hca).2, hGb5]; decide)
      obtain ⟨hc2_ne_cb, hc2_er1⟩ := mem_erase.mp hc2_er
      obtain ⟨hc2_ne_ca, hc2_Gb⟩ := mem_erase.mp hc2_er1
      obtain ⟨c1, hc1_er⟩ := card_pos.mp (show 0 < (Ga \ {ca, cb, c2}).card by
        have := card_sdiff_add_card_inter Ga {ca, cb, c2}
        have hle : (Ga ∩ {ca, cb, c2}).card ≤ 3 := (card_le_card inter_subset_right).trans
          ((card_insert_le _ _).trans (by have := card_insert_le cb {c2}; simp at this ⊢; omega))
        omega)
      obtain ⟨hc1_Ga, hc1_not⟩ := mem_sdiff.mp hc1_er
      simp only [mem_insert, mem_singleton, not_or] at hc1_not
      obtain ⟨c3, hc3_er⟩ := card_pos.mp (show 0 < (Gd \ {ca, cb, c1, c2}).card by
        have := card_sdiff_add_card_inter Gd {ca, cb, c1, c2}
        have hle : (Gd ∩ {ca, cb, c1, c2}).card ≤ 4 := (card_le_card inter_subset_right).trans
          ((card_insert_le _ _).trans (by
            have h1 := card_insert_le cb {c1, c2}; have h2 := card_insert_le c1 {c2}; simp at h1 h2 ⊢; omega))
        omega)
      obtain ⟨hc3_Gd, hc3_not⟩ := mem_sdiff.mp hc3_er
      simp only [mem_insert, mem_singleton, not_or] at hc3_not
      obtain ⟨f, hf_inj, hf_V, hf_S, hf1, hf2, hf3⟩ :=
        pick_cone_extend_4 hlin hmax c hc_pair ha11 hb11 hd11 hab had hbd c1 c2 c3
          hc1_not.2.2 (Ne.symm hc3_not.2.2.1) (Ne.symm hc3_not.2.2.2)
          (mem_filter.mp hc1_Ga).2 (mem_filter.mp hc2_Gb).2 (mem_filter.mp hc3_Gd).2
      let E0 : Assign := {({a, b}, ca), ({b, d}, cb)}
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rcases mem_insert.mp hp with rfl | hp2
        · refine ⟨(hP_of_G11 _ habG).1, (hP_of_G11 _ habG).2,
            havoid_of_notS a b ca (mem_filter.mp (mem_inter.mp hca).1).2 (mem_filter.mp (mem_inter.mp hca).2).2, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hc1_not.1 (hf_inj (h.trans hf1.symm)).symm, fun h => hc2_ne_ca (hf_inj (h.trans hf2.symm)).symm⟩⟩
        · rw [mem_singleton.mp hp2]
          refine ⟨(hP_of_G11 _ hbdG).1, (hP_of_G11 _ hbdG).2,
            havoid_of_notS b d cb (mem_filter.mp (mem_inter.mp hcb).1).2 (mem_filter.mp (mem_inter.mp hcb).2).2, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hc2_ne_cb (hf_inj (h.trans hf2.symm)).symm, fun h => hc3_not.2.1 (hf_inj (h.trans hf3.symm)).symm⟩⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hp2 <;> rcases mem_insert.mp hq with rfl | hq2
          · exact absurd rfl hpq
          · rw [mem_singleton.mp hq2]; exact ⟨pair_ne_of_disj_pt hab had, fun h => absurd h.symm hcb_ne_ca⟩
          · rw [mem_singleton.mp hp2]; exact ⟨Ne.symm (pair_ne_of_disj_pt hab had), fun h => absurd h hcb_ne_ca⟩
          · exact absurd ((mem_singleton.mp hp2).trans (mem_singleton.mp hq2).symm) hpq)
        (fun x hx => by
          have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x
          have hx2 := hall2 x hx
          rw [hRabd, mem_insert, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
          rcases hx with rfl | rfl | rfl
          · rw [if_pos (mem_image.mpr ⟨c1, mem_univ _, hf1⟩)]
            have hc1' : 1 ≤ (E0.filter fun p => a ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
          · rw [if_pos (mem_image.mpr ⟨c2, mem_univ _, hf2⟩)]
            have hc1' : 1 ≤ (E0.filter fun p => b ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
          · rw [if_pos (mem_image.mpr ⟨c3, mem_univ _, hf3⟩)]
            have hc1' : 1 ≤ (E0.filter fun p => d ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), by simp⟩⟩; omega)
        hR1_le1 (fun h => by omega)
    -- Helper for 1 edge in G11[R]: {a, b} ∈ G11, d isolated from {a, b}!
    have hsolve_222_K2K1 : ∀ (a b d : Point), R = {a, b, d} → a ≠ b → a ≠ d → b ≠ d →
        a ∈ V11 v₀ → b ∈ V11 v₀ → d ∈ V11 v₀ →
        ({a, b} : Block) ∈ G11 L v₀ → ({a, d} : Block) ∉ G11 L v₀ → ({b, d} : Block) ∉ G11 L v₀ → Colorable L := by
      intro a b d hRabd hab had hbd ha11 hb11 hd11 habG hnad hnbd
      have haR : a ∈ R := hRabd ▸ mem_insert_self _ _
      have hbR : b ∈ R := hRabd ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hdR : d ∈ R := hRabd ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
      obtain ⟨ca, _, hca⟩ := mem_image.mp (hf_R haR)
      obtain ⟨cb, _, hcb⟩ := mem_image.mp (hf_R hbR)
      obtain ⟨cd, _, hcd⟩ := mem_image.mp (hf_R hdR)
      let Ha := univ.filter fun i : Fin 7 => a ∉ S i ∧ i ≠ ca
      let Hb := univ.filter fun i : Fin 7 => b ∉ S i ∧ i ≠ cb
      let Hd := univ.filter fun i : Fin 7 => d ∉ S i ∧ i ≠ cd
      have hHa4 : Ha.card = 4 := by rw [hH_card f a ca hca (hca ▸ hf_S ca), hall2 a haR]
      have hHb4 : Hb.card = 4 := by rw [hH_card f b cb hcb (hcb ▸ hf_S cb), hall2 b hbR]
      have hHd4 : Hd.card = 4 := by rw [hH_card f d cd hcd (hcd ▸ hf_S cd), hall2 d hdR]
      obtain ⟨c0, hc0⟩ := card_pos.mp (by
        have := card_union_add_card_inter Ha Hb; have hu : (Ha ∪ Hb).card ≤ 7 := (card_le_univ _).trans (by simp); omega : 0 < (Ha ∩ Hb).card)
      have hNd6 : (nb (G11 L v₀) d).card = 6 := by
        rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp hd11).1; have := hall2 d hdR; omega
      obtain ⟨id0, hid0, w, hwNd, hwS, hwf⟩ := pick_one_edge hlin hmax c hc_pair f Hd (by omega) (nb (G11 L v₀) d) (by omega)
      have hwa : w ≠ a := fun h => hnad (pair_comm' d a ▸ mem_nb.mp (h ▸ hwNd))
      have hwb : w ≠ b := fun h => hnbd (pair_comm' d b ▸ mem_nb.mp (h ▸ hwNd))
      let E0 : Assign := {({a, b}, c0), ({d, w}, id0)}
      exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
        rcases mem_insert.mp hp with rfl | hp2
        · refine ⟨(hP_of_G11 _ habG).1, (hP_of_G11 _ habG).2,
            havoid_of_notS a b c0 (mem_filter.mp (mem_inter.mp hc0).1).2.1 (mem_filter.mp (mem_inter.mp hc0).2).2.1, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc0).1).2.2 (hf_inj (h.trans hca.symm)),
                fun h => (mem_filter.mp (mem_inter.mp hc0).2).2.2 (hf_inj (h.trans hcb.symm))⟩⟩
        · rw [mem_singleton.mp hp2]
          refine ⟨(hP_of_G11 _ (mem_nb.mp hwNd)).1, (hP_of_G11 _ (mem_nb.mp hwNd)).2,
            havoid_of_notS d w id0 (mem_filter.mp hid0).2.1 hwS, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => (mem_filter.mp hid0).2.2 (hf_inj (h.trans hcd.symm)), hwf.symm⟩⟩)
        (fun p hp q hq hpq => by
          rcases mem_insert.mp hp with rfl | hp2 <;> rcases mem_insert.mp hq with rfl | hq2
          · exact absurd rfl hpq
          · rw [mem_singleton.mp hq2]
            exact ⟨pair_ne_of_disj_pt had hwa.symm, fun _ => disjoint_pair_of_ne had hwa.symm hbd hwb.symm⟩
          · rw [mem_singleton.mp hp2]
            exact ⟨pair_ne_of_disj_pt had.symm hbd.symm, fun _ => disjoint_pair_of_ne had.symm hbd.symm hwa hwb⟩
          · exact absurd ((mem_singleton.mp hp2).trans (mem_singleton.mp hq2).symm) hpq)
        (fun x hx => by
          have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x; have hx2 := hall2 x hx
          rw [hRabd, mem_insert, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
          rcases hx with rfl | rfl | rfl
          · rw [if_pos (hf_R haR)]; have hc1' : 1 ≤ (E0.filter fun p => a ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
          · rw [if_pos (hf_R hbR)]; have hc1' : 1 ≤ (E0.filter fun p => b ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
          · rw [if_pos (hf_R hdR)]; have hc1' : 1 ≤ (E0.filter fun p => d ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), by simp⟩⟩; omega)
        hR1_le1 (fun h => by omega)
    by_cases e12 : ({u₁, u₂} : Block) ∈ G11 L v₀ <;>
      by_cases e13 : ({u₁, u₃} : Block) ∈ G11 L v₀ <;>
      by_cases e23 : ({u₂, u₃} : Block) ∈ G11 L v₀
    · exact hsolve_222_P3 u₁ u₂ u₃ hReq hu12 hu13 hu23 (hR_sub hu1R) (hR_sub hu2R) (hR_sub hu3R) e12 e23
    · exact hsolve_222_P3 u₂ u₁ u₃ (by rw [hReq]; ext z; simp only [mem_insert, mem_singleton]; tauto) hu12.symm hu23 hu13 (hR_sub hu2R) (hR_sub hu1R) (hR_sub hu3R) (pair_comm' u₁ u₂ ▸ e12) e13
    · exact hsolve_222_P3 u₁ u₂ u₃ hReq hu12 hu13 hu23 (hR_sub hu1R) (hR_sub hu2R) (hR_sub hu3R) e12 e23
    · exact hsolve_222_K2K1 u₁ u₂ u₃ hReq hu12 hu13 hu23 (hR_sub hu1R) (hR_sub hu2R) (hR_sub hu3R) e12 e13 e23
    · exact hsolve_222_P3 u₁ u₃ u₂ (by rw [hReq]; ext z; simp only [mem_insert, mem_singleton]; tauto) hu13 hu12 hu23.symm (hR_sub hu1R) (hR_sub hu3R) (hR_sub hu2R) e13 (pair_comm' u₂ u₃ ▸ e23)
    · exact hsolve_222_K2K1 u₁ u₃ u₂ (by rw [hReq]; ext z; simp only [mem_insert, mem_singleton]; tauto) hu13 hu12 hu23.symm (hR_sub hu1R) (hR_sub hu3R) (hR_sub hu2R) e13 e12 (pair_comm' u₂ u₃ ▸ e23)
    · exact hsolve_222_K2K1 u₂ u₃ u₁ (by rw [hReq]; ext z; simp only [mem_insert, mem_singleton]; tauto) hu23 hu12.symm hu13.symm (hR_sub hu2R) (hR_sub hu3R) (hR_sub hu1R) e23 (pair_comm' u₁ u₂ ▸ e12) (pair_comm' u₁ u₃ ▸ e13)
    · -- I_3 => RigidCase Disjunct 1 => contradicts hnr!
      obtain ⟨hm12_eq, ht0, hTQ8⟩ := I3_of_deg2_gives_t0_and_TQ8 hsize hlin hcov hmax hv₀ hm12
        (hR_sub hu1R) (hR_sub hu2R) (hR_sub hu3R) hu12 hu13 hu23 hd1 hd2 hd3 e12 e13 e23
      exact absurd (Or.inl ⟨hm12_eq, u₁, u₂, u₃, hR_sub hu1R, hR_sub hu2R, hR_sub hu3R, hu12, hu13, hu23, hd1, hd2, hd3, ht0, hTQ8⟩) hnr
  · -- R₁.card = 1 => (1, 2, 2)!
    obtain ⟨a, haR1⟩ := nonempty_iff_ne_empty.mpr hR1_0
    have ha11 := (mem_filter.mp haR1).1; have hda1 := (mem_filter.mp haR1).2
    have haR : a ∈ R := mem_filter.mpr ⟨ha11, by omega⟩
    obtain ⟨b, d, hbd, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem haR, hRc] : (R.erase a).card = 2)
    have hb_er : b ∈ R.erase a := her ▸ mem_insert_self _ _
    have hd_er : d ∈ R.erase a := her ▸ mem_insert_of_mem (mem_singleton_self _)
    have hab : a ≠ b := (mem_erase.mp hb_er).1.symm; have had : a ≠ d := (mem_erase.mp hd_er).1.symm
    have hbR := mem_of_mem_erase hb_er; have hdR := mem_of_mem_erase hd_er
    have hR1_eq : R₁ = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr haR1) (by rw [card_singleton]; exact hR1_le1)).symm
    have hdb2 : deg (TSet L) b = 2 := by
      have := hsupp11 b (hR_sub hbR); have := hRd2 b hbR
      have hne1 : deg (TSet L) b ≠ 1 := fun h => hab (mem_singleton.mp (hR1_eq ▸ mem_filter.mpr ⟨hR_sub hbR, h⟩)).symm
      omega
    have hdd2 : deg (TSet L) d = 2 := by
      have := hsupp11 d (hR_sub hdR); have := hRd2 d hdR
      have hne1 : deg (TSet L) d ≠ 1 := fun h => had (mem_singleton.mp (hR1_eq ▸ mem_filter.mpr ⟨hR_sub hdR, h⟩)).symm
      omega
    have hRabd : R = {a, b, d} := by
      symm; exact eq_of_subset_of_card_le (insert_subset haR (insert_subset hbR (singleton_subset_iff.mpr hdR)))
        (by rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd, hRc])
    exact hsolve_122 a b d hRabd hab had hbd ha11 (hR_sub hbR) (hR_sub hdR) hda1 hdb2 hdd2

private lemma graph4_cases (p12 p13 p14 p23 p24 p34 : Prop) :
    (p12 ∧ p34) ∨ (p13 ∧ p24) ∨ (p14 ∧ p23) ∨
    (p12 ∧ p13 ∧ p23 ∧ ¬p14 ∧ ¬p24 ∧ ¬p34) ∨
    (p12 ∧ p14 ∧ p24 ∧ ¬p13 ∧ ¬p23 ∧ ¬p34) ∨
    (p13 ∧ p14 ∧ p34 ∧ ¬p12 ∧ ¬p23 ∧ ¬p24) ∨
    (p23 ∧ p24 ∧ p34 ∧ ¬p12 ∧ ¬p13 ∧ ¬p14) ∨
    (¬p12 ∧ ¬p13 ∧ ¬p23) ∨ (¬p12 ∧ ¬p14 ∧ ¬p24) ∨
    (¬p13 ∧ ¬p14 ∧ ¬p34) ∨ (¬p23 ∧ ¬p24 ∧ ¬p34) := by
  by_cases h12 : p12 <;> by_cases h13 : p13 <;> by_cases h14 : p14 <;>
    by_cases h23 : p23 <;> by_cases h24 : p24 <;> by_cases h34 : p34 <;>
    simp_all

set_option maxHeartbeats 600000 in
private theorem solve_R4_2match {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 4)
    (a b d w : Point)
    (hRabdw : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2) = {a, b, d, w})
    (hab : a ≠ b) (had : a ≠ d) (haw : a ≠ w) (hbd : b ≠ d) (hbw : b ≠ w) (hdw : d ≠ w)
    (habG : ({a, b} : Block) ∈ G11 L v₀) (hdwG : ({d, w} : Block) ∈ G11 L v₀) :
    Colorable L := by
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 4 at hRc
  obtain ⟨hR1e, hm12_eq⟩ := hR4_imp hRc
  have hR1_0 : R₁.card ≤ 1 := by rw [hR1e, card_empty]; decide
  have hall2 : ∀ u ∈ R, deg (TSet L) u = 2 := fun u hu => by
    have h1 := hsupp11 u (hR_sub hu); have h2 := hRd2 u hu
    have hne1 : deg (TSet L) u ≠ 1 := fun h => notMem_empty u (hR1e ▸ mem_filter.mpr ⟨hR_sub hu, h⟩)
    omega
  change R = {a, b, d, w} at hRabdw
  -- Handshake helper: if ((PSet L \ edgesA M0).filter (· ⊆ R)).card ≤ 3, then ∃ x ∈ R, deg ≤ 1!
  have hex_deg_le1 : ∀ (M0 : Assign), ((PSet L \ edgesA M0).filter fun e => e ⊆ R).card ≤ 3 →
      ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1 := by
    intro M0 hle3
    by_contra hnone; push Not at hnone
    let ER := (PSet L \ edgesA M0).filter fun e => e ⊆ R
    have hER2 : ∀ e ∈ ER, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hsum_eq : ∑ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card = 2 * ER.card := by
      have h1 : ∀ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card = (ER.filter fun e => x ∈ e).card := fun x _ => by
        congr 1; ext e; simp only [ER, mem_filter]; tauto
      rw [sum_congr rfl h1]
      have h2 : ∑ x ∈ R, (ER.filter fun e => x ∈ e).card = ∑ e ∈ ER, e.card := by
        simp_rw [card_filter]; rw [sum_comm]
        refine sum_congr rfl fun e he => ?_
        rw [sum_ite_mem, inter_eq_right.mpr (mem_filter.mp he).2, card_eq_sum_ones]
      rw [h2, sum_congr rfl hER2, sum_const, smul_eq_mul, Nat.mul_comm]
    have hge8 : 8 ≤ ∑ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card := by
      calc 8 = ∑ _x ∈ R, 2 := by rw [sum_const, smul_eq_mul, hRc]
        _ ≤ _ := sum_le_sum fun x hx => hnone x hx
    change ER.card ≤ 3 at hle3; omega
  obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
  have haR : a ∈ R := hRabdw ▸ by simp
  have hbR : b ∈ R := hRabdw ▸ by simp
  have hdR : d ∈ R := hRabdw ▸ by simp
  have hwR : w ∈ R := hRabdw ▸ by simp
  obtain ⟨ca, _, hca⟩ := mem_image.mp (hf_R haR)
  obtain ⟨cb, _, hcb⟩ := mem_image.mp (hf_R hbR)
  obtain ⟨cd, _, hcd⟩ := mem_image.mp (hf_R hdR)
  obtain ⟨cw, _, hcw⟩ := mem_image.mp (hf_R hwR)
  let Ha := univ.filter fun i : Fin 7 => a ∉ S i ∧ i ≠ ca
  let Hb := univ.filter fun i : Fin 7 => b ∉ S i ∧ i ≠ cb
  let Hd := univ.filter fun i : Fin 7 => d ∉ S i ∧ i ≠ cd
  let Hw := univ.filter fun i : Fin 7 => w ∉ S i ∧ i ≠ cw
  have hHa4 : Ha.card = 4 := by rw [hH_card f a ca hca (hca ▸ hf_S ca), hall2 a haR]
  have hHb4 : Hb.card = 4 := by rw [hH_card f b cb hcb (hcb ▸ hf_S cb), hall2 b hbR]
  have hHd4 : Hd.card = 4 := by rw [hH_card f d cd hcd (hcd ▸ hf_S cd), hall2 d hdR]
  have hHw4 : Hw.card = 4 := by rw [hH_card f w cw hcw (hcw ▸ hf_S cw), hall2 w hwR]
  have hPR_le6 : ((PSet L).filter fun e => e ⊆ R).card ≤ 6 := by
    have hsub : (PSet L).filter (fun e => e ⊆ R) ⊆ R.powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩
    have := card_le_card hsub; rw [card_powersetCard, hRc] at this; exact this
  by_cases hK4 : ((PSet L).filter fun e => e ⊆ R).card = 6
  · -- K_4: all 4 cross-edges are in PSet L (hence G11)! Use pick_three_edges_K4!
    have hallP : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ({x, y} : Block) ∈ PSet L := fun x hx y hy hxy => by
      have hsub : (PSet L).filter (fun e => e ⊆ R) ⊆ R.powersetCard 2 := fun e he =>
        mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩
      have heq : (PSet L).filter (fun e => e ⊆ R) = R.powersetCard 2 :=
        eq_of_subset_of_card_le hsub (by rw [card_powersetCard, hRc, hK4]; decide)
      have hm : ({x, y} : Block) ∈ R.powersetCard 2 := mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy), card_pair hxy⟩
      exact (mem_filter.mp (heq.symm ▸ hm)).1
    obtain ⟨c12, c34, cab, ia, ib, hc12, hc34, hne1, hne2, hcab⟩ := pick_three_edges_K4 Ha Hb Hd Hw hHa4 hHb4 hHd4 hHw4
    let x0 : Point := if ia = 0 then a else b
    let y0 : Point := if ib = 0 then d else w
    have hx0R : x0 ∈ R := by dsimp only [x0]; split_ifs <;> assumption
    have hy0R : y0 ∈ R := by dsimp only [y0]; split_ifs <;> assumption
    have hxy0 : x0 ≠ y0 := by dsimp only [x0, y0]; split_ifs <;> assumption
    have hxy0P : ({x0, y0} : Block) ∈ PSet L := hallP x0 hx0R y0 hy0R hxy0
    have hxy0_v0 : v₀ ∉ ({x0, y0} : Block) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(mem_erase.mp (hR_sub hx0R)).1.symm, (mem_erase.mp (hR_sub hy0R)).1.symm⟩
    have hx0_H : cab ∈ (if ia = 0 then Ha else Hb) := (mem_inter.mp hcab).1
    have hy0_H : cab ∈ (if ib = 0 then Hd else Hw) := (mem_inter.mp hcab).2
    have hx0_info : x0 ∉ S cab ∧ f cab ≠ x0 := by
      dsimp only [x0]; split_ifs at hx0_H ⊢
      · exact ⟨(mem_filter.mp hx0_H).2.1, fun h => (mem_filter.mp hx0_H).2.2 (hf_inj (h.trans hca.symm))⟩
      · exact ⟨(mem_filter.mp hx0_H).2.1, fun h => (mem_filter.mp hx0_H).2.2 (hf_inj (h.trans hcb.symm))⟩
    have hy0_info : y0 ∉ S cab ∧ f cab ≠ y0 := by
      dsimp only [y0]; split_ifs at hy0_H ⊢
      · exact ⟨(mem_filter.mp hy0_H).2.1, fun h => (mem_filter.mp hy0_H).2.2 (hf_inj (h.trans hcd.symm))⟩
      · exact ⟨(mem_filter.mp hy0_H).2.1, fun h => (mem_filter.mp hy0_H).2.2 (hf_inj (h.trans hcw.symm))⟩
    have hne_ab_xy : ({a, b} : Block) ≠ {x0, y0} := by
      dsimp only [x0, y0]; split_ifs
      · exact pair_ne_of_left_eq hab.symm had.symm hbd
      · exact pair_ne_of_left_eq hab.symm haw.symm hbw
      · rw [pair_comm' a b]; exact pair_ne_of_left_eq hab hbd.symm had
      · rw [pair_comm' a b]; exact pair_ne_of_left_eq hab hbw.symm haw
    have hne_dw_xy : ({d, w} : Block) ≠ {x0, y0} := by
      dsimp only [x0, y0]; split_ifs
      · rw [pair_comm' a d]; exact pair_ne_of_left_eq hdw.symm had haw.symm
      · rw [pair_comm' d w, pair_comm' a w]; exact pair_ne_of_left_eq hdw haw had.symm
      · rw [pair_comm' b d]; exact pair_ne_of_left_eq hdw.symm hbd hbw.symm
      · rw [pair_comm' d w, pair_comm' b w]; exact pair_ne_of_left_eq hdw hbw hbd.symm
    let M0 : Assign := {({a, b}, c12), ({d, w}, c34), ({x0, y0}, cab)}
    exact hrun_disj1 f hf_inj hf_V hf_S M0 M0 Subset.rfl (fun p hp => by
      simp only [M0, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨(hP_of_G11 _ habG).1, (hP_of_G11 _ habG).2,
          havoid_of_notS a b c12 (mem_filter.mp (mem_inter.mp hc12).1).2.1 (mem_filter.mp (mem_inter.mp hc12).2).2.1, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc12).1).2.2 (hf_inj (h.trans hca.symm)),
              fun h => (mem_filter.mp (mem_inter.mp hc12).2).2.2 (hf_inj (h.trans hcb.symm))⟩⟩
      · refine ⟨(hP_of_G11 _ hdwG).1, (hP_of_G11 _ hdwG).2,
          havoid_of_notS d w c34 (mem_filter.mp (mem_inter.mp hc34).1).2.1 (mem_filter.mp (mem_inter.mp hc34).2).2.1, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc34).1).2.2 (hf_inj (h.trans hcd.symm)),
              fun h => (mem_filter.mp (mem_inter.mp hc34).2).2.2 (hf_inj (h.trans hcw.symm))⟩⟩
      · exact ⟨hxy0P, hxy0_v0, havoid_of_notS x0 y0 cab hx0_info.1 hy0_info.1, by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨hx0_info.2, hy0_info.2⟩⟩)
      (fun p hp q hq hpq => by
        simp only [M0, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hpq
        · exact ⟨pair_ne_of_disj_pt had haw, fun _ => disjoint_pair_of_ne had haw hbd hbw⟩
        · exact ⟨hne_ab_xy, fun h => absurd h.symm hne1⟩
        · exact ⟨pair_ne_of_disj_pt had.symm hbd.symm, fun _ => disjoint_pair_of_ne had.symm hbd.symm haw.symm hbw.symm⟩
        · exact absurd rfl hpq
        · exact ⟨hne_dw_xy, fun h => absurd h.symm hne2⟩
        · exact ⟨hne_ab_xy.symm, fun h => absurd h hne1⟩
        · exact ⟨hne_dw_xy.symm, fun h => absurd h hne2⟩
        · exact absurd rfl hpq)
      (fun x hx => by
        have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x; have hx2 := hall2 x hx
        rw [hRabdw, mem_insert, mem_insert, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [if_pos (hf_R haR)]; have hc1' : 1 ≤ (M0.filter fun p => a ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
        · rw [if_pos (hf_R hbR)]; have hc1' : 1 ≤ (M0.filter fun p => b ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
        · rw [if_pos (hf_R hdR)]; have hc1' : 1 ≤ (M0.filter fun p => d ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), by simp⟩⟩; omega
        · rw [if_pos (hf_R hwR)]; have hc1' : 1 ≤ (M0.filter fun p => w ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), by simp⟩⟩; omega)
      hR1_0 (fun _ => hex_deg_le1 M0 (by
        have hsub : edgesA M0 ⊆ (PSet L).filter fun e => e ⊆ R := fun e he => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          simp only [M0, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨(hP_of_G11 _ habG).1, insert_subset haR (singleton_subset_iff.mpr hbR)⟩
          · exact mem_filter.mpr ⟨(hP_of_G11 _ hdwG).1, insert_subset hdR (singleton_subset_iff.mpr hwR)⟩
          · exact mem_filter.mpr ⟨hxy0P, insert_subset hx0R (singleton_subset_iff.mpr hy0R)⟩
        have hsp := card_sdiff_add_card_eq_card hsub
        have heq : ((PSet L).filter fun e => e ⊆ R) \ edgesA M0 = (PSet L \ edgesA M0).filter fun e => e ⊆ R := by
          ext e; simp only [mem_sdiff, mem_filter]; tauto
        have hcM : (edgesA M0).card = 3 := by
          have : edgesA M0 = {{a, b}, {d, w}, {x0, y0}} := by simp [M0, edgesA]
          rw [this, card_insert_of_notMem (by simp [pair_ne_of_disj_pt had haw, hne_ab_xy]),
            card_insert_of_notMem (by simp [hne_dw_xy]), card_singleton]
        rw [heq, hcM, hK4] at hsp; omega))
  · -- Not K_4: ≤ 5 edges in PSet L[R], so removing 2-matching M0 leaves ≤ 3 edges!
    have hPR_le5 : ((PSet L).filter fun e => e ⊆ R).card ≤ 5 := by omega
    obtain ⟨c12, hc12⟩ := card_pos.mp (by
      have := card_union_add_card_inter Ha Hb; have hu : (Ha ∪ Hb).card ≤ 7 := (card_le_univ _).trans (by simp); omega : 0 < (Ha ∩ Hb).card)
    obtain ⟨c34, hc34⟩ := card_pos.mp (by
      have := card_union_add_card_inter Hd Hw; have hu : (Hd ∪ Hw).card ≤ 7 := (card_le_univ _).trans (by simp); omega : 0 < (Hd ∩ Hw).card)
    let M0 : Assign := {({a, b}, c12), ({d, w}, c34)}
    exact hrun_disj1 f hf_inj hf_V hf_S M0 M0 Subset.rfl (fun p hp => by
      rcases mem_insert.mp hp with rfl | hp2
      · refine ⟨(hP_of_G11 _ habG).1, (hP_of_G11 _ habG).2,
          havoid_of_notS a b c12 (mem_filter.mp (mem_inter.mp hc12).1).2.1 (mem_filter.mp (mem_inter.mp hc12).2).2.1, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc12).1).2.2 (hf_inj (h.trans hca.symm)),
              fun h => (mem_filter.mp (mem_inter.mp hc12).2).2.2 (hf_inj (h.trans hcb.symm))⟩⟩
      · rw [mem_singleton.mp hp2]
        refine ⟨(hP_of_G11 _ hdwG).1, (hP_of_G11 _ hdwG).2,
          havoid_of_notS d w c34 (mem_filter.mp (mem_inter.mp hc34).1).2.1 (mem_filter.mp (mem_inter.mp hc34).2).2.1, by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => (mem_filter.mp (mem_inter.mp hc34).1).2.2 (hf_inj (h.trans hcd.symm)),
              fun h => (mem_filter.mp (mem_inter.mp hc34).2).2.2 (hf_inj (h.trans hcw.symm))⟩⟩)
      (fun p hp q hq hpq => by
        rcases mem_insert.mp hp with rfl | hp2 <;> rcases mem_insert.mp hq with rfl | hq2
        · exact absurd rfl hpq
        · rw [mem_singleton.mp hq2]; exact ⟨pair_ne_of_disj_pt had haw, fun _ => disjoint_pair_of_ne had haw hbd hbw⟩
        · rw [mem_singleton.mp hp2]; exact ⟨pair_ne_of_disj_pt had.symm hbd.symm, fun _ => disjoint_pair_of_ne had.symm hbd.symm haw.symm hbw.symm⟩
        · exact absurd ((mem_singleton.mp hp2).trans (mem_singleton.mp hq2).symm) hpq)
      (fun x hx => by
        have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x; have hx2 := hall2 x hx
        rw [hRabdw, mem_insert, mem_insert, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [if_pos (hf_R haR)]; have hc1' : 1 ≤ (M0.filter fun p => a ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
        · rw [if_pos (hf_R hbR)]; have hc1' : 1 ≤ (M0.filter fun p => b ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩⟩; omega
        · rw [if_pos (hf_R hdR)]; have hc1' : 1 ≤ (M0.filter fun p => d ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), by simp⟩⟩; omega
        · rw [if_pos (hf_R hwR)]; have hc1' : 1 ≤ (M0.filter fun p => w ∈ p.1).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), by simp⟩⟩; omega)
      hR1_0 (fun _ => hex_deg_le1 M0 (by
        have hsub : edgesA M0 ⊆ (PSet L).filter fun e => e ⊆ R := fun e he => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          rcases mem_insert.mp hp with rfl | hp2
          · exact mem_filter.mpr ⟨(hP_of_G11 _ habG).1, insert_subset haR (singleton_subset_iff.mpr hbR)⟩
          · rw [mem_singleton.mp hp2]; exact mem_filter.mpr ⟨(hP_of_G11 _ hdwG).1, insert_subset hdR (singleton_subset_iff.mpr hwR)⟩
        have hsp := card_sdiff_add_card_eq_card hsub
        have heq : ((PSet L).filter fun e => e ⊆ R) \ edgesA M0 = (PSet L \ edgesA M0).filter fun e => e ⊆ R := by
          ext e; simp only [mem_sdiff, mem_filter]; tauto
        have hcM : (edgesA M0).card = 2 := by
          have : edgesA M0 = {{a, b}, {d, w}} := by simp [M0, edgesA]
          rw [this, card_pair (pair_ne_of_disj_pt had haw)]
        rw [heq, hcM] at hsp; omega))

set_option maxHeartbeats 600000 in
private theorem solve_R4_K3K1 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 4)
    (a b d w : Point)
    (hRabdw : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2) = {a, b, d, w})
    (hab : a ≠ b) (had : a ≠ d) (haw : a ≠ w) (hbd : b ≠ d) (hbw : b ≠ w) (hdw : d ≠ w)
    (habG : ({a, b} : Block) ∈ G11 L v₀) (hadG : ({a, d} : Block) ∈ G11 L v₀) (hbdG : ({b, d} : Block) ∈ G11 L v₀)
    (hnaw : ({a, w} : Block) ∉ G11 L v₀) (hnbw : ({b, w} : Block) ∉ G11 L v₀) (hndw : ({d, w} : Block) ∉ G11 L v₀) :
    Colorable L := by
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 4 at hRc
  obtain ⟨hR1e, hm12_eq⟩ := hR4_imp hRc
  have hR1_0 : R₁.card ≤ 1 := by rw [hR1e, card_empty]; decide
  have hall2 : ∀ u ∈ R, deg (TSet L) u = 2 := fun u hu => by
    have h1 := hsupp11 u (hR_sub hu); have h2 := hRd2 u hu
    have hne1 : deg (TSet L) u ≠ 1 := fun h => notMem_empty u (hR1e ▸ mem_filter.mpr ⟨hR_sub hu, h⟩)
    omega
  change R = {a, b, d, w} at hRabdw
  obtain ⟨f, hf_inj, hf_V, hf_S, hf_R⟩ := pick_cone_cover hlin hmax hv₀ c hc_pair R hR_sub (by omega) hRd2
  have haR : a ∈ R := hRabdw ▸ by simp
  have hbR : b ∈ R := hRabdw ▸ by simp
  have hdR : d ∈ R := hRabdw ▸ by simp
  have hwR : w ∈ R := hRabdw ▸ by simp
  obtain ⟨ca, _, hca⟩ := mem_image.mp (hf_R haR)
  obtain ⟨cb, _, hcb⟩ := mem_image.mp (hf_R hbR)
  obtain ⟨cd, _, hcd⟩ := mem_image.mp (hf_R hdR)
  obtain ⟨cw, _, hcw⟩ := mem_image.mp (hf_R hwR)
  let Ha := univ.filter fun i : Fin 7 => a ∉ S i ∧ i ≠ ca
  let Hb := univ.filter fun i : Fin 7 => b ∉ S i ∧ i ≠ cb
  let Hd := univ.filter fun i : Fin 7 => d ∉ S i ∧ i ≠ cd
  let Hw := univ.filter fun i : Fin 7 => w ∉ S i ∧ i ≠ cw
  have hHa4 : Ha.card = 4 := by rw [hH_card f a ca hca (hca ▸ hf_S ca), hall2 a haR]
  have hHb4 : Hb.card = 4 := by rw [hH_card f b cb hcb (hcb ▸ hf_S cb), hall2 b hbR]
  have hHd4 : Hd.card = 4 := by rw [hH_card f d cd hcd (hcd ▸ hf_S cd), hall2 d hdR]
  have hHw4 : Hw.card = 4 := by rw [hH_card f w cw hcw (hcw ▸ hf_S cw), hall2 w hwR]
  -- Three 4-subsets Ha, Hb, Hd of Fin 7 cannot have all pairwise intersections equal to the same singleton!
  have htri2 : ∃ (e1 e2 : Block) (c1 c2 : Fin 7), c1 ≠ c2 ∧
      e1 ∈ ({({a, b} : Block), {a, d}, {b, d}} : Space) ∧ e2 ∈ ({({a, b} : Block), {a, d}, {b, d}} : Space) ∧
      e1 ≠ e2 ∧ (∀ x ∈ e1, x ∉ S c1 ∧ f c1 ≠ x) ∧ (∀ x ∈ e2, x ∉ S c2 ∧ f c2 ≠ x) := by
    have hinter : ∀ X Y : Finset (Fin 7), X.card = 4 → Y.card = 4 → (X ∩ Y).Nonempty := fun X Y hX hY => by
      apply card_pos.mp; have := card_union_add_card_inter X Y; have hu : (X ∪ Y).card ≤ 7 := (card_le_univ _).trans (by simp); omega
    obtain ⟨cab, hcab⟩ := hinter Ha Hb hHa4 hHb4
    obtain ⟨cad, hcad⟩ := hinter Ha Hd hHa4 hHd4
    obtain ⟨cbd, hcbd⟩ := hinter Hb Hd hHb4 hHd4
    have hok : ∀ (x y : Point) (Hx Hy : Finset (Fin 7)) (cx cy : Fin 7),
        Hx = (univ.filter fun i => x ∉ S i ∧ i ≠ cx) → Hy = (univ.filter fun i => y ∉ S i ∧ i ≠ cy) →
        f cx = x → f cy = y → ∀ ci ∈ Hx ∩ Hy, ∀ z ∈ ({x, y} : Block), z ∉ S ci ∧ f ci ≠ z := by
      intro x y Hx Hy cx cy hHx hHy hfx hfy ci hci z hz
      rw [hHx, hHy] at hci; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨(mem_filter.mp (mem_inter.mp hci).1).2.1, fun h => (mem_filter.mp (mem_inter.mp hci).1).2.2 (hf_inj (h.trans hfx.symm))⟩
      · exact ⟨(mem_filter.mp (mem_inter.mp hci).2).2.1, fun h => (mem_filter.mp (mem_inter.mp hci).2).2.2 (hf_inj (h.trans hfy.symm))⟩
    by_cases h1 : cab ≠ cad
    · exact ⟨{a, b}, {a, d}, cab, cad, h1, by simp, by simp, pair_ne_of_left_eq hab.symm had.symm hbd,
        hok a b Ha Hb ca cb rfl rfl hca hcb cab hcab, hok a d Ha Hd ca cd rfl rfl hca hcd cad hcad⟩
    · push Not at h1; subst h1
      by_cases h2 : cab ≠ cbd
      · exact ⟨{a, b}, {b, d}, cab, cbd, h2, by simp, by simp, pair_ne_of_disj_pt hab had,
          hok a b Ha Hb ca cb rfl rfl hca hcb cab hcab, hok b d Hb Hd cb cd rfl rfl hcb hcd cbd hcbd⟩
      · push Not at h2; subst h2
        -- cab ∈ Ha ∩ Hb ∩ Hd; the 3-sets Ha.erase cab, Hb.erase cab, Hd.erase cab inside (univ.erase cab) of size 6 MUST overlap!
        have h3over : ((Ha.erase cab ∩ Hb.erase cab) ∪ (Ha.erase cab ∩ Hd.erase cab) ∪ (Hb.erase cab ∩ Hd.erase cab)).Nonempty := by
          by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
          have hd12 : Disjoint (Ha.erase cab) (Hb.erase cab) := disjoint_iff_inter_eq_empty.mpr (by
            ext z; simp only [notMem_empty, iff_false]; intro hz; exact notMem_empty z (hne ▸ mem_union_left _ (mem_union_left _ hz)))
          have hd13 : Disjoint (Ha.erase cab) (Hd.erase cab) := disjoint_iff_inter_eq_empty.mpr (by
            ext z; simp only [notMem_empty, iff_false]; intro hz; exact notMem_empty z (hne ▸ mem_union_left _ (mem_union_right _ hz)))
          have hd23 : Disjoint (Hb.erase cab) (Hd.erase cab) := disjoint_iff_inter_eq_empty.mpr (by
            ext z; simp only [notMem_empty, iff_false]; intro hz; exact notMem_empty z (hne ▸ mem_union_right _ hz))
          have hu := card_le_card (union_subset (union_subset (erase_subset_erase cab (subset_univ _)) (erase_subset_erase cab (subset_univ _))) (erase_subset_erase cab (subset_univ _)) :
            (Ha.erase cab ∪ Hb.erase cab) ∪ Hd.erase cab ⊆ univ.erase cab)
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12,
            card_erase_of_mem (mem_inter.mp hcab).1, card_erase_of_mem (mem_inter.mp hcab).2,
            card_erase_of_mem (mem_inter.mp hcad).2, card_erase_of_mem (mem_univ cab),
            card_univ, Fintype.card_fin, hHa4, hHb4, hHd4] at hu; omega
        obtain ⟨c', hc'⟩ := h3over
        rcases mem_union.mp hc' with hc12 | hc23
        · rcases mem_union.mp hc12 with h12' | h13'
          · have hcne : c' ≠ cab := (mem_erase.mp (mem_inter.mp h12').1).1
            have hc12' : c' ∈ Ha ∩ Hb := mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp h12').1, mem_of_mem_erase (mem_inter.mp h12').2⟩
            exact ⟨{a, b}, {a, d}, c', cab, hcne, by simp, by simp, pair_ne_of_left_eq hab.symm had.symm hbd,
              hok a b Ha Hb ca cb rfl rfl hca hcb c' hc12', hok a d Ha Hd ca cd rfl rfl hca hcd cab hcad⟩
          · have hcne : c' ≠ cab := (mem_erase.mp (mem_inter.mp h13').1).1
            have hc13' : c' ∈ Ha ∩ Hd := mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp h13').1, mem_of_mem_erase (mem_inter.mp h13').2⟩
            exact ⟨{a, b}, {a, d}, cab, c', hcne.symm, by simp, by simp, pair_ne_of_left_eq hab.symm had.symm hbd,
              hok a b Ha Hb ca cb rfl rfl hca hcb cab hcab, hok a d Ha Hd ca cd rfl rfl hca hcd c' hc13'⟩
        · have hcne : c' ≠ cab := (mem_erase.mp (mem_inter.mp hc23).1).1
          have hc23' : c' ∈ Hb ∩ Hd := mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hc23).1, mem_of_mem_erase (mem_inter.mp hc23).2⟩
          exact ⟨{a, b}, {b, d}, cab, c', hcne.symm, by simp, by simp, pair_ne_of_disj_pt hab had,
            hok a b Ha Hb ca cb rfl rfl hca hcb cab hcab, hok b d Hb Hd cb cd rfl rfl hcb hcd c' hc23'⟩
  obtain ⟨e1, e2, c1, c2, hc12, he1m, he2m, he12, he1ok, he2ok⟩ := htri2
  have hNw6 : (nb (G11 L v₀) w).card = 6 := by
    rw [nb_card hG11_2]; have := deg_G11_eq hsize hlin hcov hmax hd0 (mem_erase.mp (hR_sub hwR)).1; have := hall2 w hwR; omega
  obtain ⟨iw, hiw, z, hzNw, hzS, hzf⟩ := pick_one_edge hlin hmax c hc_pair f Hw (by omega) (nb (G11 L v₀) w) (by omega)
  have hza : z ≠ a := fun h => hnaw (pair_comm' w a ▸ mem_nb.mp (h ▸ hzNw))
  have hzb : z ≠ b := fun h => hnbw (pair_comm' w b ▸ mem_nb.mp (h ▸ hzNw))
  have hzd : z ≠ d := fun h => hndw (pair_comm' w d ▸ mem_nb.mp (h ▸ hzNw))
  have htri_ok : ∀ e ∈ ({({a, b} : Block), {a, d}, {b, d}} : Space),
      e ∈ G11 L v₀ ∧ Disjoint e {w, z} := fun e he => by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨habG, disjoint_pair_of_ne haw hza.symm hbw hzb.symm⟩
    · exact ⟨hadG, disjoint_pair_of_ne haw hza.symm hdw hzd.symm⟩
    · exact ⟨hbdG, disjoint_pair_of_ne hbw hzb.symm hdw hzd.symm⟩
  let E0 : Assign := {(e1, c1), (e2, c2), ({w, z}, iw)}
  exact hrun_disj1 f hf_inj hf_V hf_S E0 ∅ (empty_subset _) (fun p hp => by
    simp only [E0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨(hP_of_G11 _ (htri_ok e1 he1m).1).1, (hP_of_G11 _ (htri_ok e1 he1m).1).2, fun T hT => ?_, fun h => (he1ok _ h).2 rfl⟩
      rw [disjoint_right]; intro x hx hT'; exact (he1ok x hx).1 (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hT'⟩)
    · refine ⟨(hP_of_G11 _ (htri_ok e2 he2m).1).1, (hP_of_G11 _ (htri_ok e2 he2m).1).2, fun T hT => ?_, fun h => (he2ok _ h).2 rfl⟩
      rw [disjoint_right]; intro x hx hT'; exact (he2ok x hx).1 (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, hT'⟩)
    · refine ⟨(hP_of_G11 _ (mem_nb.mp hzNw)).1, (hP_of_G11 _ (mem_nb.mp hzNw)).2,
        havoid_of_notS w z iw (mem_filter.mp hiw).2.1 hzS, by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => (mem_filter.mp hiw).2.2 (hf_inj (h.trans hcw.symm)), hzf.symm⟩⟩)
    (fun p hp q hq hpq => by
      simp only [E0, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact ⟨he12, fun h => absurd h hc12⟩
      · exact ⟨fun h => disjoint_left.mp (htri_ok e1 he1m).2 ((show e1 = {w, z} from h) ▸ mem_insert_self w _) (mem_insert_self w _), fun _ => (htri_ok e1 he1m).2⟩
      · exact ⟨he12.symm, fun h => absurd h.symm hc12⟩
      · exact absurd rfl hpq
      · exact ⟨fun h => disjoint_left.mp (htri_ok e2 he2m).2 ((show e2 = {w, z} from h) ▸ mem_insert_self w _) (mem_insert_self w _), fun _ => (htri_ok e2 he2m).2⟩
      · exact ⟨fun h => disjoint_left.mp (htri_ok e1 he1m).2 ((show e1 = {w, z} from h.symm) ▸ mem_insert_self w _) (mem_insert_self w _), fun _ => (htri_ok e1 he1m).2.symm⟩
      · exact ⟨fun h => disjoint_left.mp (htri_ok e2 he2m).2 ((show e2 = {w, z} from h.symm) ▸ mem_insert_self w _) (mem_insert_self w _), fun _ => (htri_ok e2 he2m).2.symm⟩
      · exact absurd rfl hpq)
    (fun x hx => by
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax x; have hx2 := hall2 x hx
      have hcov_tri : ∀ y ∈ ({a, b, d} : Block), y ∈ e1 ∨ y ∈ e2 := fun y hy => by
        simp only [mem_insert, mem_singleton] at he1m he2m hy
        rcases he1m with rfl | rfl | rfl <;> rcases he2m with rfl | rfl | rfl
        · exact absurd rfl he12
        · rcases hy with rfl | rfl | rfl <;> simp
        · rcases hy with rfl | rfl | rfl <;> simp
        · rcases hy with rfl | rfl | rfl <;> simp
        · exact absurd rfl he12
        · rcases hy with rfl | rfl | rfl <;> simp
        · rcases hy with rfl | rfl | rfl <;> simp
        · rcases hy with rfl | rfl | rfl <;> simp
        · exact absurd rfl he12
      rw [hRabdw, mem_insert, mem_insert, mem_insert, mem_singleton] at hx; simp only [eq_comm (a := x)] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [if_pos (hf_R haR)]
        have hc1' : 1 ≤ (E0.filter fun p => a ∈ p.1).card := by
          rcases hcov_tri a (by simp) with h | h
          · exact card_pos.mpr ⟨(e1, c1), mem_filter.mpr ⟨mem_insert_self _ _, h⟩⟩
          · exact card_pos.mpr ⟨(e2, c2), mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), h⟩⟩
        omega
      · rw [if_pos (hf_R hbR)]
        have hc1' : 1 ≤ (E0.filter fun p => b ∈ p.1).card := by
          rcases hcov_tri b (by simp) with h | h
          · exact card_pos.mpr ⟨(e1, c1), mem_filter.mpr ⟨mem_insert_self _ _, h⟩⟩
          · exact card_pos.mpr ⟨(e2, c2), mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), h⟩⟩
        omega
      · rw [if_pos (hf_R hdR)]
        have hc1' : 1 ≤ (E0.filter fun p => d ∈ p.1).card := by
          rcases hcov_tri d (by simp) with h | h
          · exact card_pos.mpr ⟨(e1, c1), mem_filter.mpr ⟨mem_insert_self _ _, h⟩⟩
          · exact card_pos.mpr ⟨(e2, c2), mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), h⟩⟩
        omega
      · rw [if_pos (hf_R hwR)]
        have hc1' : 1 ≤ (E0.filter fun p => w ∈ p.1).card :=
          card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), by simp⟩⟩
        omega)
    hR1_0 (fun _ => ⟨w, hwR, by
      have hempty : ((PSet L \ edgesA ∅).filter fun e => w ∈ e ∧ e ⊆ R) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨heP, hwe, heR⟩ := mem_filter.mp he
        obtain ⟨y, hy, hye⟩ := ends_of_pair (mem_filter.mp (mem_sdiff.mp heP).1).2 hwe
        have hyR : y ∈ R := heR (hye ▸ by simp)
        have heG : ({w, y} : Block) ∈ G11 L v₀ := mem_filter.mpr ⟨hye ▸ (mem_sdiff.mp heP).1,
          by simp [(mem_erase.mp (hR_sub hwR)).1.symm, (mem_erase.mp (hR_sub hyR)).1.symm]⟩
        rw [hRabdw, mem_insert, mem_insert, mem_insert, mem_singleton] at hyR; simp only [eq_comm (a := y)] at hyR
        rcases hyR with rfl | rfl | rfl | rfl
        · exact hnaw (pair_comm' w a ▸ heG)
        · exact hnbw (pair_comm' w b ▸ heG)
        · exact hndw (pair_comm' w d ▸ heG)
        · exact hy rfl
      simp [hempty]⟩)

set_option maxHeartbeats 400000 in
private theorem solve_m12_13_R4 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2)
    (hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card = 4) :
    Colorable L := by
  have hbase : BaseHyp L v₀ := h
  obtain ⟨hsupp11, hR_le4, hR4_imp, hR1_le2, hR1_eq2⟩ := R_bounds_m12_13 h hnr c hc_prop hc_pair
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, hsupp, hm12, hm13⟩ := h
  have hd0 : deg (TSet L) v₀ = 0 := by
    dsimp only [deg]; rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  let S : Fin 7 → Block := fun i => ((TSet L).attach.filter fun A => c A = i).biUnion Subtype.val
  let R : Block := (V11 v₀).filter fun v => deg (TSet L) v ≤ 2
  let R₁ : Block := (V11 v₀).filter fun v => deg (TSet L) v = 1
  change R.card ≤ 4 at hR_le4
  change R.card = 4 → R₁ = ∅ ∧ (TSet L).card = 12 at hR4_imp
  change R₁.card ≤ 2 at hR1_le2
  change R₁.card = 2 → R.card = 2 ∧ (TSet L).card = 12 ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({u, v} : Block) ∈ PSet L at hR1_eq2
  have hR_sub : R ⊆ V11 v₀ := filter_subset _ _
  have hRd2 : ∀ u ∈ R, deg (TSet L) u ≤ 2 := fun u hu => (mem_filter.mp hu).2
  have hG11_2 : ∀ e ∈ G11 L v₀, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hSfreq : ∀ v : Point, (univ.filter fun i : Fin 7 => v ∈ S i).card = deg (TSet L) v := fun v =>
    (triple_colors_info hlin hmax c hc_prop hc_pair).2.2 v
  have hG_card : ∀ u : Point, (univ.filter fun i : Fin 7 => u ∉ S i).card = 7 - deg (TSet L) u := fun u => by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => u ∈ S i)
    rw [hSfreq u, card_univ, Fintype.card_fin] at hsp; omega
  have hH_card : ∀ (f : Fin 7 → Point) (u : Point) (cu : Fin 7), f cu = u → u ∉ S cu →
      (univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu).card = 6 - deg (TSet L) u := fun f u cu hfu huS => by
    have heq : (univ.filter fun i : Fin 7 => u ∉ S i).erase cu = univ.filter fun i : Fin 7 => u ∉ S i ∧ i ≠ cu := by
      ext i; simp [and_comm]
    have hmem : cu ∈ univ.filter (fun i : Fin 7 => u ∉ S i) := mem_filter.mpr ⟨mem_univ _, huS⟩
    rw [← heq, card_erase_of_mem hmem, hG_card u]
    have := hSfreq u; omega
  have havoid_of_notS : ∀ (a b : Point) (i : Fin 7), a ∉ S i → b ∉ S i →
      ∀ T : ↑(TSet L), c T = i → Disjoint T.1 {a, b} := fun a b i ha hb T hT => by
    rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun h => ha (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
    · exact fun h => hb (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hT⟩, h⟩)
  have hP_of_G11 : ∀ e ∈ G11 L v₀, e ∈ PSet L ∧ v₀ ∉ e := fun e he => mem_filter.mp he
  have hother_deg5 : ∀ (A₀ : Assign) (v : Point), v ∈ V11 v₀ → v ∉ R → deg (PSet L \ edgesA A₀) v ≤ 5 :=
    fun A₀ v hv hnR => by
      have h3 : 3 ≤ deg (TSet L) v := by by_contra hlt; exact hnR (mem_filter.mpr ⟨hv, by omega⟩)
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have hle : deg (PSet L \ edgesA A₀) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
  have hS_le6 : ∀ i : Fin 7, (S i).card ≤ 6 := fun i => by
    calc (S i).card ≤ ∑ A ∈ (TSet L).attach.filter fun A => c A = i, A.1.card := card_biUnion_le
      _ = ((TSet L).attach.filter fun A => c A = i).card * 3 := by
          rw [sum_congr rfl fun A _ => triple_card_eq3 hmax A.2]; simp
      _ ≤ 6 := by have := hc_pair i; omega
  -- Helper to run cone_tiebreaker_forest from starA v₀ f ∪ E0
  have hrun_disj1 : ∀ (f : Fin 7 → Point) (hf_inj : Function.Injective f) (hf_V : ∀ i, f i ∈ V11 v₀)
      (hf_S : ∀ i, f i ∉ S i) (E0 M0 : Assign),
      M0 ⊆ E0 →
      (∀ p ∈ E0, p.1 ∈ PSet L ∧ v₀ ∉ p.1 ∧ (∀ T : ↑(TSet L), c T = p.2 → Disjoint T.1 p.1) ∧ f p.2 ∉ p.1) →
      (∀ p ∈ E0, ∀ q ∈ E0, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) →
      (∀ u ∈ R, deg (PSet L) u ≤ 5 + (if u ∈ univ.image f then 1 else 0) + (E0.filter fun p => u ∈ p.1).card) →
      R₁.card ≤ 1 →
      (R.card = 4 → ∃ x ∈ R, ((PSet L \ edgesA M0).filter fun e => x ∈ e ∧ e ⊆ R).card ≤ 1) →
      Colorable L := by
    intro f hf_inj hf_V hf_S E0 M0 hM0E0 hE0_ok hE0_disj hR_deg hR1le1 hR4M0
    obtain ⟨hval, hcone, hv0d, hptd⟩ := valid_starA_union hsize hlin hcov hmax hv₀ c f hf_inj hf_V hf_S E0 hE0_ok hE0_disj
    refine cone_tiebreaker_forest hsize hlin hcov hmax hv₀ c hc_prop (starA v₀ f ∪ E0) M0
      (hM0E0.trans subset_union_right) (fun p hp => (hE0_ok p (hM0E0 hp)).2.1) hval hcone ?_ hR_le4 hsupp11
      (Or.inl ⟨hR1le1, fun h4 => (hR4_imp h4).1, hR4M0⟩)
    intro v
    by_cases hv : v = v₀
    · subst v; exact hv0d.trans (by decide)
    · have hv11 : v ∈ V11 v₀ := mem_erase.mpr ⟨hv, mem_univ _⟩
      by_cases hvR : v ∈ R
      · have h1 := hptd v hv11; have h2 := hR_deg v hvR; omega
      · exact hother_deg5 _ v hv11 hvR
  change R.card = 4 at hRc
  obtain ⟨hR1e, hm12_eq⟩ := hR4_imp hRc
  have hR1_0 : R₁.card ≤ 1 := by rw [hR1e, card_empty]; decide
  have hall2 : ∀ u ∈ R, deg (TSet L) u = 2 := fun u hu => by
    have h1 := hsupp11 u (hR_sub hu); have h2 := hRd2 u hu
    have hne1 : deg (TSet L) u ≠ 1 := fun h => notMem_empty u (hR1e ▸ mem_filter.mpr ⟨hR_sub hu, h⟩)
    omega
  -- Any I_3 in R contradicts deg_T = 2 on the 4th vertex of R!
  have hno_I3 : ∀ a ∈ R, ∀ b ∈ R, ∀ d ∈ R, a ≠ b → a ≠ d → b ≠ d →
      ({a, b} : Block) ∉ G11 L v₀ → ({a, d} : Block) ∉ G11 L v₀ → ({b, d} : Block) ∉ G11 L v₀ → False := by
    intro a ha b hb d hd hab had hbd hnab hnad hnbd
    obtain ⟨_, _, hTQ8⟩ := I3_of_deg2_gives_t0_and_TQ8 hsize hlin hcov hmax hv₀ hm12
      (hR_sub ha) (hR_sub hb) (hR_sub hd) hab had hbd (hall2 a ha) (hall2 b hb) (hall2 d hd) hnab hnad hnbd
    let U : Block := {a, b, d}
    let Q : Block := V11 v₀ \ U
    have hU_sub : U ⊆ V11 v₀ := insert_subset (hR_sub ha) (insert_subset (hR_sub hb) (singleton_subset_iff.mpr (hR_sub hd)))
    have hQ8 : Q.card = 8 := by
      rw [card_sdiff_of_subset hU_sub, show U.card = 3 by rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd]]
      dsimp only [V11]; rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
    have hdeg_TQ := (eight_on_eight_four_classes hTQ8 hQ8 (fun t ht => triple_card_eq3 hmax (mem_filter.mp ht).1)
      (fun t1 ht1 t2 ht2 => hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1)
      (fun t ht => (mem_filter.mp ht).2)).1
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (R \ U).card by
      have hUR : U ⊆ R := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
      rw [card_sdiff_of_subset hUR, hRc, card_insert_of_notMem (by simp [hab, had]), card_pair hbd]; decide)
    obtain ⟨hwR, hwU⟩ := mem_sdiff.mp hw
    have hwQ : w ∈ Q := mem_sdiff.mpr ⟨hR_sub hwR, hwU⟩
    have h3 : 3 ≤ deg (TSet L) w := (hdeg_TQ w hwQ).symm.le.trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    have := hall2 w hwR; omega
  obtain ⟨u₁, hu1R⟩ := card_pos.mp (by omega : 0 < R.card)
  obtain ⟨u₂, hu2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hu1R, hRc]; decide : 0 < (R.erase u₁).card)
  obtain ⟨u₃, u₄, hu34, hRer2⟩ := card_eq_two.mp (by
    rw [card_erase_of_mem hu2_er, card_erase_of_mem hu1R, hRc] : ((R.erase u₁).erase u₂).card = 2)
  have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu2_er).1.symm
  have hu2R : u₂ ∈ R := mem_of_mem_erase hu2_er
  have hu3_er : u₃ ∈ (R.erase u₁).erase u₂ := hRer2 ▸ mem_insert_self _ _
  have hu4_er : u₄ ∈ (R.erase u₁).erase u₂ := hRer2 ▸ mem_insert_of_mem (mem_singleton_self _)
  have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu3_er).1.symm; have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu3_er)).1.symm
  have hu24 : u₂ ≠ u₄ := (mem_erase.mp hu4_er).1.symm; have hu14 : u₁ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase hu4_er)).1.symm
  have hu3R : u₃ ∈ R := mem_of_mem_erase (mem_of_mem_erase hu3_er)
  have hu4R : u₄ ∈ R := mem_of_mem_erase (mem_of_mem_erase hu4_er)
  have hReq : R = {u₁, u₂, u₃, u₄} := by
    symm; exact eq_of_subset_of_card_le
      (insert_subset hu1R (insert_subset hu2R (insert_subset hu3R (singleton_subset_iff.mpr hu4R))))
      (by rw [card_insert_of_notMem (by simp [hu12, hu13, hu14]), card_insert_of_notMem (by simp [hu23, hu24]), card_pair hu34, hRc])
  have hperm : ∀ (x y z w : Point),
      (∀ p : Point, p = u₁ ∨ p = u₂ ∨ p = u₃ ∨ p = u₄ → p = x ∨ p = y ∨ p = z ∨ p = w) →
      (∀ p : Point, p = x ∨ p = y ∨ p = z ∨ p = w → p = u₁ ∨ p = u₂ ∨ p = u₃ ∨ p = u₄) →
      R = {x, y, z, w} := fun x y z w h1 h2 =>
    hReq.trans (by ext p; simp only [mem_insert, mem_singleton]; exact ⟨h1 p, h2 p⟩)
  rcases graph4_cases (({u₁, u₂} : Block) ∈ G11 L v₀) (({u₁, u₃} : Block) ∈ G11 L v₀)
    (({u₁, u₄} : Block) ∈ G11 L v₀) (({u₂, u₃} : Block) ∈ G11 L v₀)
    (({u₂, u₄} : Block) ∈ G11 L v₀) (({u₃, u₄} : Block) ∈ G11 L v₀) with
    ⟨e12, e34⟩ | ⟨e13, e24⟩ | ⟨e14, e23⟩ |
    ⟨e12, e13, e23, n14, n24, n34⟩ | ⟨e12, e14, e24, n13, n23, n34⟩ |
    ⟨e13, e14, e34, n12, n23, n24⟩ | ⟨e23, e24, e34, n12, n13, n14⟩ |
    ⟨n12, n13, n23⟩ | ⟨n12, n14, n24⟩ | ⟨n13, n14, n34⟩ | ⟨n23, n24, n34⟩
  · exact solve_R4_2match hbase hnr c hc_prop hc_pair hRc u₁ u₂ u₃ u₄ hReq hu12 hu13 hu14 hu23 hu24 hu34 e12 e34
  · exact solve_R4_2match hbase hnr c hc_prop hc_pair hRc u₁ u₃ u₂ u₄
      (hperm _ _ _ _
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))))
      hu13 hu12 hu14 hu23.symm hu34 hu24 e13 e24
  · exact solve_R4_2match hbase hnr c hc_prop hc_pair hRc u₁ u₄ u₂ u₃
      (hperm _ _ _ _
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) (fun h => Or.inr (Or.inl h)))
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))))
      hu14 hu12 hu13 hu24.symm hu34.symm hu23 e14 e23
  · exact solve_R4_K3K1 hbase hnr c hc_prop hc_pair hRc u₁ u₂ u₃ u₄ hReq hu12 hu13 hu14 hu23 hu24 hu34 e12 e13 e23 n14 n24 n34
  · exact solve_R4_K3K1 hbase hnr c hc_prop hc_pair hRc u₁ u₂ u₄ u₃
      (hperm _ _ _ _
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h)) fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) (fun h => Or.inr (Or.inr (Or.inl h))))
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h)) fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) (fun h => Or.inr (Or.inr (Or.inl h)))))
      hu12 hu14 hu13 hu24 hu23 hu34.symm e12 e14 e24 n13 n23 (fun h => n34 (pair_comm' u₄ u₃ ▸ h))
  · exact solve_R4_K3K1 hbase hnr c hc_prop hc_pair hRc u₁ u₃ u₄ u₂
      (hperm _ _ _ _
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))
        (fun _ h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) (fun h => Or.inr (Or.inl h))))
      hu13 hu14 hu12 hu34 hu23.symm hu24.symm e13 e14 e34 n12 (fun h => n23 (pair_comm' u₃ u₂ ▸ h)) (fun h => n24 (pair_comm' u₄ u₂ ▸ h))
  · exact solve_R4_K3K1 hbase hnr c hc_prop hc_pair hRc u₂ u₃ u₄ u₁
      (hperm _ _ _ _
        (fun _ h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) fun h => h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))
        (fun _ h => h.elim (fun h => Or.inr (Or.inl h)) fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr h))) Or.inl))
      hu23 hu24 hu12.symm hu34 hu13.symm hu14.symm e23 e24 e34 (fun h => n12 (pair_comm' u₂ u₁ ▸ h)) (fun h => n13 (pair_comm' u₃ u₁ ▸ h)) (fun h => n14 (pair_comm' u₄ u₁ ▸ h))
  · exact (hno_I3 u₁ hu1R u₂ hu2R u₃ hu3R hu12 hu13 hu23 n12 n13 n23).elim
  · exact (hno_I3 u₁ hu1R u₂ hu2R u₄ hu4R hu12 hu14 hu24 n12 n14 n24).elim
  · exact (hno_I3 u₁ hu1R u₃ hu3R u₄ hu4R hu13 hu14 hu34 n13 n14 n34).elim
  · exact (hno_I3 u₂ hu2R u₃ hu3R u₄ hu4R hu23 hu24 hu34 n23 n24 n34).elim

private theorem solve_m12_13_paired7 {L : Space} {v₀ : Point}
    (h : BaseHyp L v₀) (hnr : ¬ RigidCase L v₀)
    (c : ↑(TSet L) → Fin 7)
    (hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc_pair : ∀ i : Fin 7, ((TSet L).attach.filter fun A => c A = i).card ≤ 2) :
    Colorable L := by
  have hR_le4 := (R_bounds_m12_13 h hnr c hc_prop hc_pair).2.1
  interval_cases hRc : ((V11 v₀).filter fun v => deg (TSet L) v ≤ 2).card
  · exact solve_m12_13_R0 h hnr c hc_prop hc_pair hRc
  · exact solve_m12_13_R1 h hnr c hc_prop hc_pair hRc
  · exact solve_m12_13_R2 h hnr c hc_prop hc_pair hRc
  · exact solve_m12_13_R3 h hnr c hc_prop hc_pair hRc
  · exact solve_m12_13_R4 h hnr c hc_prop hc_pair hRc

end E19H2H4H3Shared

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro L v₀ hbase hnr ⟨c, hc_prop, hc_pair⟩
  exact E19H2H4H3Shared.solve_m12_13_paired7 hbase hnr c hc_prop hc_pair

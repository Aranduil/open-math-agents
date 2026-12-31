import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sort

/-! Absorption into a seven-color large-block coloring. -/

open private QuadFrame QuadCore Block pairs pairDegree largeDegree quadDegree large CanAbsorb QuadCore.vertexBudget QuadCore.subset QuadCore.noAbsorption QuadFrame.linear QuadFrame.budget QuadFrame.hasQuad QuadFrame.maxSize from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19QuadDegreeSix
open Finset E19QuadTight
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 7
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1
private structure Core (L M : S) : Prop where
  frame : QuadFrame L
  core : QuadCore L M
  subset : M ⊆ L
  linear : Linear L

private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 7) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 7) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 7) (A : Assign) (x : V) := tc c x ∪ pc A x

private lemma mem_tc {M : S} {c : Paint M 7} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma used_card {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

private lemma valid_sub {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e,i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

private lemma used_sub {M : S} {c : Paint M 7} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

private lemma fresh_erase {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro hi
  obtain ⟨q,hq,he⟩ := mem_image.mp hi
  exact (hA.2 q (mem_erase.mp hq).2 p hp (mem_erase.mp hq).1).1 he

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  change ((A.erase p).filter _).card + _ = _
  rw [filter_erase]
  split_ifs with hx
  · have h := card_erase_add_one (mem_filter.mpr ⟨hp, hx⟩ : p ∈ ai A x)
    exact h
  · change ((ai A x).erase p).card + 0 = (ai A x).card
    rw [erase_eq_of_notMem (show p ∉ ai A x by simp [ai, hx]), add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + (if x ∈ p.1 then 1 else 0) := by
  unfold ac ai
  rw [filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
  · rw [add_zero]

/-- The first absorbed pair gains two points. The second gains one. -/
private def value (n : ℕ) := if n = 0 then 0 else if n = 1 then 2 else 3
private def weight (M : S) (A : Assign) (x : V) := if pd M x = 6 then value (ac A x) else 0
private def score (M : S) (A : Assign) := ∑ x : V, weight M A x

private lemma value_mono : Monotone value := by
  intro i j hij
  unfold value
  split_ifs <;> omega

private lemma best {M : S} (c : Paint M 7) :
    ∃ A, Valid c A ∧ (∀ D, Valid c D → score M D ≤ score M A) ∧
      (∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) := by
  classical
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image cand (score M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  let wins := cand.filter fun A => score M A = score M D
  obtain ⟨A, hA, hcard⟩ := exists_max_image wins card ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  have ha := (mem_filter.mp hA).2
  exact ⟨A, (hm _).mp (mem_filter.mp hA).1,
    fun E hE => ha ▸ hmax E ((hm _).mpr hE),
    fun E hE hs => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hs.trans ha⟩)⟩

private lemma no_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmax : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    (used c A x ∪ used c A y) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let p : Entry := ({x,y},i)
  have hp : p ∉ A := fun h => hf (mem_image.mpr ⟨p, h, rfl⟩)
  have hv : Valid c (insert p A) := valid_ins hA he hf (by
    intro z hz hj
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact hi (mem_union_left _ hj)
    · exact hi (mem_union_right _ hj))
  have hle : score M A ≤ score M (insert p A) := by
    apply sum_le_sum
    intro z _
    unfold weight
    split_ifs
    · apply value_mono
      rw [insert_card_inc hp]
      omega
    · rfl
  have hn := hcard _ hv (le_antisymm (hmax _ hv) hle)
  rw [card_insert_of_notMem hp] at hn
  omega

private lemma no_add_gt {M : S} {c : Paint M 7} {A : Assign}
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    7 ≤ (used c A x).card + (used c A y).card := by
  have := card_union_le (used c A x) (used c A y)
  rw [hfull x y he hf, card_univ, Fintype.card_fin] at this
  exact this


private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x,y} : B) = {y,x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x,y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x,y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x,y} : B)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y
      simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x,z} : B) := heq ▸ (by simp : y ∈ ({x,y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h
  have := (mem_filter.mp (mem_nb.mp h)).2
  simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x,y} : B) ∈ Pairs M) : x ≠ y := by
  intro he
  subst y
  exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma d_bound {L M : S} (hC : Core L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := QuadCore.vertexBudget hC.core x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ hC.subset)
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma swap_counts {A : Assign} {x y z : V} {i : I}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y,z} : B),i) ∈ A) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    D.card = A.card ∧ ac D x = ac A x + 1 ∧ ac D z + 1 = ac A z ∧
      ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
  let p : Entry := ({y,z},i)
  let q : Entry := ({x,y},i)
  have hq : q ∉ A.erase p := fun h => hf (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  change (insert q (A.erase p)).card = _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [card_insert_of_notMem hq, card_erase_add_one hp], ?_, ?_, ?_⟩
  · have h := erase_card_inc hp x
    rw [insert_card_inc hq]
    simp [hxy, hxz] at h
    simpa [q, hxy, h]
  · have h := erase_card_inc hp z
    rw [insert_card_inc hq]
    simpa [p, q, hxz.symm, hyz.symm] using h
  · intro w hwx hwz
    rw [insert_card_inc hq]
    simpa [p, q, hwx, hwz] using erase_card_inc hp w

private lemma score_swap {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hs : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) :
    score M D + weight M A x + weight M A z =
      score M A + weight M D x + weight M D z := by
  let R := ((univ : B).erase x).erase z
  have hz : z ∈ (univ : B).erase x := mem_erase.mpr ⟨hxz.symm, mem_univ _⟩
  have split (C : Assign) : (∑ v ∈ R, weight M C v) + weight M C z + weight M C x = score M C := by
    unfold score
    rw [show (∑ v ∈ R, weight M C v) + weight M C z = ∑ v ∈ (univ : B).erase x, weight M C v
      from sum_erase_add _ _ hz, sum_erase_add _ _ (mem_univ x)]
  have he : ∑ v ∈ R, weight M D v = ∑ v ∈ R, weight M A v := by
    apply sum_congr rfl
    intro w hw
    simp [weight, hs w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1]
  have h₁ := split A
  have h₂ := split D
  omega

private lemma swap_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y,z} : B),i) ∈ A) (hn : i ∉ used c A x)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x,y} : B),i) (A.erase (({y,z} : B),i))) := by
  refine valid_ins (valid_sub hA (erase_subset _ _)) he
    (fun h => hf (image_subset_image (erase_subset _ _) h)) ?_
  intro w hw
  rcases (show w = x ∨ w = y by simpa using hw) with hwx | hwy
  · subst w
    exact fun h => hn (used_sub (erase_subset (({y,z} : B),i) A) x h)
  · subst w
    exact erase_free hA hp (by simp)


private lemma unused_pair {A : Assign} {x : V} (hx : ac A x = 0) {e : B} (he : x ∈ e) :
    e ∉ A.image Prod.fst := by
  rintro hh
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
  exact (Nat.ne_of_gt (card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩)) hx

private lemma single_eq {A : Assign} {z : V} (hz : ac A z = 1)
    {p q : Entry} (hp : p ∈ A) (hq : q ∈ A) (hzp : z ∈ p.1) (hzq : z ∈ q.1) : p = q := by
  obtain ⟨s, hs⟩ := card_eq_one.mp hz
  have eq (r : Entry) (hr : r ∈ A) (hzr : z ∈ r.1) : r = s :=
    mem_singleton.mp (hs ▸ (mem_filter.mpr ⟨hr,hzr⟩ : r ∈ ai A z))
  exact (eq p hp hzp).trans (eq q hq hzq).symm

private lemma high_single_of_miss {M : S} {A D : Assign} {x z : V}
    (hxz : x ≠ z) (hdx : pd M x = 6) (hx : ac A x = 0)
    (hxd : ac D x = ac A x + 1) (hzd : ac D z + 1 = ac A z)
    (hs : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) (hle : score M D ≤ score M A) :
    pd M z = 6 ∧ ac A z = 1 ∧ score M D = score M A := by
  have hh := score_swap (M := M) hxz hs
  unfold weight at hh
  rw [if_pos hdx, if_pos hdx, hx, hxd, hx] at hh
  simp only [value, Nat.reduceEqDiff, if_false, if_true, Nat.zero_add] at hh
  by_cases hd : pd M z = 6
  · rw [if_pos hd, if_pos hd] at hh
    split_ifs at hh <;> omega
  · simp [hd] at hh
    omega

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (g : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => g a = i), w a =
      ∑ a ∈ K.filter (fun a => g a ∈ F), w a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [eq_comm (a := g a)]
  rw [sum_ite_eq']

/-- Two triples per color can account for at most two neighbors plus their internal pairs. -/
private lemma sum_choose_two_inter_le {H : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    (U : Finset (Fin 12)) :
    ∑ b ∈ H, (b ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Fin 12)))
      (fun b => (b ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    have hpa' := Finset.mem_powersetCard.mp hpa
    have hpb' := Finset.mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hpa'.1 hx)).1, (Finset.mem_inter.mp (hpb'.1 hx)).1⟩
    have h2 : 2 ≤ (a ∩ b).card := hpa'.2 ▸ Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hsubU : H.biUnion (fun b => (b ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
    have hpb' := Finset.mem_powersetCard.mp hpb
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => (Finset.mem_inter.mp (hpb'.1 hx)).2, hpb'.2⟩
  calc ∑ b ∈ H, (b ∩ U).card.choose 2
      = ∑ b ∈ H, ((b ∩ U).powersetCard 2).card := by
        refine Finset.sum_congr rfl fun b _ => (Finset.card_powersetCard 2 (b ∩ U)).symm
    _ = (H.biUnion fun b => (b ∩ U).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.powersetCard 2).card := Finset.card_le_card hsubU
    _ = U.card.choose 2 := Finset.card_powersetCard 2 U

private lemma color_count {L M : S} {A : Assign} {c : Paint M 7} (hC : Core L M)
    (Y : B) (hY : Y.card = 6) (F : Finset I) (hF : 5 ≤ F.card)
    (hlarge : ((Triples M).attach.filter fun a => c a ∈ F).card ≤ 6 + F.card)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    4 ≤ ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : 6 ≤
      (∑ a ∈ T.filter (fun a => c a = i), (1 + f a)) +
        ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hb := (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    rw [hY] at hb
    refine hb.trans (Nat.add_le_add_right (sum_le_sum fun a _ => ?_) _)
    have h := (card_le_card (inter_subset_right : a.1 ∩ Y ⊆ Y)).trans_eq hY
    unfold f
    interval_cases (a.1 ∩ Y).card <;> decide
  have hall := sum_le_sum hc
  rw [sum_add_distrib, sum_group_colors, sum_group_colors, sum_add_distrib, sum_const,
    sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hall
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    hC.linear a (hC.subset (mem_filter.mp ha).1) b (hC.subset (mem_filter.mp hb).1) hn
  have hmass := sum_choose_two_inter_le hlin Y
  rw [hY] at hmass
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ 15 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change F.card * 6 ≤ _ at hall
  change (T.filter fun a => c a ∈ F).card ≤ 6 + F.card at hlarge
  change 4 ≤ ∑ p ∈ A.filter (fun p => p.2 ∈ F), w p
  omega

private lemma sum_inter_incidences {α : Type*} (P : Finset α) (Y : B) (f : α → B) :
    ∑ p ∈ P, (f p ∩ Y).card = ∑ y ∈ Y, (P.filter fun p => y ∈ f p).card := by
  simp only [card_filter]
  have heq (p : α) : (f p ∩ Y).card = ∑ y ∈ Y, if y ∈ f p then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y; simp [and_comm]
  simp only [heq, sum_comm (s := P) (t := Y)]

private lemma cross_count {M : S} (Y Z : B) :
    ∑ z ∈ Z, ((nb (Pairs M) z) ∩ Y).card =
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
  rw [sum_inter_incidences]
  apply sum_congr rfl
  intro y _
  congr 1
  ext z
  simp [mem_nb, pair_comm y z, and_comm]

private def remaining (M : S) (A : Assign) := Pairs M \ A.image Prod.fst

private lemma residual_split {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    PairDegree (remaining M A) x + ac A x = pd M x := by
  let F := (Pairs M).filter fun e => x ∈ e
  have he : F ∩ A.image Prod.fst = (ai A x).image Prod.fst := by
    ext e
    constructor
    · rintro h
      obtain ⟨hF,himg⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp himg
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_filter.mp hF).2⟩,rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have ⟨ha,hxp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hA.1 p ha).1,hxp⟩,mem_image.mpr ⟨p,ha,rfl⟩⟩
  have hc : (F ∩ A.image Prod.fst).card = ac A x := by
    rw [he]
    exact (card_image_of_injOn (by
      intro p hp q hq heq
      by_contra hne
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq)).trans rfl
  have hres : F \ A.image Prod.fst = (remaining M A).filter (fun e => x ∈ e) := by
    ext e
    simp only [F, remaining, mem_sdiff, mem_filter]
    tauto
  have h := card_sdiff_add_card_inter F (A.image Prod.fst)
  rw [hc, hres] at h
  exact h



private lemma all_hit {L M : S} (hC : Core L M) (hd : ∀ x, pd M x ≤ 6)
    {c : Paint M 7} (hc : Proper c)
    (hlarge : (Triples M).card ≤ 13)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) (hdx : pd M x = 6) : 0 < ac A x := by
  by_contra! hm0
  have h0 : ac A x = 0 := by omega
  have ht := d_bound hC x
  have hu : (used c A x).card ≤ 2 := by rw [used_card hc hA, h0]; omega
  let Y := nb (Pairs M) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = 6 := (nb_card (fun _ => pair2) x).trans hdx
  have hF : 5 ≤ F.card := by
    rw [show F.card = 7 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    have h := no_add hA hm hcard (mem_nb.mp hy) (unused_pair h0 (by simp))
    have hh : i ∈ used c A x ∪ used c A y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hh).resolve_left (hFx i hi)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ pd M z = 6 ∧ ac A z = 1 ∧
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧ ac D z = 0 ∧
          ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    have hxy := mem_pair_ne (mem_nb.mp hy)
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro eq
      exact unused_pair h0 (show x ∈ ({y,z} : B) by simp [eq]) (mem_image.mpr ⟨_,hp,rfl⟩)
    have hxyp : ({x,y} : B) ∈ Pairs M := mem_nb.mp hy
    have hf := unused_pair (e := {x,y}) h0 (by simp)
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) hxyp hf
    obtain ⟨hDcard, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hz5, hz1, hscore⟩ := high_single_of_miss hxz hdx h0 hDx hDz hrest (hm D hD)
    have hnot : z ∉ Y := by
      intro hz
      have hn := no_add_gt (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz) (unused_pair h0 (by simp))
      rw [used_card hc hA z, hz1] at hn
      have := d_bound hC z
      omega
    exact ⟨hxz.symm, hnot, hz5, hz1, D, hD, hscore, hDcard, by change ac D z + 1 = ac A z at hDz; omega, hrest⟩
  have hre (p : Entry) (hp : p ∈ P) : ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧
      p.1 = {y,z} ∧ pd M z = 6 ∧ ac A z = 1 := by
    obtain ⟨ha, hi, y, hy⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, _, he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    have ⟨hzx,hzY,hz5,hz1,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y, hyY, z, hzY, hzx, he, hz5, hz1⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZ (z : V) (hz : z ∈ Z) : z ≠ x ∧ z ∉ Y ∧ pd M z = 6 ∧ ac A z = 1 ∧
      ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧ ac D z = 0 ∧
        ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,hw,_,hep,_,_⟩ := hre p hp
    have heq : z = w := by
      have h := (mem_sdiff.mp hzp).1
      rw [hep] at h
      exact (show z = y ∨ z = w by simpa using h).resolve_left
        (fun eq => (mem_sdiff.mp hzp).2 (eq ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← hep] using ha)
  have hr (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_,_⟩ := hre p hp
    have he1 : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have he2 : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [he1,he2]
  have hZcard : Z.card = P.card := by
    dsimp only [Z]
    rw [card_biUnion]
    · rw [sum_congr rfl (fun p hp => (hr p hp).2)]
      simp
    · intro p hp q hq hn
      rw [Function.onFun, disjoint_left]
      intro z hzp hzq
      have hz := (hZ z (mem_biUnion.mpr ⟨p,hp,hzp⟩)).2.2.2.1
      exact hn (single_eq hz (mem_filter.mp hp).1 (mem_filter.mp hq).1
        (mem_sdiff.mp hzp).1 (mem_sdiff.mp hzq).1)
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F), (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        rw [sum_congr rfl (fun p hp => (hr p hp).1)]
        simp
  have hlargeF : ((Triples M).attach.filter fun a => c a ∈ F).card ≤ 6 + F.card := by
    let T := (Triples M).attach.filter fun a => x ∈ a.1
    let R := (Triples M).attach.filter fun a => c a ∈ F
    have hdis : Disjoint T R := disjoint_left.mpr fun a hat har =>
      hFx (c a) (mem_filter.mp har).2 (mem_union_left _ (mem_tc.mpr
        ⟨a, (mem_filter.mp hat).2, rfl⟩))
    have hb := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      T ∪ R ⊆ (Triples M).attach)
    rw [card_union_of_disjoint hdis, card_attach, show T.card = td M x from ti_card x] at hb
    change td M x + R.card ≤ (Triples M).card at hb
    change R.card ≤ 6 + F.card
    have hFsize : F.card + td M x = 7 := by
      have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
      simpa only [F, card_univ, Fintype.card_fin, used_card hc hA, h0, add_zero] using h
    omega
  have hm5 := color_count hC Y hY F hF hlargeF hcover
  rw [hsumP] at hm5
  have hZno (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) :
      w ∉ nb (Pairs M) z := by
    intro hzw
    have hne := mem_pair_ne (mem_nb.mp hzw)
    obtain ⟨hzx,_,hz5,_,D,hD,hscore,hDcard,hz0,hrest⟩ := hZ z hz
    obtain ⟨hwx,_,hw5,hw1,_⟩ := hZ w hw
    have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hscore.symm ▸ hm E hE
    have hc' (E : Assign) (hE : Valid c E) (hs : score M E = score M D) : E.card ≤ D.card :=
      hDcard.symm ▸ hcard E hE (hs.trans hscore)
    have h := no_add_gt (fun _ _ => no_add hD hm' hc') (mem_nb.mp hzw) (unused_pair hz0 (by simp))
    rw [used_card hc hD z, used_card hc hD w, hz0, hrest w hwx hne.symm, hw1] at h
    have := d_bound hC z
    have := d_bound hC w
    omega
  have hZout : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZ z hz).2.1 hy
  have hxout : x ∉ Y ∪ Z := by
    intro h
    rcases mem_union.mp h with h | h
    · exact not_self_nb x h
    · exact (hZ x h).1 rfl
  let E := remaining M A
  have h2 (e : B) (he : e ∈ E) : e.card = 2 := pair2 (mem_sdiff.mp he).1
  have hZE (z : V) (hz : z ∈ Z) : nb E z \ Y ⊆ univ \ insert x (Y ∪ Z) := by
    intro w hw
    obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
    have hwM := mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hwe)).1
    have hzx : w ≠ x := by
      rintro rfl
      apply (hZ z hz).2.1
      apply mem_nb.mpr
      rw [pair_comm]
      exact mem_nb.mp hwM
    have hwZ : w ∉ Z := fun hz' => hZno z w hz hz' hwM
    exact mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hwY, hwZ]⟩
  have hroom : ((univ : B) \ insert x (Y ∪ Z)).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hxout,
      card_union_of_disjoint hZout, hY, hZcard, card_univ, Fintype.card_fin]
    omega
  have hcross : ∑ z ∈ Z, ((nb E z) ∩ Y).card =
      ∑ y ∈ Y, ((nb E y) ∩ Z).card := by
    rw [sum_inter_incidences]
    apply sum_congr rfl
    intro y _
    congr 1
    ext z
    simp [mem_nb, pair_comm y z, and_comm]
  have hlower : ∑ _z ∈ Z, 4 ≤ ∑ z ∈ Z, ((nb E z) ∩ Y).card := by
    apply sum_le_sum
    intro z hz
    have hsplit := card_sdiff_add_card_inter (nb E z) Y
    rw [nb_card h2] at hsplit
    have hrest := (card_le_card (hZE z hz)).trans hroom
    have h := residual_split hA z
    obtain ⟨_, _, hd, ha, _⟩ := hZ z hz
    change PairDegree E z + ac A z = pd M z at h
    omega
  have hupper : ∑ y ∈ Y, ((nb E y) ∩ Z).card ≤ ∑ _y ∈ Y, 2 := by
    apply sum_le_sum
    intro y hy
    have hxy := mem_nb.mp hy
    have hE : x ∈ nb E y := mem_nb.mpr (by
      rw [pair_comm y x]
      exact mem_sdiff.mpr ⟨hxy, unused_pair h0 (by simp)⟩)
    have hsub : insert x (nb E y ∩ Z) ⊆ nb E y :=
      insert_subset_iff.mpr ⟨hE, inter_subset_left⟩
    have hins := card_le_card hsub
    rw [card_insert_of_notMem (fun hh => hxout (mem_union_right _ (mem_inter.mp hh).2)),
      nb_card h2] at hins
    have hu := no_add_gt (fun _ _ => no_add hA hm hcard) hxy (unused_pair h0 (by simp))
    rw [used_card hc hA, used_card hc hA, h0] at hu
    have hb := d_bound hC y
    have hs := residual_split hA y
    have hdy := hd y
    have htx := d_bound hC x
    change PairDegree E y + ac A y = pd M y at hs
    omega
  rw [sum_const, smul_eq_mul, hZcard] at hlower
  rw [sum_const, smul_eq_mul, hY] at hupper
  rw [hcross] at hlower
  omega

private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private lemma class_mem {A : Assign} {i : I} {e : B} : e ∈ classes A i ↔ (e,i) ∈ A := by
  constructor
  · intro he
    obtain ⟨⟨a,j⟩,hp,hpe⟩ := mem_image.mp he
    have hpi := (mem_filter.mp hp).2
    cases hpe
    cases hpi
    exact (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma absorbed_eq (A : Assign) : (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨(e,i),class_mem.mp hi,rfl⟩
  · intro h
    obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,class_mem.mpr ha⟩


/- A seven-color packing of the large blocks leaves a five-color pair problem. -/
set_option maxHeartbeats 800000 in
theorem absorbSeven {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ x, pairDegree M x ≤ 6)
    (c : Paint M 7) (hc : Proper c)
    (hlarge : (Triples M).card ≤ 13) :
    CanAbsorb M := by
  classical
  have hC : Core L M := ⟨hL, hM, QuadCore.subset hM, QuadFrame.linear hL⟩
  have hdeg (v : V) : pd M v ≤ 6 := by
    simpa only [pd, Pairs, PairDegree, filter_filter] using hd v
  obtain ⟨A, hA, hm, ha⟩ := best c
  have hres (x : V) : PairDegree (remaining M A) x ≤ 5 := by
    have h := residual_split hA x
    by_cases hx : pd M x = 6
    · have hhit := all_hit hC hdeg hc hlarge hA hm ha x hx
      omega
    · have hb := hdeg x
      omega
  have heq (v : V) : (SDiff.sdiff (M.filter (fun e : Block => e.card = 2 ∧ v ∈ e))
      (univ.biUnion (classes A))).card = PairDegree (remaining M A) v := by
    rw [absorbed_eq]
    congr 1
    ext e
    simp only [Pairs, remaining, mem_sdiff, mem_filter]
    tauto
  refine ⟨7, by decide, c, classes A, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    exact (hA.1 (e,i) (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 (e,i) (class_mem.mp he) (f,i) (class_mem.mp hf)
      (fun eq => hn (congrArg Prod.fst eq))).2 rfl
  · intro T e he
    exact (hA.1 (e,c T) (class_mem.mp he)).2 T rfl
  · intro x
    rw [heq]
    exact Nat.add_le_add_left (hres x) 7
  · intro W hW hn
    obtain ⟨x, hx⟩ := hn
    refine ⟨x, hx, ?_⟩
    rw [absorbed_eq]
    suffices h : (((pairs M) \ A.image Prod.fst).filter fun e => x ∈ e ∧ e ⊆ W) = ∅ by simp [h]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heR, hxe, heW⟩ := mem_filter.mp he
    obtain ⟨y, _, rfl⟩ := ends (pair2 (mem_sdiff.mp heR).1) hxe
    have hyp := (mem_sdiff.mp heR).1
    have hnot := (mem_sdiff.mp heR).2
    have h := no_add_gt (fun _ _ => no_add hA hm ha) hyp hnot
    rw [used_card hc hA, used_card hc hA] at h
    have hy := heW (show y ∈ ({x, y} : B) by simp)
    have hx5 := (mem_filter.mp (hW hx)).2
    have hy5 := (mem_filter.mp (hW hy)).2
    change 7 + (SDiff.sdiff (M.filter (fun e : Block => e.card = 2 ∧ x ∈ e))
      (univ.biUnion (classes A))).card = 12 at hx5
    change 7 + (SDiff.sdiff (M.filter (fun e : Block => e.card = 2 ∧ y ∈ e))
      (univ.biUnion (classes A))).card = 12 at hy5
    rw [heq] at hx5 hy5
    have hsx := residual_split hA x
    have hsy := residual_split hA y
    have hbx := d_bound hC x
    have hby := d_bound hC y
    have hdx := hdeg x
    have hdy := hdeg y
    omega

end E19QuadDegreeSix
namespace E19QuadSeven
open Finset
open scoped Classical
private abbrev Point := Fin 12
private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private def clearBit (x : Nat) : Nat := x &&& (x - 1)

private theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

private theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

private theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12
private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  change encode12 A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode12 (insert x A) = 2 ^ x.val ||| encode12 A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih




private def checkDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | a :: as, u => (a &&& u == 0) && checkDisjoint as (a ||| u)

private def Packing (xs : List Nat) (k : Nat) : Prop :=
  ∃ gs : List (List Nat), gs.length ≤ k ∧ gs.flatten.Perm xs ∧
    ∀ g ∈ gs, g.Pairwise (fun a b => a &&& b = 0)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : checkDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun n hn => (Nat.and_comm m n).trans (hsplit n hn).1, hs.2⟩⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact (hsplit n hn).2

private theorem pairwise_symmetric_mem {xs : List Nat}
    (h : xs.Pairwise (fun a b => a &&& b = 0)) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : a &&& b = 0 := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      rcases List.mem_cons.mp hb with eq | hb
      · exact (hab eq.symm).elim
      · exact hc _ hb
    · rcases List.mem_cons.mp hb with eq | hb
      · subst b
        exact (Nat.and_comm _ _).trans (hc _ ha)
      · exact ih hs ha hb

private theorem packing_exists_function {xs : List Nat} {k : Nat} (h : Packing xs k) (hk0 : 0 < k) :
    ∃ col : Nat → Fin k, (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a &&& b ≠ 0 → col a ≠ col b) := by
  obtain ⟨gs, hk, hp, hd⟩ := h
  have hw (a : Nat) (ha : a ∈ xs) : ∃ i : Fin gs.length, a ∈ gs.get i := by
    have ha' : a ∈ gs.flatten := hp.mem_iff.mpr ha
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp ha'
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact ⟨i, hi ▸ hag⟩
  let col (a : Nat) : Fin k :=
    if ha : a ∈ xs then ⟨(hw a ha).choose.val, (hw a ha).choose.isLt.trans_le hk⟩
    else ⟨0, by omega⟩
  refine ⟨col, ?_⟩
  intro a ha b hb hab hmeet he
  have he' : (hw a ha).choose = (hw b hb).choose := by
    apply Fin.ext
    simpa [col, ha, hb] using congrArg Fin.val he
  let i := (hw a ha).choose
  have ha' : a ∈ gs.get i := (hw a ha).choose_spec
  have hb' : b ∈ gs.get i := by
    dsimp only [i]; rw [he']; exact (hw b hb).choose_spec
  have hrel := hd (gs.get i) (List.get_mem _ _)
  exact hmeet (pairwise_symmetric_mem hrel ha' hb' hab)

private theorem lex_append {x y : List Nat} (hlen : x.length = y.length)
    (h : List.Lex (· < ·) x y) (a b : List Nat) :
    List.Lex (· < ·) (x ++ a) (y ++ b) := by
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact .cons (ih (by simpa using hlen))
  | rel h => exact .rel h

private def move (e : Point ≃ Point) (m : Nat) : Nat :=
  encode12 ((decode12 m).map e.toEmbedding)

private theorem decode_move (e : Point ≃ Point) (m : Nat) :
    decode12 (move e m) = (decode12 m).map e.toEmbedding :=
  decode12_encode12 _

private theorem move_bound (e : Point ≃ Point) (m : Nat) : move e m < 4096 :=
  encode12_lt _

private theorem move_size (e : Point ≃ Point) {m : Nat} (hm : m < 4096) :
    count12 (move e m) = count12 m := by
  have h := count12_encode12 (decode12 m)
  rw [encode12_decode12 hm] at h
  rw [move, count12_encode12, card_map, h]

private theorem move_comp (e f : Point ≃ Point) (m : Nat) :
    move f (move e m) = move (e.trans f) m := by
  unfold move
  rw [decode12_encode12, map_map]
  rfl

private def sameRows (p : List Nat) : Nat :=
  p.foldr (fun b eq => eq &&& (2047 ^^^ (b ^^^ (b >>> 1)))) 2047

private def badRows (eq c : Nat) : Nat := eq &&& c &&& (2047 ^^^ (c >>> 1))

private theorem sameRows_bit (p : List Nat) (j : Nat) :
    (sameRows p).testBit j = true ↔
      j < 11 ∧ ∀ a ∈ p, a.testBit j = a.testBit (j+1) := by
  induction p with
  | nil =>
    change (2^11-1).testBit j = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp
  | cons a as ih =>
    change (sameRows as &&& (2047 ^^^ (a ^^^ (a >>> 1)))).testBit j = true ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1 j, List.mem_cons]
    constructor
    · rintro ⟨⟨hj, ht⟩, he⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj] at he
      refine ⟨hj, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · cases ha : b.testBit j <;> cases hb : b.testBit (j+1) <;> simp_all
      · exact ht _ hb
    · rintro ⟨hj, ht⟩
      refine ⟨⟨hj, fun b hb => ht b (Or.inr hb)⟩, ?_⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, ht a (Or.inl rfl)]
      simp

private theorem encode_sum (A : Block) : encode12 A = ∑ i ∈ A, 2^i.val := by
  have he : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  rw [← Finset.sum_image (f := fun j : Nat => 2^j)
    (fun _ _ _ _ he => Fin.val_injective he), ← he]
  rw [List.sum_toFinset _ Nat.bitIndices_nodup]
  exact (Nat.sum_map_two_pow_bitIndices _).symm

private theorem move_swap_fixed (m : Nat) (hm : m < 4096) (i j : Point)
    (he : m.testBit i.val = m.testBit j.val) : move (Equiv.swap i j) m = m := by
  have hset : (decode12 m).map (Equiv.swap i j).toEmbedding = decode12 m := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    simp only [decode12, mem_filter, mem_univ, true_and]
    by_cases hi : v = i
    · subst v; simp [he]
    · by_cases hj : v = j
      · subst v; simp [hi, he]
      · simp [hi, hj]
  rw [move, hset, encode12_decode12 hm]

private theorem move_swap_increase (m : Nat) (hm : m < 4096) (i j : Point) (hij : i < j)
    (hi : m.testBit i.val = true) (hj : m.testBit j.val = false) :
    m < move (Equiv.swap i j) m := by
  let S := decode12 m
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hj' : j ∉ S := by simp [S, decode12, hj]
  have hS : insert i (S.erase i) = S := insert_erase hi'
  have hf : (S.erase i).map (Equiv.swap i j).toEmbedding = S.erase i := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    by_cases hvi : v = i
    · subst v; simp [hj']
    · by_cases hvj : v = j
      · subst v; simp [hvi, hj']
      · simp [hvi, hvj]
  have hswap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
    rw [← hS, Finset.map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    rw [hS, hf]
  nth_rw 1 [← encode12_decode12 hm]
  change encode12 S < encode12 (S.map (Equiv.swap i j).toEmbedding)
  rw [hswap, encode_sum S, encode_sum (insert j (S.erase i)),
    Finset.sum_insert (fun hjS => hj' (mem_erase.mp hjS).2)]
  have hlhs : (∑ v ∈ S, 2^v.val) = 2^i.val + ∑ v ∈ S.erase i, 2^v.val := by
    have hsum := Finset.sum_insert (f := fun v : Point => 2^v.val) (Finset.notMem_erase i S)
    rwa [hS] at hsum
  rw [hlhs]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) hij) _


private def RowMax (cs : List Nat) : Prop :=
  ∀ e : Equiv.Perm Point, ¬ List.Lex (· < ·) cs (cs.map (move e))

private theorem rowMax_prefix (cs tail : List Nat) (h : RowMax (cs ++ tail)) : RowMax cs := by
  intro e ht
  apply h e
  rw [List.map_append]
  exact lex_append (by simp) ht _ _

private theorem exists_rowMax (xs : List Nat) :
    ∃ e : Equiv.Perm Point, RowMax (xs.map (move e)) := by
  obtain ⟨e, _, he⟩ := exists_max_image (univ : Finset (Equiv.Perm Point))
    (fun e => xs.map (move e)) ⟨Equiv.refl _, mem_univ _⟩
  refine ⟨e, fun f hf => ?_⟩
  have hm := he (e.trans f) (mem_univ _)
  rw [List.map_map, show (move f ∘ move e) = move (e.trans f) by funext a; exact move_comp e f a] at hf
  exact (not_lt_of_ge hm) hf

private theorem badRows_zero {p : List Nat} {c : Nat}
    (h : RowMax (p ++ [c])) (hp : ∀ a ∈ p ++ [c], a < 4096) :
    badRows (sameRows p) c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (0 : Nat).testBit j = false from Nat.zero_testBit _]
  apply Bool.eq_false_iff.mpr
  intro hbits
  rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_comm 1 j] at hbits
  have hparts := (Bool.and_eq_true _ _).mp hbits
  have hflip := hparts.2
  have hparts' := (Bool.and_eq_true _ _).mp hparts.1
  obtain ⟨hj, hpre⟩ := (sameRows_bit p j).mp hparts'.1
  have hc := hparts'.2
  rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at hflip
  have hc' : c.testBit (j+1) = false := by cases he : c.testBit (j+1) <;> simp_all
  let x : Point := ⟨j, by omega⟩
  let y : Point := ⟨j+1, by omega⟩
  let e := Equiv.swap x y
  have he : p.map (move e) = p :=
    (List.map_congr_left (fun a ha =>
      move_swap_fixed a (hp _ (List.mem_append_left _ ha)) x y (hpre a ha))).trans (List.map_id _)
  have hb : c < 4096 := hp c (by simp)
  have hlt : c < move e c := move_swap_increase c hb x y (by change j < j+1; omega) hc hc'
  apply h e
  simp only [List.map_append, List.map_cons, List.map_nil, he]
  exact List.Lex.append_left _ (List.Lex.rel hlt) p

private def pop (m : Nat) : Nat :=
  let s := m - ((m >>> 1) &&& 1365)
  let t := (s &&& 819) + ((s >>> 2) &&& 819)
  let u := (t + (t >>> 4)) &&& 3855
  (u + (u >>> 8)) &&& 31

private def pool : List Nat :=
  (List.range 4096).filter fun a => pop a == 3 || pop a == 4

private def canMeet (roles : Nat × Nat) (a b : Nat) : Bool :=
  let z := a &&& b
  clearBit z == 0 && (roles.1 == 0 || roles.2 == 0 || roles.1 == roles.2 || z != 0)

private def localDegree (pre : List (Nat × Nat)) (a : Nat) : Nat :=
  (pre.filter fun b => a &&& b.2 != 0).length

private def quadCount (pre : List (Nat × Nat)) : Nat :=
  (pre.filter fun b => pop b.2 == 4).length

private def allowed (m r role : Nat) (pre : List (Nat × Nat)) (b : Nat) : Bool :=
  badRows (sameRows (pre.map Prod.snd)) b == 0 &&
  decide (2*m + 3*(quadCount pre + if pop b == 4 then 1 else 0) ≤ 30) &&
  decide (7 ≤ localDegree pre b + r) &&
  pre.all (fun a => canMeet (a.1,role) a.2 b &&
    decide (8 ≤ localDegree pre a.2 + r + if a.2 &&& b != 0 then 1 else 0))

private def completed (m : Nat) (ps : List (Nat × Nat)) : Bool :=
  if quadCount ps == 0 then decide (2*m + 5 ≤ 30) else true

private def goodPack (cs : List Nat) (gs : List (List Nat)) : Bool :=
  decide (gs.length ≤ 7) && gs.flatten.isPerm cs &&
  gs.all (fun g => checkDisjoint g 0)

private def tryPaint (rs : List Nat) (gs : List (List Nat)) (out : List (List Nat))
    (goal : List Nat) (rec : List (List Nat) → Bool) (a : Nat) : Bool :=
  match gs with
  | [] => decide (out.length < 7) && rec ([a] :: out)
  | g :: gs =>
    (g.all (fun b => b &&& a == 0) && rec (out ++ (a :: g) :: gs)) ||
      tryPaint rs gs (out ++ [g]) goal rec a

private def paint (goal : List Nat) : List Nat → List (List Nat) → Bool
  | [], gs => goodPack goal gs
  | a :: as, gs => tryPaint as gs [] goal (paint goal as) a


private def pointsMask : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
private def fullMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def pointMask (i : Nat) : Nat := pointsMask[i]?.getD 0

private def poolMask : Nat := 0x100000000000000000000000000000001000000000000000100000001000101170000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177e0000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177e000000000000000100000001000101170000000100010117000101170117177e0000000100010117000101170117177e000101170117177e0117177e177e7ee80000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177e000000000000000100000001000101170000000100010117000101170117177e0000000100010117000101170117177e000101170117177e0117177e177e7ee8000000000000000100000001000101170000000100010117000101170117177e0000000100010117000101170117177e000101170117177e0117177e177e7ee80000000100010117000101170117177e000101170117177e0117177e177e7ee8000101170117177e0117177e177e7ee80117177e177e7ee8177e7ee87ee8e880

private def meetsMask (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => pointMask i ||| acc) 0

private def incompatibleMask (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => acc |||
    (pointMask i &&& ((a >>> (i+1)) <<< (i+1)).bitIndices.foldr
      (fun j acc => pointMask j ||| acc) 0)) 0

private def rowsMask (eq : Nat) : Nat :=
  eq.bitIndices.foldr (fun i acc => acc |||
    (pointMask i &&& (fullMask ^^^ pointMask (i+1)))) 0

private def mustMeet (_m r role : Nat) (pre : List (Nat × Nat)) (a : Nat × Nat) : Bool :=
  (a.1 != 0 && role != 0 && a.1 != role) ||
    decide (localDegree pre a.2 + r < 8)

private def shortlistMask (m r role : Nat) (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc =>
    let acc := acc &&& (fullMask ^^^ incompatibleMask a.2)
    if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc)
    (poolMask &&& (fullMask ^^^ rowsMask (sameRows (pre.map Prod.snd))))

private def bitList : Nat → Nat → Nat → List Nat
  | 0, b, offset => if b.testBit 0 then [offset] else []
  | k+1, b, offset =>
    if b == 0 then [] else
    let s := 2^k
    bitList k (b &&& ((1 <<< s)-1)) offset ++ bitList k (b >>> s) (offset+s)

private def orderClass (r : Nat) : Nat := if 16 < r then 17 else r

private def orderCandidate (role : Nat) (pre : List (Nat × Nat)) (b : Nat) : Bool :=
  pre.all fun a => orderClass a.1 != orderClass role || decide (b ≤ a.2)

private def scan (m : Nat) : List Nat → List (Nat × Nat) → Bool
  | [], pre => !completed m pre || paint (pre.map Prod.snd) (pre.map Prod.snd) []
  | role :: tail, pre =>
    (bitList 12 (shortlistMask m tail.length role pre) 0).all fun b => !(allowed m tail.length role pre b && orderCandidate role pre b) ||
      scan m tail (pre ++ [(role,b)])

private theorem bitList_complete {k b offset i : Nat} (hi : i < 2^k)
    (hb : b.testBit i = true) : offset + i ∈ bitList k b offset := by
  induction k generalizing b offset i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    simp [bitList, hb]
  | succ k ih =>
    have hn : b ≠ 0 := by rintro rfl; simp at hb
    simp only [bitList, beq_iff_eq, if_neg hn, List.mem_append]
    by_cases h : i < 2^k
    · left
      apply ih h
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hb, decide_eq_true h]
      rfl
    · right
      have he : offset + i = (offset + 2^k) + (i - 2^k) := by omega
      rw [he]
      apply ih (by rw [pow_succ] at hi; omega)
      rw [Nat.testBit_shiftRight, Nat.add_comm (2^k), Nat.sub_add_cancel (Nat.le_of_not_gt h)]
      exact hb

private theorem fullMask_eq : fullMask = 2^4096 - 1 := by
  have h : fullMask = (1 <<< 4096) - 1 := by decide +kernel
  rw [h, Nat.shiftLeft_eq, one_mul]

private theorem paint_sound {cs rs : List Nat} {gs : List (List Nat)}
    (h : paint cs rs gs = true) : Packing cs 7 := by
  induction rs generalizing gs with
  | nil =>
    simp only [paint, goodPack, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
    exact ⟨gs, h.1.1, h.1.2, fun g hg => (disjoint_of_check g 0 (List.all_eq_true.mp h.2 _ hg)).2⟩
  | cons a as ih =>
    have aux (xs out : List (List Nat)) (h : tryPaint as xs out cs (paint cs as) a = true) :
        Packing cs 7 := by
      induction xs generalizing out with
      | nil =>
        exact ih ((Bool.and_eq_true_iff.mp h).2)
      | cons g gs hg =>
        change (_ && _ || _) = true at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact ih ((Bool.and_eq_true_iff.mp h).2)
        · exact hg _ h
    exact aux gs [] h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk0 :
    (    (List.range 4096).all (fun a => pop a == count12 a) = true) ∧
    (    (List.range 12).all (fun i => (List.range 4096).all
      (fun b => (pointMask i).testBit b == b.testBit i)) = true) ∧
    (    (List.range 4096).all (fun b =>
      poolMask.testBit b == (pop b == 3 || pop b == 4)) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private theorem finite_pop :     (List.range 4096).all (fun a => pop a == count12 a) = true := grpChk0.1
private theorem pointMask_checked :     (List.range 12).all (fun i => (List.range 4096).all
      (fun b => (pointMask i).testBit b == b.testBit i)) = true := grpChk0.2.1
private theorem poolMask_checked :     (List.range 4096).all (fun b =>
      poolMask.testBit b == (pop b == 3 || pop b == 4)) = true := grpChk0.2.2
private theorem pop_eq {a : Nat} (ha : a < 4096) : pop a = count12 a :=
  beq_iff_eq.mp (List.all_eq_true.mp finite_pop a (List.mem_range.mpr ha))

private theorem pointMask_bit {i b : Nat} (hi : i < 12) (hb : b < 4096) :
    (pointMask i).testBit b = b.testBit i :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pointMask_checked i (List.mem_range.mpr hi)) b (List.mem_range.mpr hb))

private theorem meetsMask_bit {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (h : a &&& b ≠ 0) : (meetsMask a).testBit b = true := by
  have h0 : ∃ i, (a &&& b).testBit i = true := by
    by_contra! hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    simpa using hn i
  obtain ⟨i, hi⟩ := h0
  obtain ⟨hai, hbi⟩ := Bool.and_eq_true_iff.mp (by rwa [Nat.testBit_and] at hi)
  have hilt : i < 12 := by
    by_contra! hh
    have hlt := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
    rw [Nat.testBit_lt_two_pow hlt] at hai
    exact Bool.noConfusion hai
  have step (xs : List Nat) (hm : i ∈ xs) :
      (xs.foldr (fun j acc => pointMask j ||| acc) 0).testBit b = true := by
    induction xs with
    | nil => exact (List.not_mem_nil hm).elim
    | cons j js ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff]
      rcases List.mem_cons.mp hm with rfl | hx
      · exact Or.inl ((pointMask_bit hilt hb).trans hbi)
      · exact Or.inr (ih hx)
  exact step _ (Nat.mem_bitIndices.mpr hai)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private theorem shortlist_complete {m r role : Nat} {pre : List (Nat × Nat)} {b : Nat}
    (hb : b ∈ pool) (h : allowed m r role pre b = true)
    (hp : ∀ a ∈ pre, a.2 < 4096) :
    b ∈ bitList 12 (shortlistMask m r role pre) 0 := by
  have hbl := List.mem_range.mp (List.mem_filter.mp hb).1
  have hmem := List.mem_filter.mp hb
  have hp0 := beq_iff_eq.mp (List.all_eq_true.mp poolMask_checked b hmem.1)
  have hpool : poolMask.testBit b = true := hp0.trans hmem.2
  suffices ht : 0 + b ∈ bitList 12 (shortlistMask m r role pre) 0 by simpa only [zero_add] using ht
  apply bitList_complete (k := 12) hbl
  unfold allowed at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  have hrow := h.1.1.1
  have hpair := h.2
  have hon : fullMask.testBit b = true := by
    rw [fullMask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hbl]
  have hl (xs : List Nat) (hxs : ∀ i ∈ xs, i < 12) :
      (xs.foldr (fun i acc => pointMask i ||| acc) 0).testBit b = true →
        ∃ i ∈ xs, b.testBit i = true := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff]
      rintro (hh | hh)
      · exact ⟨i, by simp, (pointMask_bit (hxs i (by simp)) hbl).symm.trans hh⟩
      · obtain ⟨j,hj,hb⟩ := ih (fun j hj => hxs j (by simp [hj])) hh
        exact ⟨j,by simp [hj],hb⟩
  have hf (xs : List Nat) (f : Nat → Nat) :
      (xs.foldr (fun i acc => acc ||| f i) 0).testBit b = true → ∃ i ∈ xs, (f i).testBit b = true := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff]
      rintro (hh | hh)
      · obtain ⟨j,hj,hb⟩ := ih hh
        exact ⟨j,by simp [hj],hb⟩
      · exact ⟨i,by simp,hh⟩
  have hmask (a : Nat × Nat) (ha : a ∈ pre) : (incompatibleMask a.2).testBit b = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, hi, hit⟩ := hf _ _ ht
    have haib := Nat.mem_bitIndices.mp hi
    have hilt : i < 12 := by
      by_contra! hh
      rw [Nat.testBit_lt_two_pow ((hp a ha).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hh))] at haib
      exact Bool.noConfusion haib
    simp only [Nat.testBit_and, Bool.and_eq_true] at hit
    have hbit (j : Nat) (hj : j ∈ ((a.2 >>> (i+1)) <<< (i+1)).bitIndices) :
        i < j ∧ a.2.testBit j = true := by
      have ht := Nat.mem_bitIndices.mp hj
      rw [Nat.testBit_shiftLeft] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rw [Nat.testBit_shiftRight, Nat.add_comm (i+1), Nat.sub_add_cancel ht.1] at ht
      exact ⟨by omega, ht.2⟩
    have hjlt (j : Nat) (hj : j ∈ ((a.2 >>> (i+1)) <<< (i+1)).bitIndices) : j < 12 := by
      have ht := (hbit j hj).2
      by_contra! hh
      rw [Nat.testBit_lt_two_pow ((hp a ha).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hh))] at ht
      exact Bool.noConfusion ht
    obtain ⟨j,hj,hbj⟩ := hl _ hjlt hit.2
    have hbi := (pointMask_bit hilt hbl).symm.trans hit.1
    have hI : i ∈ (a.2 &&& b).bitIndices := Nat.mem_bitIndices.mpr (by simp [Nat.testBit_and, haib, hbi])
    have hJ : j ∈ (a.2 &&& b).bitIndices := Nat.mem_bitIndices.mpr (by simp [Nat.testBit_and, (hbit j hj).2, hbj])
    have hcard : 2 ≤ count12 (a.2 &&& b) := by
      have h := Finset.card_le_card (show ({i,j} : Finset Nat) ⊆ (a.2 &&& b).bitIndices.toFinset by
        intro k hk; rcases mem_insert.mp hk with rfl | hk
        · exact List.mem_toFinset.mpr hI
        · obtain rfl := mem_singleton.mp hk; exact List.mem_toFinset.mpr hJ)
      simpa [card_pair (ne_of_lt (hbit j hj).1), count12, List.card_toFinset,
        List.dedup_eq_self.mpr Nat.bitIndices_nodup] using h
    have hp' := (Bool.and_eq_true_iff.mp (hpair a ha).1).1
    have := (clearBit_zero_iff _).mp hp'
    omega
  have hr : (rowsMask (sameRows (pre.map Prod.snd))).testBit b = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, hi, hit⟩ := hf _ _ ht
    have hsi := Nat.mem_bitIndices.mp hi
    have hi11 := ((sameRows_bit _ _).mp hsi).1
    simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, hon,
      pointMask_bit (show i < 12 by omega) hbl,
      pointMask_bit (show i+1 < 12 by omega) hbl] at hit
    have hb0 : b.testBit (i+1) = false := by
      have ht' := hit.2
      cases he : b.testBit (i+1)
      · rfl
      · rw [he] at ht'
        exact Bool.noConfusion ht'
    have hcap : (2047 : Nat).testBit i = true := by
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hi11]
    have hbad : (badRows (sameRows (pre.map Prod.snd)) b).testBit i = true := by
      rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        Nat.add_comm 1 i, hsi, hit.1, hcap, hb0]
      rfl
    rw [hrow, Nat.zero_testBit] at hbad
    exact Bool.noConfusion hbad
  have hx (a : Nat × Nat) (ha : a ∈ pre) :
      mustMeet m r role pre a = true → (meetsMask a.2).testBit b = true := by
    intro ht
    apply meetsMask_bit (hp a ha) hbl
    intro hz
    obtain ⟨hy,hz'⟩ := hpair a ha
    simp only [mustMeet, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨h1,h2⟩,h3⟩ | h
    · simp [canMeet,h1,h2,h3,hz] at hy
    · simp [hz] at hz'
      omega
  unfold shortlistMask
  have hfold (xs : List (Nat × Nat)) (hs : ∀ a ∈ xs, a ∈ pre) :
      (xs.foldr (fun a acc =>
        let acc := acc &&& (fullMask ^^^ incompatibleMask a.2)
        if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc)
        (poolMask &&& (fullMask ^^^ rowsMask (sameRows (pre.map Prod.snd))))).testBit b = true := by
    induction xs with
    | nil => simp [Nat.testBit_and, Nat.testBit_xor, hpool, hon, hr]
    | cons a xs ih =>
      have hf := ih (fun z hz => hs z (by simp [hz]))
      have hm := hmask a (hs a (by simp))
      have ht := hx a (hs a (by simp))
      simp only [List.foldr_cons]
      split_ifs with h
      · simp [Nat.testBit_and, Nat.testBit_xor, hon, hm, hf, ht h]
      · simp [Nat.testBit_and, Nat.testBit_xor, hon, hm, hf]
  exact hfold pre (fun _ => id)



private structure Shape (m : Nat) (all : List (Nat × Nat)) : Prop where
  length : all.length = m
  bound : ∀ a ∈ all, a.2 < 4096
  sizes : ∀ a ∈ all, count12 a.2 = 3 ∨ count12 a.2 = 4
  pairs : all.Pairwise (fun a b => canMeet (a.1, b.1) a.2 b.2 = true)
  ordered : all.Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2)
  degrees : ∀ a ∈ all, 8 ≤ localDegree all a.2
  budget : 2*m + 3*quadCount all ≤ 30
  finish : completed m all = true

private theorem allowed_true {m : Nat} {pre post : List (Nat × Nat)} {a : Nat × Nat}
    (h : Shape m (pre ++ a :: post)) (hr : RowMax ((pre ++ [a]).map Prod.snd)) :
    allowed m post.length a.1 pre a.2 = true := by
  have ha : a ∈ pre ++ a :: post := by simp
  have hb := h.bound a ha
  have hnod : ∀ p ∈ pre, canMeet (p.1,a.1) p.2 a.2 = true := by
    have hp := List.pairwise_append.mp h.pairs
    exact fun p hp' => hp.2.2 _ hp' _ (by simp)
  have hrow := badRows_zero (p := pre.map Prod.snd) (c := a.2)
    (by simpa using hr) (by
      intro b hb'
      have hm : b ∈ (pre ++ [a]).map Prod.snd := by simpa only [List.map_append,List.map_cons,List.map_nil] using hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact h.bound x (by simp only [List.mem_append, List.mem_singleton, List.mem_cons] at *; tauto))
  have hcost := h.budget
  simp only [quadCount, List.filter_append, List.filter_cons, List.length_append] at hcost
  have hbudget : 2*m + 3*(quadCount pre + if pop a.2 == 4 then 1 else 0) ≤ 30 := by
    unfold quadCount
    split_ifs at hcost ⊢ <;> simp_all <;> omega
  have hnonzero : a.2 &&& a.2 != 0 := by
    rw [Nat.and_self]
    have hs := h.sizes _ ha
    apply bne_iff_ne.mpr
    intro h
    simp [h, count12] at hs
  have hdeg (p : Nat × Nat) (hp : p ∈ pre ++ a :: post) :
      8 ≤ localDegree pre p.2 + post.length + if p.2 &&& a.2 != 0 then 1 else 0 := by
    have hbd := h.degrees p hp
    have hn := List.length_filter_le (fun b : Nat × Nat => p.2 &&& b.2 != 0) post
    simp only [localDegree, List.filter_append, List.filter_cons, List.length_append] at hbd ⊢
    split_ifs at hbd ⊢ <;> simp_all <;> omega
  have hadeg := hdeg a ha
  rw [if_pos (show (a.2 &&& a.2 != 0) = true from hnonzero)] at hadeg
  simp only [allowed, hrow, beq_self_eq_true, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨⟨hbudget, by omega⟩, fun p hp => ⟨hnod p hp, hdeg p (by simp [hp])⟩⟩

set_option maxHeartbeats 900000 in
private theorem scan_sound {m : Nat} {pre post : List (Nat × Nat)}
    (h : Shape m (pre ++ post)) (hr : RowMax ((pre ++ post).map Prod.snd))
    (hs : scan m (post.map Prod.fst) pre = true) :
    Packing ((pre ++ post).map Prod.snd) 7 := by
  induction post generalizing pre with
  | nil =>
    simp only [List.append_nil, List.map_nil, scan] at hs h ⊢
    rw [h.finish, Bool.not_true, Bool.false_or] at hs
    exact paint_sound hs
  | cons a as ih =>
    have ha : a ∈ pre ++ a :: as := by simp
    have hab := h.bound a ha
    have hpool : a.2 ∈ pool := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hab, ?_⟩
      rw [pop_eq hab]
      simpa using h.sizes a ha
    have hr' : RowMax ((pre ++ [a]).map Prod.snd) := by
      apply rowMax_prefix _ (as.map Prod.snd)
      simpa only [← List.map_append, List.append_assoc, List.singleton_append] using hr
    have hok := allowed_true h hr'
    change ((bitList 12 (shortlistMask m (as.map Prod.fst).length a.1 pre) 0).all fun b => !(allowed m (as.map Prod.fst).length a.1 pre b && orderCandidate a.1 pre b) ||
      scan m (as.map Prod.fst) (pre ++ [(a.1,b)])) = true at hs
    have ho : orderCandidate a.1 pre a.2 = true := by
      apply List.all_eq_true.mpr
      intro p hp
      by_cases hsame : orderClass p.1 = orderClass a.1
      · have hle := (List.pairwise_append.mp h.ordered).2.2 p hp a (by simp) hsame
        simp [hsame, hle]
      · simp [hsame]
    have hp := shortlist_complete hpool hok (fun b hb => h.bound b (by simp [hb]))
    have hh := List.all_eq_true.mp hs _ (by simpa using hp)
    rw [List.length_map, hok, ho, Bool.and_self, Bool.not_true, Bool.false_or] at hh
    have heq : (pre ++ [a]) ++ as = pre ++ a :: as := by simp
    rw [← heq] at h hr ⊢
    exact ih h hr (by simpa using hh)



private def keys (ss : List Nat) : List (Nat × Nat) :=
  (ss.zipIdx.flatMap fun (s, i) => (List.range s).map fun j => (j, i)).mergeSort
    (fun a b => a.1 * 16 + a.2 ≤ b.1 * 16 + b.2)

private def groupRole (ss : List Nat) (i : Nat) : Nat :=
  if ss[i]?.getD 0 = 1 then i+17 else i+1

private theorem groupRole_positive (ss : List Nat) (i : Nat) : groupRole ss i ≠ 0 := by
  unfold groupRole
  split <;> omega

private theorem groupRole_inj {ss : List Nat} {i j : Nat} (hi : i < 16) (hj : j < 16)
    (he : groupRole ss i = groupRole ss j) : i = j := by
  by_cases h₁ : ss[i]?.getD 0 = 1 <;> by_cases h₂ : ss[j]?.getD 0 = 1 <;>
    simp [groupRole, h₁, h₂] at he <;> omega

private theorem groupRole_high {ss : List Nat} {i : Nat} (hi : i < 16)
    (hh : 16 < groupRole ss i) : ss[i]?.getD 0 = 1 := by
  unfold groupRole at hh
  split at hh <;> omega

private def roles (m n : Nat) (ss : List Nat) : List Nat :=
  (keys ss).map (fun p => groupRole ss p.2) ++ List.replicate (m - n) 0

private def parts (n lo : Nat) : Nat → List (List Nat)
  | 0 => if n = 0 then [[]] else []
  | k+1 => ((List.range (n+1)).filter fun x => lo ≤ x && x % 2 == 1).flatMap
      fun x => (parts (n-x) x k).map (x :: ·)

private theorem mem_parts {s : List Nat} {lo : Nat}
    (hs : s.Pairwise (· ≤ ·)) (ho : ∀ a ∈ s, a % 2 = 1) (hl : ∀ a ∈ s, lo ≤ a) :
    s ∈ parts s.sum lo s.length := by
  induction s generalizing lo with
  | nil => simp [parts]
  | cons a s ih =>
    simp only [List.sum_cons, List.length_cons, parts, List.mem_flatMap]
    refine ⟨a, ?_, ?_⟩
    · simp [List.mem_filter, ho a (by simp), hl a (by simp)]
    · rw [Nat.add_sub_cancel_left]
      exact List.mem_map.mpr ⟨s, ih (List.pairwise_cons.mp hs).2
        (fun b hb => ho b (by simp [hb])) (List.pairwise_cons.mp hs).1, rfl⟩



open Finset
open scoped Classical

lemma coloring_of_disjoint_matching {n C : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * C)
    (L R : Fin (K.card - C) → Finset (Fin n))
    (hLmem : ∀ i, L i ∈ K) (hRmem : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRne : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin C, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ C
  · let e : {A // A ∈ K} ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun A => Fin.castLE hKn (e A), fun A B hne _ hceq => ?_⟩
    exact hne (e.injective (Fin.castLE_injective hKn hceq))
  · let m := K.card - C
    have hm_le : m ≤ C := by omega
    let ML : Finset (Finset (Fin n)) := Finset.univ.image L
    let MR : Finset (Finset (Fin n)) := Finset.univ.image R
    have hML_card : ML.card = m := by
      rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
    have hMR_card : MR.card = m := by
      rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin]
    have hML_sub : ML ⊆ K := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hLmem i
    have hMR_sub : MR ⊆ K := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hRmem i
    have hMLR_disj : Disjoint ML MR := by
      rw [Finset.disjoint_left]
      intro A hAL hAR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hAL
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hAR
      exact hLRne i j hEq.symm
    let Rest : Finset (Finset (Fin n)) := K \ (ML ∪ MR)
    have hRest_card : Rest.card = C - m := by
      have hsub : ML ∪ MR ⊆ K := Finset.union_subset hML_sub hMR_sub
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hMLR_disj, hML_card, hMR_card]
      omega
    let eR : {A // A ∈ Rest} ≃ Fin (C - m) := Fintype.equivFinOfCardEq (by simp [hRest_card])
    let c : {A // A ∈ K} → Fin C := fun A =>
      if hL : ∃ i : Fin m, L i = A.1 then ⟨hL.choose.1, by have := hL.choose.isLt; omega⟩
      else if hR : ∃ i : Fin m, R i = A.1 then ⟨hR.choose.1, by have := hR.choose.isLt; omega⟩
      else
        have hmem : A.1 ∈ Rest := by
          refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
          intro hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
            exact hL ⟨i, hi⟩
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
            exact hR ⟨i, hi⟩
        ⟨m + (eR ⟨A.1, hmem⟩).1, by have := (eR ⟨A.1, hmem⟩).isLt; omega⟩
    refine ⟨c, fun A B hAB hne_inter hcEq => ?_⟩
    have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hnot_disj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hne_inter
    by_cases hAL : ∃ i : Fin m, L i = A.1
    · have hcA : (c A).1 = hAL.choose.1 := by simp only [c, dif_pos hAL]
      have hAL_eq : L hAL.choose = A.1 := hAL.choose_spec
      by_cases hBL : ∃ j : Fin m, L j = B.1
      · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
        have hi_eq : hAL.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
        exact hAB_val (hAL_eq.symm.trans (congrArg L hi_eq |>.trans hBL.choose_spec))
      · by_cases hBR : ∃ j : Fin m, R j = B.1
        · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
          have hi_eq : hAL.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          have hd := hdisj hAL.choose
          rw [hAL_eq, hi_eq, hBR.choose_spec] at hd
          exact hnot_disj hd
        · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
          have hlt := hAL.choose.isLt
          have := congrArg Fin.val hcEq
          omega
    · by_cases hAR : ∃ i : Fin m, R i = A.1
      · have hcA : (c A).1 = hAR.choose.1 := by simp only [c, dif_neg hAL, dif_pos hAR]
        have hAR_eq : R hAR.choose = A.1 := hAR.choose_spec
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hi_eq : hAR.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          have hd := (hdisj hBL.choose).symm
          rw [← hi_eq, hAR_eq, hi_eq, hBL.choose_spec] at hd
          exact hnot_disj hd
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hi_eq : hAR.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
            exact hAB_val (hAR_eq.symm.trans (congrArg R hi_eq |>.trans hBR.choose_spec))
          · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
            have hlt := hAR.choose.isLt
            have := congrArg Fin.val hcEq
            omega
      · have hcA_ge : m ≤ (c A).1 := by simp only [c, dif_neg hAL, dif_neg hAR]; omega
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hlt := hBL.choose.isLt
          have := congrArg Fin.val hcEq
          omega
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hlt := hBR.choose.isLt
            have := congrArg Fin.val hcEq
            omega
          · have hArest : A.1 ∈ Rest := by
              refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
              intro hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hAL ⟨i, hi⟩
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hAR ⟨i, hi⟩
            have hBrest : B.1 ∈ Rest := by
              refine Finset.mem_sdiff.mpr ⟨B.2, ?_⟩
              intro hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hBL ⟨i, hi⟩
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hBR ⟨i, hi⟩
            have hcA_eq : (c A).1 = m + (eR ⟨A.1, hArest⟩).1 := by simp only [c, dif_neg hAL, dif_neg hAR]
            have hcB_eq : (c B).1 = m + (eR ⟨B.1, hBrest⟩).1 := by simp only [c, dif_neg hBL, dif_neg hBR]
            have heq_val : (eR ⟨A.1, hArest⟩).1 = (eR ⟨B.1, hBrest⟩).1 := by
              have := congrArg Fin.val hcEq; omega
            have heq_sub : (⟨A.1, hArest⟩ : {X // X ∈ Rest}) = ⟨B.1, hBrest⟩ :=
              eR.injective (Fin.ext heq_val)
            exact hAB_val (congrArg (Subtype.val (p := fun X => X ∈ Rest)) heq_sub)

/- ## Section 2: Disjointness Graph and Tutte-Berge Apex-Graph Reduction -/

/-- Disjointness simple graph on a family `H` of blocks on `Fin n`. -/
private def disjGraph {n : ℕ} (H : Finset (Finset (Fin n))) : SimpleGraph {A : Finset (Fin n) // A ∈ H} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma tutte_matching_or_violator {n C : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * C)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * C) :
    ∃ L R : Fin (K.card - C) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) := by
  by_cases hKn : K.card ≤ C
  · have hzero : K.card - C = 0 := by omega
    have hemp : ∀ i : Fin (K.card - C), False := fun i => by have := i.isLt; omega
    exact ⟨fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim⟩
  let V := {A : Finset (Fin n) // A ∈ K}
  let d := 2 * C - K.card
  let W := V ⊕ Fin d
  have hW_card : Fintype.card W = 2 * C := by
    simp only [W, V, d, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl a, Sum.inl b => (disjGraph K).Adj a b
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr i, Sum.inr j => i ≠ j
    symm := ⟨by
      rintro (a | i) (b | j) h
      · exact (disjGraph K).adj_symm h
      · trivial
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (a | i) h
      · exact (disjGraph K).loopless.irrefl a h
      · exact h rfl⟩
  }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hmiss : ∃ i : Fin d, Sum.inr i ∉ U
    · obtain ⟨i, hi⟩ := hmiss
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr i, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          GU.connectedComponentMk x = GU.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr i)
          rcases hx : x.1 with a | j
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = GU.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : GU.oddComponents.ncard ≤ 1 := by
        calc GU.oddComponents.ncard
            ≤ ({GU.connectedComponentMk w0} : Set GU.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub_comp (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card]
          exact even_two_mul C
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := by
          intro ho
          have hvo := (SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho
          exact Nat.not_odd_iff_even.mpr heven_verts hvo
        have heven_oc : Even GU.oddComponents.ncard := Nat.not_odd_iff_even.mp hnot_odd
        rcases heven_oc with ⟨m, hm⟩
        omega
      · omega
    · push Not at hmiss
      let H : Finset (Finset (Fin n)) :=
        K.filter (fun A => ∀ hA : A ∈ K, Sum.inl ⟨A, hA⟩ ∉ U)
      have hHK : H ⊆ K := Finset.filter_subset _ _
      have hU_card : U.ncard = 2 * C - H.card := by
        let Uc : Set W := Set.univ \ U
        have hdisj : Disjoint Uc U := disjoint_sdiff_self_left
        have hunion : Uc ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
        have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card] at hadd
        have hUc_eq : Uc.ncard = H.card := by
          have hbij : Uc = (fun A : {A // A ∈ H} => Sum.inl ⟨A.1, hHK A.2⟩) '' Set.univ := by
            ext x
            simp only [Uc, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image]
            constructor
            · intro hxU
              rcases x with ⟨A, hAK⟩ | i
              · refine ⟨⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hxU⟩⟩, rfl⟩
              · exact absurd (hmiss i) hxU
            · rintro ⟨⟨A, hAH⟩, rfl⟩
              exact (Finset.mem_filter.mp hAH).2 (hHK hAH)
          rw [hbij, Set.ncard_image_of_injective]
          · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
          · intro a b hab
            injection hab with hab'
            have hval : a.1 = b.1 := congrArg (Subtype.val (p := fun A => A ∈ K)) hab'
            exact Subtype.ext hval
        omega
      have hV_eq : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          ∃ (A : Finset (Fin n)) (hAH : A ∈ H), x.1 = Sum.inl ⟨A, hHK hAH⟩ := by
        intro x
        have hxU : x.1 ∉ U := x.2.2
        rcases hx : x.1 with ⟨A, hAK⟩ | i
        · refine ⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hx ▸ hxU⟩, rfl⟩
        · exact absurd (hmiss i) (hx ▸ hxU)
      let iso : GU ≃g disjGraph H := {
        toFun := fun x => ⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩
        invFun := fun A =>
          ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact (hV_eq x).choose_spec.choose_spec.symm
        right_inv := fun A => by
          apply Subtype.ext
          have hspec := (hV_eq ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩).choose_spec.choose_spec
          injection hspec with h1
          exact (congrArg Subtype.val h1).symm
        map_rel_iff' := by
          intro x y
          have hx := (hV_eq x).choose_spec.choose_spec
          have hy := (hV_eq y).choose_spec.choose_spec
          constructor
          · intro hadj
            refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, y.2.2, ?_⟩)
            change Gaux.Adj x.1 y.1
            rw [hx, hy]
            change (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
              Disjoint (hV_eq x).choose (hV_eq y).choose
            have hadj' : (⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩ : {A // A ∈ H}) ≠
                ⟨(hV_eq y).choose, (hV_eq y).choose_spec.choose⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := hadj
            exact ⟨fun hEq => hadj'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ K)) hEq)), hadj'.2⟩
          · intro hadj
            have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj x.1 y.1 := hadj
            have hg : Gaux.Adj x.1 y.1 := hsub_adj.adj_sub
            rw [hx, hy] at hg
            have hg' : (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := hg
            exact ⟨fun hEq => hg'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ H)) hEq)), hg'.2⟩
      }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent → (disjGraph H).ConnectedComponent := fun c => c.map iso.toHom
        have hf_mk : ∀ x, f (GU.connectedComponentMk x) = (disjGraph H).connectedComponentMk (iso x) :=
          fun _ => rfl
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ hEq
          obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp
          obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
          have hc₁ : c₁ = GU.connectedComponentMk x₁ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm
          have hc₂ : c₂ = GU.connectedComponentMk x₂ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂).symm
          rw [hc₁, hc₂] at hEq ⊢
          rw [hf_mk, hf_mk, SimpleGraph.ConnectedComponent.eq] at hEq
          rw [SimpleGraph.ConnectedComponent.eq]
          have hreach := hEq.map iso.symm.toHom
          simpa using hreach
        have hsupp_card : ∀ c : GU.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
          intro c
          obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
          have hc : c = GU.connectedComponentMk x₀ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c x₀).mp hx₀).symm
          rw [hc, hf_mk]
          have himg : ((disjGraph H).connectedComponentMk (iso x₀)).supp =
              iso '' (GU.connectedComponentMk x₀).supp := by
            ext y
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
              Set.mem_image]
            constructor
            · intro hreach
              refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
              have h1 := hreach.map iso.symm.toHom
              simpa using h1
            · rintro ⟨x, hx, rfl⟩
              exact hx.map iso.toHom
          rw [himg, Set.ncard_image_of_injective _ iso.injective]
        have hf_img : f '' GU.oddComponents = (disjGraph H).oddComponents := by
          ext d'
          simp only [Set.mem_image, SimpleGraph.oddComponents, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨c, hc, rfl⟩
            rwa [hsupp_card c]
          · intro hd'
            obtain ⟨y₀, hy₀⟩ := d'.nonempty_supp
            have hd'eq : d' = (disjGraph H).connectedComponentMk y₀ :=
              ((SimpleGraph.ConnectedComponent.mem_supp_iff d' y₀).mp hy₀).symm
            let c := GU.connectedComponentMk (iso.symm y₀)
            have hfc : f c = d' := by
              rw [hd'eq, hf_mk, iso.apply_symm_apply]
            refine ⟨c, ?_, hfc⟩
            rw [← hsupp_card c, hfc]
            exact hd'
        rw [← hf_img, Set.ncard_image_of_injective _ hf_inj]
      have hbound := hno_viol H hHK
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hmate_ex : ∀ w : W, ∃! w', M.Adj w w' := fun w => hM.1 (hM.2 w)
  let mate : W → W := fun w => (hmate_ex w).choose
  have hmate_adj : ∀ w : W, M.Adj w (mate w) := fun w => (hmate_ex w).choose_spec.1
  have hmate_uniq : ∀ w w' : W, M.Adj w w' → w' = mate w := fun w w' h => (hmate_ex w).choose_spec.2 w' h
  have hmate_inv : ∀ w : W, mate (mate w) = w := fun w => (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  have hmate_inj : Function.Injective mate := fun w₁ w₂ h => by
    have := congrArg mate h; rwa [hmate_inv, hmate_inv] at this
  let S : Finset V := Finset.univ.filter (fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  let Bad : Finset V := Finset.univ.filter (fun a : V => ¬ ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  have hS_add_Bad : S.card + Bad.card = K.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
    simpa [S, Bad, V] using this
  have hBad_le : Bad.card ≤ d := by
    by_cases hd0 : d = 0
    · have hBad0 : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact hnot ⟨b, hm⟩
        · have := i.isLt; omega
      simp [hBad0]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hex_i : ∀ a ∈ Bad, ∃ i : Fin d, mate (Sum.inl a) = Sum.inr i := by
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact absurd ⟨b, hm⟩ hnot
        · exact ⟨i, rfl⟩
      choose g hg using hex_i
      have hle : Bad.card ≤ (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_le_card_of_injOn (fun a => if h : a ∈ Bad then g a h else ⟨0, hdpos⟩) ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hEq
          simp only [Finset.mem_coe] at ha₁ ha₂
          simp only [ha₁, ha₂, dite_true] at hEq
          have h1 : mate (Sum.inl a₁) = mate (Sum.inl a₂) := by rw [hg a₁ ha₁, hg a₂ ha₂, hEq]
          have h2 := hmate_inj h1
          injection h2
      simpa using hle
  have hS_ge : 2 * (K.card - C) ≤ S.card := by omega
  let f : V → V := fun a => match mate (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a
  have hf_mem : ∀ a ∈ S, f a ∈ S := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_⟩
    rw [← hb, hmate_inv]
  have hf_inv : ∀ a ∈ S, f (f a) = a := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hmb : mate (Sum.inl b) = Sum.inl a := by rw [← hb, hmate_inv]
    simp [f, hmb]
  have hf_adj : ∀ a ∈ S, (disjGraph K).Adj a (f a) := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hadj : Gaux.Adj (Sum.inl a) (Sum.inl b) := hb ▸ M.adj_sub (hmate_adj (Sum.inl a))
    exact hadj
  let idx : V ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp [V])
  let Left : Finset V := S.filter (fun a => idx a < idx (f a))
  let Right : Finset V := S.filter (fun a => idx (f a) < idx a)
  have hLR_disj : Disjoint Left Right := by
    rw [Finset.disjoint_left]
    intro a hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLR_union : Left ∪ Right = S := by
    ext a
    simp only [Finset.mem_union, Left, Right, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      have hne : a ≠ f a := ((hf_adj a ha) : a ≠ f a ∧ Disjoint a.1 (f a).1).1
      have hne_idx : idx a ≠ idx (f a) := fun h => hne (idx.injective h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
  have hLR_card : Left.card = Right.card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haS, hlt⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hf_mem a haS, ?_⟩
      rwa [hf_inv a haS]
    · intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁S := (Finset.mem_filter.mp ha₁).1
      have ha₂S := (Finset.mem_filter.mp ha₂).1
      have := congrArg f hEq
      rwa [hf_inv a₁ ha₁S, hf_inv a₂ ha₂S] at this
    · intro b hb
      obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
      refine ⟨f b, Finset.mem_filter.mpr ⟨hf_mem b hbS, ?_⟩, hf_inv b hbS⟩
      rwa [hf_inv b hbS]
  have hLeft_ge : K.card - C ≤ Left.card := by
    have hsum : Left.card + Right.card = S.card := by
      rw [← Finset.card_union_of_disjoint hLR_disj, hLR_union]
    omega
  let eL : Fin Left.card ≃ {a : V // a ∈ Left} := (Fintype.equivFinOfCardEq (Fintype.card_coe Left)).symm
  let emb : Fin (K.card - C) → {a : V // a ∈ Left} := fun i => eL (Fin.castLE hLeft_ge i)
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.castLE_injective hLeft_ge (eL.injective h)
  refine ⟨fun i => (emb i).1.1, fun i => (f (emb i).1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (emb i).1.2
  · intro i; exact (f (emb i).1).2
  · intro i j hEq
    exact hemb_inj (Subtype.ext (Subtype.ext hEq))
  · intro i j hEq
    have h1 : f (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    have hjS : (emb j).1 ∈ S := (Finset.mem_filter.mp (emb j).2).1
    have h2 := congrArg f h1
    rw [hf_inv _ hiS, hf_inv _ hjS] at h2
    exact hemb_inj (Subtype.ext h2)
  · intro i j hEq
    have h1 : (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hLi : (emb i).1 ∈ Left := (emb i).2
    have hRj : f (emb j).1 ∈ Right := by
      obtain ⟨hjS, hlt⟩ := Finset.mem_filter.mp (emb j).2
      refine Finset.mem_filter.mpr ⟨hf_mem _ hjS, ?_⟩
      rwa [hf_inv _ hjS]
    rw [h1] at hLi
    exact Finset.disjoint_left.mp hLR_disj hLi hRj
  · intro i
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    exact ((hf_adj _ hiS) : (emb i).1 ≠ f (emb i).1 ∧ Disjoint (emb i).1.1 (f (emb i).1).1).2



private def degree (K : Finset Block) (a : Block) : Nat :=
  ((K.erase a).filter fun b => (a ∩ b).Nonempty).card

abbrev Colorable (K : Finset Block) (n : Nat) :=
  ∃ c : K → Fin n, ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b

private theorem extendOne {K : Finset Block} {a : Block} (ha : a ∈ K)
    (hle : degree K a ≤ 6) (hc : Colorable (K.erase a) 7) :
    Colorable K 7 := by
  classical
  obtain ⟨c, hc⟩ := hc
  let S := ((K.erase a).attach.filter fun b => (a ∩ b.1).Nonempty)
  have hsc : S.card = degree K a := by
    rw [degree]
    exact card_bij (fun b _ => b.1)
      (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
      (fun b _ c _ => Subtype.ext)
      (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr
        ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
  have hlt : (S.image c).card < (univ : Finset (Fin 7)).card := by
    have hh := (card_image_le (s := S) (f := c)).trans (hsc.symm ▸ hle)
    simp
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  let col (b : K) := if h : b.1 = a then i else c ⟨b.1, mem_erase.mpr ⟨h, b.2⟩⟩
  refine ⟨col, ?_⟩
  have hne (b : K) (hb : b.1 ≠ a) (hm : (a ∩ b.1).Nonempty) :
      c ⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩ ≠ i := by
    intro h
    exact hi (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_attach _ _, hm⟩, h⟩)
  intro b d hbd hmeet
  dsimp only [col]
  split_ifs with hb hd hd
  · exact (hbd (Subtype.ext (hb.trans hd.symm))).elim
  · exact (hne d hd (hb ▸ hmeet)).symm
  · exact hne b hb (by simpa [hd, inter_comm] using hmeet)
  · exact hc _ _ (fun h => hbd (Subtype.ext (congrArg (fun a : ↑(K.erase a) => a.val) h))) hmeet

private theorem critical_subset {K : Finset Block} (hn : ¬ Colorable K 7) :
    ∃ T ⊆ K, (¬ Colorable T 7) ∧ ∀ a ∈ T, 7 ≤ degree T a := by
  classical
  let cands := K.powerset.filter fun T => ¬ Colorable T 7
  obtain ⟨T, hT, hmin⟩ := exists_min_image cands card
    ⟨K, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hn⟩⟩
  obtain ⟨hsub, hTno⟩ := mem_filter.mp hT
  refine ⟨T, mem_powerset.mp hsub, hTno, fun a ha => ?_⟩
  by_contra! hd
  have hcol : Colorable (T.erase a) 7 := by
    by_contra hno
    have hh := hmin (T.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hsub)), hno⟩)
    have hlt := card_erase_lt_of_mem ha
    omega
  exact hTno (extendOne ha (by omega) hcol)

private theorem sum_mod_two {α : Type} [DecidableEq α] {S : Finset α} {f : α → Nat}
    (h : ∀ a ∈ S, f a % 2 = 1) : (∑ a ∈ S, f a) % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_mod (f a),
      h a (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx)),
      Nat.add_comm S.card 1, Nat.add_mod 1 S.card]

private theorem oddGroups {T H : Finset Block} (hHT : H ⊆ T) (hu : H.card ≤ 13)
    (hv : 14 < H.card + (disjGraph H).oddComponents.ncard) :
    ∃ gs : List (List Block), let n := H.card
      8 ≤ n ∧ n ≤ T.card ∧ gs.length = 16 - n ∧
      (gs.map List.length).sum = n ∧
      (gs.map List.length).Pairwise (· ≤ ·) ∧
      (∀ l ∈ gs, l.length % 2 = 1) ∧
      (∀ a, a ∈ gs.flatten ↔ a ∈ H) ∧
      (∀ i j : Fin gs.length, i ≠ j → ∀ a ∈ gs.get i, ∀ b ∈ gs.get j, (a ∩ b).Nonempty) := by
  classical
  let G := disjGraph H
  let O : Finset G.ConnectedComponent := univ.filter fun c => Odd c.supp.ncard
  have hO : O.card = G.oddComponents.ncard := by
    have he : (O : Set G.ConnectedComponent) = G.oddComponents := by
      ext c
      simp [O, SimpleGraph.oddComponents]
    rw [← he, Set.ncard_coe_finset]
  have hp : Odd G.oddComponents.ncard ↔ Odd H.card := by
    simpa [Nat.card_eq_fintype_card] using G.odd_ncard_oddComponents
  have hv' : 16 ≤ H.card + O.card := by
    rw [hO]
    change 14 < H.card + G.oddComponents.ncard at hv
    rw [Nat.odd_iff, Nat.odd_iff] at hp
    omega
  have hom : O.card ≤ H.card := by
    let S : Finset G.ConnectedComponent := univ.image G.connectedComponentMk
    have hsu : S = univ := eq_univ_of_forall fun C =>
      mem_image.mpr (by obtain ⟨a, h⟩ := C.nonempty_supp; exact ⟨a, mem_univ _, h⟩)
    refine (card_le_card (subset_univ O)).trans ?_
    rw [← hsu]
    exact card_image_le.trans_eq (by simp)
  let t := 15 - H.card
  let Q := (O.toList.take t).toFinset
  have ht : t < O.card := by omega
  have hQcard : Q.card = t := by
    dsimp only [Q]
    rw [List.toFinset_card_of_nodup (O.nodup_toList.take (i := t)), List.length_take,
      length_toList, min_eq_left (by omega)]
  have hQ : Q ⊆ O := by
    intro c hc
    exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
  let C (c : G.ConnectedComponent) : Finset Block :=
    (H.attach.filter fun a => G.connectedComponentMk a = c).image Subtype.val
  have hCS (c : G.ConnectedComponent) (a : Block) : a ∈ C c ↔ ∃ h : a ∈ H,
      G.connectedComponentMk ⟨a, h⟩ = c := by simp [C]
  have hCc (c : G.ConnectedComponent) : (C c).card = c.supp.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← card_univ]
    apply card_bij (fun a ha => (⟨⟨a, ((hCS c a).mp ha).choose⟩, ((hCS c a).mp ha).choose_spec⟩ : c.supp))
    · intro a ha
      exact mem_univ _
    · intro a _ b _ he
      exact congrArg (fun b : c.supp => b.val.val) he
    · intro a _
      have h : G.connectedComponentMk a.1 = c := a.2
      exact ⟨a.1, (hCS c a.1).mpr ⟨a.val.2,h⟩, Subtype.ext rfl⟩
  have hCd {c d : G.ConnectedComponent} (hne : c ≠ d) : Disjoint (C c) (C d) :=
    disjoint_left.mpr fun b hb hc => hne (((hCS c b).mp hb).choose_spec.symm.trans ((hCS d b).mp hc).choose_spec)
  let U := Q.biUnion C
  have hUH : U ⊆ H := by
    intro a ha
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp ha
    exact ((hCS c a).mp hc).choose
  let R := H \ U
  have hpar : R.card % 2 = 1 := by
    have hsum : U.card = ∑ c ∈ Q, (C c).card := by
      exact card_biUnion (fun c _ d _ hn => hCd hn)
    have hmod : U.card % 2 = t % 2 := by
      rw [hsum, ← hQcard]
      have hh (c : G.ConnectedComponent) (hc : c ∈ Q) : ((C c).card) % 2 = 1 := by
        rw [hCc, ← Nat.odd_iff]
        exact (mem_filter.mp (hQ hc)).2
      exact sum_mod_two hh
    rw [card_sdiff_of_subset hUH]
    have hu' := card_le_card hUH
    omega
  let Fs := R :: Q.toList.map C
  let F := Fs.mergeSort (fun a b => a.card ≤ b.card)
  have hpF : F.Perm Fs := List.mergeSort_perm _ _
  have hFmem (A : Finset Block) : A ∈ F ↔ A = R ∨ ∃ c ∈ Q, C c = A := by simp [hpF.mem_iff, Fs]
  have hFsize (A : Finset Block) (h : A ∈ F) : A.card % 2 = 1 := by
    rcases (hFmem A).mp h with rfl | ⟨c,hc,rfl⟩
    · exact hpar
    · rw [hCc, ← Nat.odd_iff]
      exact (mem_filter.mp (hQ hc)).2
  have hFdis : F.Pairwise Disjoint := by
    apply (hpF.pairwise_iff (R := fun a b : Finset Block => Disjoint a b) (fun {_ _} h => h.symm)).2
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA
      exact disjoint_left.mpr fun x hx hxc => (mem_sdiff.mp hx).2
        (mem_biUnion.mpr ⟨c, mem_toList.mp hc, hxc⟩)
    · rw [List.pairwise_map]
      exact Q.nodup_toList.imp (fun h => hCd h)
  have hUF (a : Block) : (∃ A ∈ F, a ∈ A) ↔ a ∈ H := by
    constructor
    · rintro ⟨A, hA, ha⟩
      rcases (hFmem A).mp hA with rfl | ⟨c,hc,rfl⟩
      · exact (mem_sdiff.mp ha).1
      · exact ((hCS c a).mp ha).choose
    · intro ha
      by_cases haU : a ∈ U
      · obtain ⟨c, hc, hac⟩ := mem_biUnion.mp haU
        exact ⟨C c, (hFmem _).mpr (Or.inr ⟨c,hc,rfl⟩), hac⟩
      · exact ⟨R, (hFmem _).mpr (Or.inl rfl), mem_sdiff.mpr ⟨ha,haU⟩⟩
  have hsumF : (F.map Finset.card).sum = H.card := by
    rw [(hpF.map Finset.card).sum_eq]
    simp only [Fs, List.map_cons, List.sum_cons, List.map_map]
    have hs : ∑ c ∈ Q, (C c).card = U.card := (card_biUnion (fun c _ d _ hn => hCd hn)).symm
    rw [← List.sum_toFinset _ Q.nodup_toList, toList_toFinset]
    change R.card + (∑ c ∈ Q, (C c).card) = H.card
    rw [hs]
    exact card_sdiff_add_card_eq_card hUH
  have hlF : F.length = 16 - H.card := by
    rw [hpF.length_eq]
    simp [Fs, hQcard, t]
    omega
  have hFnd : F.Nodup := by
    apply hFdis.imp_of_mem
    intro a b ha hb hd heq
    subst b
    have hz := disjoint_self.mp hd
    have := hFsize a ha
    simp [hz] at this
  let gs := F.map Finset.toList
  refine ⟨gs, by omega, card_le_card hHT, by simp [gs, hlF], ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gs, List.map_map, Function.comp_def] using hsumF
  · have hs := List.pairwise_mergeSort (l := Fs)
      (le := fun a b : Finset Block => decide (a.card ≤ b.card))
      (by simp; omega) (by simp; omega)
    simpa [gs, F, List.pairwise_map] using hs
  · intro l hl
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hl
    simpa using hFsize A hA
  · intro a
    simp only [gs, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_,⟨A,hA,rfl⟩,ha⟩
      exact (hUF a).mp ⟨A,hA,mem_toList.mp ha⟩
    · intro ha
      obtain ⟨A,hA,h⟩ := (hUF a).mpr ha
      exact ⟨A.toList,⟨A,hA,rfl⟩,mem_toList.mpr h⟩
  · intro i j hn a ha b hb
    let i' : Fin F.length := ⟨i.val, by simpa [gs] using i.isLt⟩
    let j' : Fin F.length := ⟨j.val, by simpa [gs] using j.isLt⟩
    let A := F.get i'
    let B := F.get j'
    have haA : a ∈ A := mem_toList.mp (by simpa [A, i', gs] using ha)
    have hbB : b ∈ B := mem_toList.mp (by simpa [B, j', gs] using hb)
    have hAB : A ≠ B := fun he => hn (Fin.ext (congrArg (fun k : Fin F.length => k.val) (hFnd.injective_get he)))
    have hab : a ≠ b := fun he => by
      subst b
      have hne : i' ≠ j' := fun h => hn (Fin.ext (congrArg (fun k : Fin F.length => k.val) h))
      have hh := List.pairwise_iff_get.mp hFdis
      have hd : Disjoint A B := (lt_or_gt_of_ne hne).elim (hh _ _) (fun h => (hh _ _ h).symm)
      exact disjoint_left.mp hd haA hbB
    have hl : a ∈ H := (hUF _).mp ⟨A, List.get_mem _ _, haA⟩
    have hr : b ∈ H := (hUF _).mp ⟨B, List.get_mem _ _, hbB⟩
    by_contra hd
    have hsame : G.connectedComponentMk ⟨a,hl⟩ = G.connectedComponentMk ⟨b,hr⟩ :=
      SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons
        ⟨fun h => hab (congrArg Subtype.val h), disjoint_iff_inter_eq_empty.mpr
          (not_nonempty_iff_eq_empty.mp hd)⟩ SimpleGraph.Walk.nil⟩
    rcases (hFmem A).mp (List.get_mem _ i') with he | ⟨c,hc,he⟩ <;>
      rcases (hFmem B).mp (List.get_mem _ j') with hf | ⟨d,hd,hf⟩
    · exact hAB (he.trans hf.symm)
    · exact (mem_sdiff.mp (he ▸ haA)).2 (mem_biUnion.mpr
        ⟨d, hd, (hCS d a).mpr ⟨hl, hsame.trans (((hCS d b).mp (hf.symm ▸ hbB)).choose_spec)⟩⟩)
    · exact (mem_sdiff.mp (hf ▸ hbB)).2 (mem_biUnion.mpr
        ⟨c, hc, (hCS c b).mpr ⟨hr, hsame.symm.trans (((hCS c a).mp (he.symm ▸ haA)).choose_spec)⟩⟩)
    · have hca := ((hCS c a).mp (he.symm ▸ haA)).choose_spec
      have hdb := ((hCS d b).mp (hf.symm ▸ hbB)).choose_spec
      have hcd := hca.symm.trans (hsame.trans hdb)
      exact hAB (he.symm.trans ((congrArg C hcd).trans hf))


private theorem mem_keys {ss : List Nat} {p : Nat × Nat} :
    p ∈ keys ss ↔ ∃ i : Fin ss.length, p.2 = i ∧ p.1 < ss.get i := by
  rw [keys, (List.mergeSort_perm _ _).mem_iff]
  constructor
  · intro h
    obtain ⟨⟨k,i⟩, hki, hj⟩ := List.mem_flatMap.mp h
    have hk : ∃ j : Fin ss.length, (ss.get j, j.val) = (k,i) := by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hki
      exact ⟨⟨j.val, by simpa using j.isLt⟩, by simpa [List.get_eq_getElem] using hj⟩
    obtain ⟨j, hk⟩ := hk
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hj
    exact ⟨j, (congrArg Prod.snd he).symm.trans (congrArg Prod.snd hk).symm,
      by
        have he1 : r = p.1 := congrArg Prod.fst he
        have hk1 : ss.get j = k := congrArg Prod.fst hk
        rw [← he1,hk1]
        exact List.mem_range.mp hr⟩
  · rintro ⟨i, hi, h⟩
    refine List.mem_flatMap.mpr ⟨(ss.get i,i.val), ?_, ?_⟩
    · exact List.mem_iff_get.mpr ⟨⟨i.val, by simpa using i.isLt⟩, by simp [List.get_eq_getElem]⟩
    · exact List.mem_map.mpr ⟨p.1, List.mem_range.mpr h, Prod.ext rfl hi.symm⟩


private theorem keys_length (ss : List Nat) : (keys ss).length = ss.sum := by
  rw [keys, (List.mergeSort_perm _ _).length_eq, List.length_flatMap]
  have hm : ((ss.zipIdx).map fun a => ((List.range a.1).map fun j => (j, a.2)).length) = ss := by
    simp
  rw [hm]

private abbrev Tag := Nat × Block

private def tagGroups (gs : List (List Block)) (rest : List Block) : List Tag :=
  ((keys (gs.map List.length)).map fun (j,i) => (groupRole (gs.map List.length) i, (gs[i]?.getD [])[j]?.getD ∅)) ++
    rest.map (0, ·)

private theorem tagGroups_role (gs : List (List Block)) (rest : List Block) :
    (tagGroups gs rest).map Prod.fst = roles ((gs.map List.length).sum + rest.length)
      (gs.map List.length).sum (gs.map List.length) := by
  simp [tagGroups, roles, List.map_map, Function.comp_def, List.map_const']

private theorem tagGroups_length (gs : List (List Block)) (rest : List Block) :
    (tagGroups gs rest).length = (gs.map List.length).sum + rest.length := by
  simp [tagGroups, keys_length]

private theorem tagGroups_mem {gs : List (List Block)} {rest : List Block} {a : Tag} :
    a ∈ tagGroups gs rest ↔
      (a.1 = 0 ∧ a.2 ∈ rest) ∨ ∃ i : Fin gs.length, a.1 = groupRole (gs.map List.length) i.val ∧ a.2 ∈ gs.get i := by
  rw [tagGroups, List.mem_append]
  constructor
  · rintro (ha | ha)
    · right
      obtain ⟨⟨j,i⟩, hk, rfl⟩ := List.mem_map.mp ha
      obtain ⟨I, hi, hj⟩ := mem_keys.mp hk
      change i = I.val at hi
      change j < _ at hj
      have hil : i < gs.length := by rw [hi]; simpa using I.isLt
      have hjl : j < (gs.get ⟨i, hil⟩).length := by
        simpa [hi, List.get_eq_getElem] using hj
      refine ⟨⟨i, hil⟩, rfl, ?_⟩
      change (gs[i]?.getD [])[j]?.getD ∅ ∈ gs.get ⟨i, hil⟩
      rw [List.getElem?_eq_getElem hil, Option.getD_some]
      change (gs.get ⟨i,hil⟩)[j]?.getD ∅ ∈ gs.get ⟨i,hil⟩
      rw [List.getElem?_eq_getElem hjl, Option.getD_some]
      exact List.getElem_mem hjl
    · left
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ⟨rfl, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨i, hi, hb⟩)
    · right
      exact List.mem_map.mpr ⟨a.2, hb, Prod.ext ha.symm rfl⟩
    · left
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
      refine List.mem_map.mpr ⟨(j.val,i.val), mem_keys.mpr ⟨⟨i.val, by simpa using i.isLt⟩, rfl, ?_⟩, ?_⟩
      · simpa [List.get_eq_getElem] using j.isLt
      · change (groupRole (gs.map List.length) i.val,(gs[i.val]?.getD [])[j.val]?.getD ∅) = a
        rw [List.getElem?_eq_getElem i.isLt, Option.getD_some]
        change (groupRole (gs.map List.length) i.val,(gs.get i)[j.val]?.getD ∅) = a
        rw [List.getElem?_eq_getElem j.isLt, Option.getD_some]
        exact Prod.ext hi.symm hj



private def maskTags (e : Equiv.Perm Point) (xs : List Tag) : List (Nat × Nat) :=
  xs.map fun p => (p.1, encode12 (p.2.map e.toEmbedding))

private theorem maskTags_rowMax (xs : List Tag) :
    ∃ e : Equiv.Perm Point, RowMax ((maskTags e xs).map Prod.snd) := by
  obtain ⟨e, he⟩ := exists_rowMax (xs.map fun x => encode12 x.2)
  refine ⟨e, ?_⟩
  simpa [maskTags, List.map_map, Function.comp_def, move, decode12_encode12] using he

private theorem maskTags_localDegree (e : Equiv.Perm Point) (xs : List Tag)
    (K : Finset Block) (hxs : (xs.map Prod.snd).Nodup)
    (hK : (xs.map Prod.snd).toFinset = K) (a : Block) :
    localDegree (maskTags e xs) (encode12 (a.map e.toEmbedding)) =
      (K.filter fun b => (a ∩ b).Nonempty).card := by
  classical
  have hh (p : Tag) :
      (encode12 (a.map e.toEmbedding) &&& encode12 (p.2.map e.toEmbedding) != 0) =
        decide ((a ∩ p.2).Nonempty) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    rw [inter12_nonzero_iff, ← map_inter, map_nonempty]
  unfold localDegree maskTags
  rw [List.filter_map, List.length_map]
  simp only [Function.comp_def, hh]
  have heq := List.filter_map (p := fun b : Block => decide ((a ∩ b).Nonempty)) (f := Prod.snd) (l := xs)
  simp only [Function.comp_def] at heq
  rw [show (List.filter _ xs).length = _ from (List.length_map (f := Prod.snd)).symm, ← heq]
  rw [← List.toFinset_card_of_nodup (hxs.filter _), List.toFinset_filter, hK]
  simp only [decide_eq_true_eq]

private theorem maskTags_quadCount (e : Equiv.Perm Point) (xs : List Tag)
    (K : Finset Block) (hxs : (xs.map Prod.snd).Nodup)
    (hK : (xs.map Prod.snd).toFinset = K) :
    quadCount (maskTags e xs) = (K.filter fun a => a.card = 4).card := by
  have hh (p : Tag) : (pop (encode12 (p.2.map e.toEmbedding)) == 4) = decide (p.2.card = 4) := by
    rw [pop_eq (encode12_lt _), count12_encode12, card_map]
    exact beq_eq_decide _ _
  unfold quadCount maskTags
  rw [List.filter_map, List.length_map]
  simp only [Function.comp_def, hh]
  have heq := List.filter_map (p := fun b : Block => decide (b.card = 4)) (f := Prod.snd) (l := xs)
  simp only [Function.comp_def] at heq
  rw [show (List.filter _ xs).length = _ from (List.length_map (f := Prod.snd)).symm, ← heq]
  rw [← List.toFinset_card_of_nodup (hxs.filter _), List.toFinset_filter, hK]
  simp only [decide_eq_true_eq]


private theorem two_sublist_split {α : Type} {a b : α} {l : List α} (h : List.Sublist [a,b] l) :
    ∃ pre mid rest, l = pre ++ a :: (mid ++ b :: rest) := by
  induction l with
  | nil => exact (by simpa using h.length_le : False).elim
  | cons x l ih =>
    cases h with
    | cons _ hs =>
      obtain ⟨p,q,r,he⟩ := ih hs
      exact ⟨x::p,q,r,by simp [he]⟩
    | cons_cons _ hs =>
      have hb : b ∈ l := hs.subset (by simp)
      obtain ⟨p,q,he⟩ := List.append_of_mem hb
      exact ⟨[],p,q,by simp [he]⟩

private theorem swap_columns {α : Type} (f : α → Nat) (rank : α → Nat)
    (l : List α) (h : ∀ (l' : List α), l'.Perm l → l'.map f = l.map f →
      ¬ List.Lex (· < ·) (l.map rank) (l'.map rank)) :
    l.Pairwise (fun a b => f a = f b → rank b ≤ rank a) := by
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b hs hf
  by_contra! hr
  obtain ⟨p,q,r,rfl⟩ := two_sublist_split hs
  let l' := p ++ b :: (q ++ a :: r)
  have hi : l'.Perm (p ++ a :: (q ++ b :: r)) := by
    apply List.Perm.append_left
    exact (List.perm_middle.cons b).trans
      ((List.Perm.swap a b _).trans (List.perm_middle.symm.cons a))
  apply h l' hi
  · simp [l', hf]
  · simpa only [l', List.map_append, List.map_cons] using
      (List.Lex.append_left _ (List.Lex.rel hr) (p.map rank))

private theorem fullyNormalize (xs : List Tag) :
    ∃ p : List Tag, p.Perm xs ∧ p.map (fun a => orderClass a.1) = xs.map (fun a => orderClass a.1) ∧
      ∃ e : Equiv.Perm Point, RowMax ((maskTags e p).map Prod.snd) ∧
        (maskTags e p).Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2) := by
  classical
  let S : Finset (List Tag × Equiv.Perm Point) :=
    (xs.permutations.toFinset.filter fun p => p.map (fun a => orderClass a.1) = xs.map (fun a => orderClass a.1)) ×ˢ univ
  let rank (z : List Tag × Equiv.Perm Point) := (maskTags z.2 z.1).map Prod.snd
  have hS : S.Nonempty := ⟨(xs, Equiv.refl Point),
    mem_product.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_permutations.mpr (List.Perm.refl _)), rfl⟩, mem_univ _⟩⟩
  obtain ⟨⟨p,e⟩, hp, hmax⟩ := Finset.exists_max_image S rank hS
  have ⟨hpperm,hprole⟩ := mem_filter.mp (mem_product.mp hp).1
  have hpperm' := List.mem_permutations.mp (List.mem_toFinset.mp hpperm)
  refine ⟨p,hpperm',hprole,e,?_,?_⟩
  · intro f hf
    have hh := hmax (p,e.trans f) (mem_product.mpr ⟨(mem_product.mp hp).1, mem_univ _⟩)
    have he : ((maskTags e p).map Prod.snd).map (move f) = rank (p,e.trans f) := by
      simp [maskTags, rank, List.map_map, Function.comp_def, move, decode12_encode12, map_map] <;> rfl
    rw [he] at hf
    exact (not_lt_of_ge hh) hf
  · unfold maskTags
    rw [List.pairwise_map]
    apply swap_columns (fun a : Tag => orderClass a.1) (fun a : Tag => encode12 (a.2.map e.toEmbedding))
    intro p' hpp' hsame hlex
    have hp'S : (p',e) ∈ S := mem_product.mpr ⟨mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (hpp'.trans hpperm')), hsame.trans hprole⟩, mem_univ _⟩
    exact (not_lt_of_ge (hmax _ hp'S)) (by simpa [rank, maskTags, List.map_map, Function.comp_def] using hlex)
private theorem class_ne_zero {r : Nat} (h : r ≠ 0) : orderClass r ≠ 0 := by
  unfold orderClass
  split <;> omega

private theorem equal_class_high {r s t : Nat} (hr : orderClass r = orderClass t)
    (hs : orderClass s = orderClass t) (hne : r ≠ s) : 16 < t := by
  by_contra! ht
  have ht' : ¬ 16 < t := Nat.not_lt.mpr ht
  by_cases h₁ : 16 < r <;> by_cases h₂ : 16 < s <;>
    simp [orderClass,h₁,h₂,ht'] at hr hs <;> omega

private theorem related_mem {α β : Type} {rel : α → β → Prop} {xs : List α} {ys : List β}
    (hp : List.Forall₂ rel xs ys) {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, rel a b := by
  induction hp with
  | nil => simp at ha
  | @cons x y xs ys hr ht ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, by simp, hr⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, by simp [hb], h⟩

private theorem related_pairwise {α β : Type} {rel : α → β → Prop}
    {r : α → α → Prop} {q : β → β → Prop} {xs : List α} {ys : List β}
    (hp : List.Forall₂ rel xs ys) (hq : ys.Pairwise q)
    (h : ∀ {a b x y}, rel a x → rel b y → q x y → r a b) : xs.Pairwise r := by
  induction hp with
  | nil => simp
  | @cons a x xs ys har htail ih =>
    rw [List.pairwise_cons] at hq ⊢
    refine ⟨fun b hb => ?_, ih hq.2⟩
    obtain ⟨y, hy, hby⟩ := related_mem htail hb
    exact h har hby (hq.1 y hy)

private theorem retag_related (xs p : List Tag)
    (hc : xs.map (fun a => orderClass a.1) = p.map (fun a => orderClass a.1)) :
    List.Forall₂ (fun a b : Tag => orderClass a.1 = orderClass b.1 ∧ a.2 = b.2)
      ((xs.map Prod.fst).zip (p.map Prod.snd)) p := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => exact .nil
    | cons b p => simp at hc
  | cons a xs ih =>
    cases p with
    | nil => simp at hc
    | cons b p =>
      simp only [List.map_cons, List.cons.injEq] at hc
      exact .cons ⟨hc.1,rfl⟩ (ih _ hc.2)

private theorem normalizeSingletons (xs : List Tag) (hnodup : (xs.map Prod.snd).Nodup)
    (hsingle : ∀ a ∈ xs, ∀ b ∈ xs, 16 < a.1 → a.1 = b.1 → a.2 = b.2)
    (hcross : ∀ a ∈ xs, ∀ b ∈ xs, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty) :
    ∃ ys : List Tag, (ys.map Prod.snd).Perm (xs.map Prod.snd) ∧ ys.map Prod.fst = xs.map Prod.fst ∧
      (∀ a ∈ ys, ∀ b ∈ ys, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty) ∧
      ∃ e : Equiv.Perm Point, RowMax ((maskTags e ys).map Prod.snd) ∧
        (maskTags e ys).Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2) := by
  obtain ⟨p, hp, hclasses, e, hr, hs⟩ := fullyNormalize xs
  let ys := (xs.map Prod.fst).zip (p.map Prod.snd)
  have hrel := retag_related xs p hclasses.symm
  have hfst : ys.map Prod.fst = xs.map Prod.fst := by
    exact List.map_fst_zip (by simpa using hp.length_eq.ge)
  have hsnd : ys.map Prod.snd = p.map Prod.snd := by
    exact List.map_snd_zip (by simpa using hp.length_eq.le)
  have hperm : (ys.map Prod.snd).Perm (xs.map Prod.snd) := by
    rw [hsnd]
    exact hp.map Prod.snd
  have hyN := hperm.nodup_iff.mpr hnodup
  refine ⟨ys,hperm,hfst,?_,e,?_,?_⟩
  · intro a ha b hb ha0 hb0 hne
    obtain ⟨x, hx, hax⟩ := related_mem hrel ha
    obtain ⟨y, hy, hby⟩ := related_mem hrel hb
    have hx0 : x.1 ≠ 0 := by
      intro h0
      apply class_ne_zero ha0
      simpa [h0,orderClass] using hax.1
    have hy0 : y.1 ≠ 0 := by
      intro h0
      apply class_ne_zero hb0
      simpa [h0,orderClass] using hby.1
    have hxy : x.1 ≠ y.1 := by
      intro he
      have hh : 16 < x.1 := equal_class_high hax.1 (hby.1.trans (congrArg orderClass he.symm)) hne
      have hblocks := hsingle x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) hh he
      have hab := List.inj_on_of_nodup_map hyN ha hb (hax.2.trans (hblocks.trans hby.2.symm))
      exact hne (congrArg Prod.fst hab)
    rw [hax.2,hby.2]
    exact hcross x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) hx0 hy0 hxy
  · have hm : ((maskTags e ys).map Prod.snd) = ((maskTags e p).map Prod.snd) := by
      rw [show ((maskTags e ys).map Prod.snd) = (ys.map Prod.snd).map
          (fun a => encode12 (a.map e.toEmbedding)) by simp [maskTags, List.map_map,Function.comp_def],
        show ((maskTags e p).map Prod.snd) = (p.map Prod.snd).map
          (fun a => encode12 (a.map e.toEmbedding)) by simp [maskTags, List.map_map,Function.comp_def], hsnd]
    rwa [hm]
  · simp only [maskTags, List.pairwise_map] at hs ⊢
    apply related_pairwise hrel hs
    intro a b x y hax hby hxy hab
    simpa only [hax.2,hby.2] using hxy (hax.1.symm.trans (hab.trans hby.1))

private theorem normalized_shape {L K : Finset Block} (hL : QuadFrame L)
    (hKL : K ⊆ large L) (hdeg : ∀ a ∈ K, 7 ≤ degree K a)
    (xs : List Tag) (hxs : (xs.map Prod.snd).Nodup)
    (hK : (xs.map Prod.snd).toFinset = K)
    (hx : ∀ a ∈ xs, ∀ b ∈ xs, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty)
    (e : Equiv.Perm Point)
    (ho : (maskTags e xs).Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2)) :
    Shape K.card (maskTags e xs) := by
  have hlen : xs.length = K.card := by
    rw [← hK, List.toFinset_card_of_nodup hxs, List.length_map]
  have hmem (a : Tag) (ha : a ∈ xs) : a.2 ∈ K := by
    rw [← hK]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  have hsub : K.filter (fun a => a.card = 4) ⊆ L.filter (fun a => a.card = 4) :=
    filter_subset_filter _ fun a ha => (mem_filter.mp (hKL ha)).1
  have hquad := card_le_card hsub
  have hcard := card_le_card hKL
  have hbudget := QuadFrame.budget hL
  have hqc := maskTags_quadCount e xs K hxs hK
  refine ⟨by simp [maskTags, hlen], ?_, ?_, ?_, ho, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact encode12_lt _
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h := mem_filter.mp (hKL (hmem p hp))
    have hm := QuadFrame.maxSize hL _ h.1
    simp only [count12_encode12, card_map]
    omega
  · unfold maskTags
    rw [List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hxs
    apply hxs.imp_of_mem
    intro a b ha hb hn
    have hla := (mem_filter.mp (hKL (hmem a ha))).1
    have hlb := (mem_filter.mp (hKL (hmem b hb))).1
    have hi := QuadFrame.linear hL _ hla _ hlb hn
    simp only [canMeet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    refine ⟨beq_iff_eq.mp ((clearBit_zero_iff _).mpr ?_), ?_⟩
    · rw [← encode12_inter, ← map_inter, count12_encode12, card_map]
      exact hi
    · by_cases h0 : a.1 = 0 ∨ b.1 = 0 ∨ a.1 = b.1
      · tauto
      · push Not at h0
        right
        rw [inter12_nonzero_iff, ← map_inter, map_nonempty]
        exact hx a ha b hb h0.1 h0.2.1 h0.2.2
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    rw [maskTags_localDegree e xs K hxs hK]
    have hb := hmem p hp
    have hdeg' := hdeg _ hb
    have hne : p.2 ∉ (K.erase p.2).filter fun b => (p.2 ∩ b).Nonempty := by simp
    have hself : (p.2 ∩ p.2).Nonempty := by
      rw [inter_self]
      exact card_pos.mp (by have := (mem_filter.mp (hKL hb)).2; omega)
    have heq : insert p.2 ((K.erase p.2).filter fun b => (p.2 ∩ b).Nonempty) =
        K.filter fun b => (p.2 ∩ b).Nonempty := by
      ext b
      simp only [mem_insert, mem_filter, mem_erase]
      by_cases h : b = p.2
      · subst b
        simpa [hb] using hself
      · simp [h]
    rw [← heq, card_insert_of_notMem hne]
    exact Nat.succ_le_succ hdeg'
  · rw [hqc]
    omega
  · unfold completed
    rw [hqc]
    split_ifs with h0
    · apply decide_eq_true
      obtain ⟨Q,hQL,hQ⟩ := QuadFrame.hasQuad hL
      have hQn : Q ∉ K := fun h => (card_ne_zero.mpr
        ⟨Q,mem_filter.mpr ⟨h,hQ⟩⟩) (beq_iff_eq.mp h0)
      have hsb : insert Q K ⊆ large L :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hQL, by omega⟩, hKL⟩
      have hle := card_le_card hsb
      rw [card_insert_of_notMem hQn] at hle
      have hp : 1 ≤ (L.filter fun a => a.card = 4).card :=
        card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL,hQ⟩⟩
      omega
    · rfl

private theorem coloringOfPacking {K : Finset Block} {xs : List Tag}
    (hK : (xs.map Prod.snd).toFinset = K)
    (e : Equiv.Perm Point) (h : Packing ((maskTags e xs).map Prod.snd) 7) :
    Colorable K 7 := by
  obtain ⟨f, hf⟩ := packing_exists_function h (by decide)
  let key (b : Block) := encode12 (b.map e.toEmbedding)
  have hk (b : K) : key b.1 ∈ (maskTags e xs).map Prod.snd := by
    have h : b.val ∈ (xs.map Prod.snd).toFinset := hK.symm ▸ b.2
    rw [List.mem_toFinset] at h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hp, congrArg key he⟩
  refine ⟨fun b => f (key b.1), fun a b hn hm => hf _ (hk a) _ (hk b) ?_ ?_⟩
  · intro he
    apply hn
    apply Subtype.ext
    exact map_injective _ (encode12_injective he)
  · rw [inter12_nonzero_iff, ← map_inter, map_nonempty]
    exact hm




private def splitScan (m : Nat) : Nat → List Nat → List (Nat × Nat) →
    List (List Nat × List (Nat × Nat))
  | 0, rs, pre => [(rs, pre)]
  | _+1, [], pre => [([], pre)]
  | k+1, role :: tail, pre => ((bitList 12 (shortlistMask m tail.length role pre) 0).filter (fun b => allowed m tail.length role pre b && orderCandidate role pre b)).flatMap
    fun b => splitScan m k tail (pre ++ [(role,b)])

private theorem splitScan_sound (m k : Nat) (rs : List Nat) (pre : List (Nat × Nat))
    (h : (splitScan m k rs pre).all (fun p => scan m p.1 p.2) = true) :
    scan m rs pre = true := by
  induction k generalizing rs pre with
  | zero => simpa [splitScan] using h
  | succ k ih =>
    cases rs with
    | nil => simpa [splitScan] using h
    | cons r rs =>
      unfold scan
      apply List.all_eq_true.mpr
      intro b hb
      by_cases ha : (allowed m rs.length r pre b && orderCandidate r pre b) = true
      · simp only [ha, Bool.not_true, Bool.false_or]
        apply ih
        apply List.all_eq_true.mpr
        intro p hp
        exact List.all_eq_true.mp h p (List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,ha⟩,hp⟩)
      · simp [Bool.eq_false_iff.mpr ha]


private def compatMask (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc => (fullMask ^^^ incompatibleMask a.2) &&& acc) fullMask

private def meetMask (m r role : Nat) (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc =>
    if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc) fullMask

private def shortCached (m r role : Nat) (pre : List (Nat × Nat)) (compat eq : Nat) : Nat :=
  poolMask &&& (fullMask ^^^ rowsMask eq) &&& compat &&& meetMask m r role pre

private def looseAllowed (m r : Nat) (pre : List (Nat × Nat)) (b : Nat) : Bool :=
  decide (2*m + 3*(quadCount pre + if pop b == 4 then 1 else 0) ≤ 30) &&
  decide (7 ≤ localDegree pre b + r)

set_option maxRecDepth 32768 in
private theorem sameRows_append (pre : List Nat) (p : Nat) :
    sameRows (pre ++ [p]) = sameRows pre &&& (2047 ^^^ (p ^^^ (p >>> 1))) := by
  induction pre with
  | nil =>
    change (2047 &&& (2047 ^^^ (p ^^^ (p >>> 1)))) =
      2047 &&& (2047 ^^^ (p ^^^ (p >>> 1)))
    rfl
  | cons a pre ih =>
    simp only [sameRows,List.cons_append,List.foldr_cons] at ih ⊢
    rw [ih]
    ac_rfl

set_option maxRecDepth 32768 in
private theorem shortlistCache_equivalent (m r role : Nat) (pre : List (Nat × Nat)) :
    shortlistMask m r role pre =
      shortCached m r role pre (compatMask pre) (sameRows (pre.map Prod.snd)) := by
  have hbase : poolMask &&& fullMask = poolMask := by decide +kernel
  unfold shortlistMask shortCached compatMask meetMask
  set eq := sameRows (pre.map Prod.snd)
  let Q := poolMask &&& (fullMask ^^^ rowsMask eq)
  have hQ : Q &&& fullMask = Q := by
    unfold Q
    rw [show poolMask &&& (fullMask ^^^ rowsMask eq) &&& fullMask =
      poolMask &&& fullMask &&& (fullMask ^^^ rowsMask eq) by ac_rfl, hbase]
  suffices ∀ xs : List (Nat × Nat), xs.foldr (fun a acc =>
      let acc := acc &&& (fullMask ^^^ incompatibleMask a.2)
      if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc) Q =
      Q &&& (xs.foldr (fun a acc => (fullMask ^^^ incompatibleMask a.2) &&& acc) fullMask)
        &&& (xs.foldr (fun a acc => if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc) fullMask) by
    exact this pre
  intro xs
  induction xs with
  | nil => simp [hQ]
  | cons a xs ih =>
    simp only [List.foldr_cons, ih]
    split_ifs <;> ac_rfl

private theorem splitScan_roles {m k : Nat} {rs : List Nat} {pre : List (Nat × Nat)}
    {p : List Nat × List (Nat × Nat)} (h : p ∈ splitScan m k rs pre) :
    p.1 = rs.drop k ∧ p.2.map Prod.fst = pre.map Prod.fst ++ rs.take k := by
  induction k generalizing rs pre with
  | zero =>
    simp only [splitScan, List.mem_singleton] at h
    subst p
    simp
  | succ k ih =>
    cases rs with
    | nil =>
      simp only [splitScan, List.mem_singleton] at h
      subst p
      simp
    | cons r rs =>
      simp only [splitScan] at h
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      obtain ⟨h₁,h₂⟩ := ih ha
      simp only [List.drop_succ_cons, List.take_succ_cons, h₁, h₂,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
        and_self, eq_self_iff_true]

private theorem zip_projections (l : List (Nat × Nat)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    change (i,b) :: (l.map Prod.fst).zip (l.map Prod.snd) = (i,b) :: l
    rw [ih]

private def poolBlocks : List (List Nat) := [[7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 56], [57, 58, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 97, 98, 99, 100, 101, 102, 104, 105, 106], [108, 112, 113, 114, 116, 120, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 161, 162, 163, 164, 165, 166], [168, 169, 170, 172, 176, 177, 178, 180, 184, 193, 194, 195, 196, 197, 198, 200, 201, 202, 204, 208, 209, 210, 212, 216, 224, 225, 226, 228, 232, 240, 259, 261], [262, 263, 265, 266, 267, 268, 269, 270, 273, 274, 275, 276, 277, 278, 280, 281, 282, 284, 289, 290, 291, 292, 293, 294, 296, 297, 298, 300, 304, 305, 306, 308], [312, 321, 322, 323, 324, 325, 326, 328, 329, 330, 332, 336, 337, 338, 340, 344, 352, 353, 354, 356, 360, 368, 385, 386, 387, 388, 389, 390, 392, 393, 394, 396], [400, 401, 402, 404, 408, 416, 417, 418, 420, 424, 432, 448, 449, 450, 452, 456, 464, 480, 515, 517, 518, 519, 521, 522, 523, 524, 525, 526, 529, 530, 531, 532], [533, 534, 536, 537, 538, 540, 545, 546, 547, 548, 549, 550, 552, 553, 554, 556, 560, 561, 562, 564, 568, 577, 578, 579, 580, 581, 582, 584, 585, 586, 588, 592], [593, 594, 596, 600, 608, 609, 610, 612, 616, 624, 641, 642, 643, 644, 645, 646, 648, 649, 650, 652, 656, 657, 658, 660, 664, 672, 673, 674, 676, 680, 688, 704], [705, 706, 708, 712, 720, 736, 769, 770, 771, 772, 773, 774, 776, 777, 778, 780, 784, 785, 786, 788, 792, 800, 801, 802, 804, 808, 816, 832, 833, 834, 836, 840], [848, 864, 896, 897, 898, 900, 904, 912, 928, 960, 1027, 1029, 1030, 1031, 1033, 1034, 1035, 1036, 1037, 1038, 1041, 1042, 1043, 1044, 1045, 1046, 1048, 1049, 1050, 1052, 1057, 1058], [1059, 1060, 1061, 1062, 1064, 1065, 1066, 1068, 1072, 1073, 1074, 1076, 1080, 1089, 1090, 1091, 1092, 1093, 1094, 1096, 1097, 1098, 1100, 1104, 1105, 1106, 1108, 1112, 1120, 1121, 1122, 1124], [1128, 1136, 1153, 1154, 1155, 1156, 1157, 1158, 1160, 1161, 1162, 1164, 1168, 1169, 1170, 1172, 1176, 1184, 1185, 1186, 1188, 1192, 1200, 1216, 1217, 1218, 1220, 1224, 1232, 1248, 1281, 1282], [1283, 1284, 1285, 1286, 1288, 1289, 1290, 1292, 1296, 1297, 1298, 1300, 1304, 1312, 1313, 1314, 1316, 1320, 1328, 1344, 1345, 1346, 1348, 1352, 1360, 1376, 1408, 1409, 1410, 1412, 1416, 1424], [1440, 1472, 1537, 1538, 1539, 1540, 1541, 1542, 1544, 1545, 1546, 1548, 1552, 1553, 1554, 1556, 1560, 1568, 1569, 1570, 1572, 1576, 1584, 1600, 1601, 1602, 1604, 1608, 1616, 1632, 1664, 1665], [1666, 1668, 1672, 1680, 1696, 1728, 1792, 1793, 1794, 1796, 1800, 1808, 1824, 1856, 1920, 2051, 2053, 2054, 2055, 2057, 2058, 2059, 2060, 2061, 2062, 2065, 2066, 2067, 2068, 2069, 2070, 2072], [2073, 2074, 2076, 2081, 2082, 2083, 2084, 2085, 2086, 2088, 2089, 2090, 2092, 2096, 2097, 2098, 2100, 2104, 2113, 2114, 2115, 2116, 2117, 2118, 2120, 2121, 2122, 2124, 2128, 2129, 2130, 2132], [2136, 2144, 2145, 2146, 2148, 2152, 2160, 2177, 2178, 2179, 2180, 2181, 2182, 2184, 2185, 2186, 2188, 2192, 2193, 2194, 2196, 2200, 2208, 2209, 2210, 2212, 2216, 2224, 2240, 2241, 2242, 2244], [2248, 2256, 2272, 2305, 2306, 2307, 2308, 2309, 2310, 2312, 2313, 2314, 2316, 2320, 2321, 2322, 2324, 2328, 2336, 2337, 2338, 2340, 2344, 2352, 2368, 2369, 2370, 2372, 2376, 2384, 2400, 2432], [2433, 2434, 2436, 2440, 2448, 2464, 2496, 2561, 2562, 2563, 2564, 2565, 2566, 2568, 2569, 2570, 2572, 2576, 2577, 2578, 2580, 2584, 2592, 2593, 2594, 2596, 2600, 2608, 2624, 2625, 2626, 2628], [2632, 2640, 2656, 2688, 2689, 2690, 2692, 2696, 2704, 2720, 2752, 2816, 2817, 2818, 2820, 2824, 2832, 2848, 2880, 2944, 3073, 3074, 3075, 3076, 3077, 3078, 3080, 3081, 3082, 3084, 3088, 3089], [3090, 3092, 3096, 3104, 3105, 3106, 3108, 3112, 3120, 3136, 3137, 3138, 3140, 3144, 3152, 3168, 3200, 3201, 3202, 3204, 3208, 3216, 3232, 3264, 3328, 3329, 3330, 3332, 3336, 3344, 3360, 3392], [3456, 3584, 3585, 3586, 3588, 3592, 3600, 3616, 3648, 3712, 3840]]

private def poolAt (i : Nat) : Nat :=
  ((poolBlocks[i / 32]?).getD [])[i % 32]?.getD 0

private def compactPoints : List Nat := [0x4020204108950101020844a81020844a820844a84225444a92aad80808104225408104225410422542112a22549556c08104225410422542112a22549556c10422542112a22549556c2112a22549556c44a92aad92aadab77, 0x80404082112602020410893020410893041089308449889324d3681010208449810208449820844984224c4499269b410208449820844984224c4499269b420844984224c4499269b44224c4499269b489324d36a4d36cdbb, 0x10080810422380404082111c04082111c082111c1088e111c471c70202041088e02041088e041088e08447088e238e382041088e041088e08447088e238e3841088e08447088e238e388447088e238e3911c471c7471c771dd, 0x20101020843c0080810421e00810421e010421e0210f021e0781f8040408210f00408210f008210f01087810f03c0fc0408210f008210f01087810f03c0fc08210f01087810f03c0fc1087810f03c0fc21e0781f8781f87e1e, 0x4020204107c0010102083e00102083e002083e0041f003e007fe0008081041f00081041f001041f0020f801f003ff00081041f001041f0020f801f003ff001041f0020f801f003ff0020f801f003ff003e007fe007fe007fe0, 0x80404081f8000202040fc0002040fc00040fc0007e0003fff800001010207e00010207e000207e0003f0001fffc000010207e000207e0003f0001fffc0000207e0003f0001fffc00003f0001fffc00003fff800007ffff8000, 0x1008080fe0000040407f00000407f000007f000007ffffc0000000020203f80000203f800003f800003ffffe00000000203f800003f800003ffffe000000003f800003ffffe000000003ffffe000000003ffffffff800000000, 0x20100ff0000000807f80000007f80000007ffffff80000000000000403fc0000003fc0000003ffffffc00000000000003fc0000003ffffffc00000000000003ffffffc00000000000003fffffffffffffc00000000000000000, 0x401ff000000000ff8000000007ffffffff8000000000000000000007fc000000003ffffffffc000000000000000000003ffffffffc000000000000000000003ffffffffffffffffffffc0000000000000000000000000000000, 0x7fe00000000000fffffffffff8000000000000000000000000000007ffffffffffc000000000000000000000000000003fffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000, 0x7fffffffffffff000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def compactPoint (i : Nat) : Nat := compactPoints[i]?.getD 0

private def compactFull : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def compactMeets (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => compactPoint i ||| acc) 0

private def compactIncompat (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => acc |||
    (compactPoint i &&& ((a >>> (i+1)) <<< (i+1)).bitIndices.foldr
      (fun j acc => compactPoint j ||| acc) 0)) 0

private def compactRows (eq : Nat) : Nat :=
  eq.bitIndices.foldr (fun i acc => acc |||
    (compactPoint i &&& (compactFull ^^^ compactPoint (i+1)))) 0

private def compactCompat (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc => (compactFull ^^^ compactIncompat a.2) &&& acc) compactFull

private def compactMeet (m r role : Nat) (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc =>
    if mustMeet m r role pre a then acc &&& compactMeets a.2 else acc) compactFull

private def compactShort (m r role : Nat) (pre : List (Nat × Nat)) (compat eq : Nat) : Nat :=
  (compactFull ^^^ compactRows eq) &&& compat &&& compactMeet m r role pre

private def compactScan (m : Nat) : List Nat → List (Nat × Nat) → Nat → Nat → Bool
  | [], pre, _, _ => !completed m pre || paint (pre.map Prod.snd) (pre.map Prod.snd) []
  | role :: tail, pre, compat, eq =>
    (bitList 10 (compactShort m tail.length role pre compat eq) 0).all fun i =>
      let b := poolAt i
      !(looseAllowed m tail.length pre b && orderCandidate role pre b) ||
        compactScan m tail (pre ++ [(role,b)])
          (compat &&& (compactFull ^^^ compactIncompat b))
          (eq &&& (2047 ^^^ (b ^^^ (b >>> 1))))

private def fastCompactScan (m : Nat) (rs : List Nat) (pre : List (Nat × Nat)) : Bool :=
  compactScan m rs pre (compactCompat pre) (sameRows (pre.map Prod.snd))

private def Compress (original compact : Nat) : Prop :=
  ∀ i, i < 715 → compact.testBit i = original.testBit (poolAt i)

private theorem compressZero : Compress 0 0 := by
  intro i hi
  simp

private theorem compressOr {x y a b : Nat} (hx : Compress x a) (hy : Compress y b) :
    Compress (x ||| y) (a ||| b) := by
  intro i hi
  simp only [Nat.testBit_or, hx i hi, hy i hi]

private theorem compressAnd {x y a b : Nat} (hx : Compress x a) (hy : Compress y b) :
    Compress (x &&& y) (a &&& b) := by
  intro i hi
  simp only [Nat.testBit_and, hx i hi, hy i hi]

private theorem compressXor {x y a b : Nat} (hx : Compress x a) (hy : Compress y b) :
    Compress (x ^^^ y) (a ^^^ b) := by
  intro i hi
  simp only [Nat.testBit_xor, hx i hi, hy i hi]

private theorem compressFoldr {α : Type} (xs : List α) {a b : Nat} (base : Compress a b)
    {f g : α → Nat → Nat}
    (step : ∀ c x z, Compress x z → Compress (f c x) (g c z)) :
    Compress (xs.foldr f a) (xs.foldr g b) := by
  induction xs with
  | nil => exact base
  | cons c xs ih => exact step c _ _ ih

private theorem compactFull_bit {i : Nat} (hi : i < 715) : compactFull.testBit i = true := by
  have he : compactFull = (1 <<< 715) - 1 := by decide +kernel
  rw [he, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

private theorem bitList_sound {k b offset j : Nat} (hj : j ∈ bitList k b offset) :
    ∃ i < 2^k, b.testBit i = true ∧ j = offset + i := by
  induction k generalizing b offset j with
  | zero =>
    by_cases h : b.testBit 0 = true
    · simp [bitList, h] at hj
      exact ⟨0, by decide, h, by simpa using hj⟩
    · simp [bitList, Bool.eq_false_iff.mpr h] at hj
  | succ k ih =>
    by_cases hz : b = 0
    · subst b
      simp [bitList] at hj
    simp only [bitList, beq_iff_eq, if_neg hz, List.mem_append] at hj
    rcases hj with hj | hj
    · obtain ⟨i, hi, hb, he⟩ := ih hj
      rw [Nat.testBit_and] at hb
      refine ⟨i, ?_, (Bool.and_eq_true_iff.mp hb).1, he⟩
      rw [pow_succ]
      omega
    · obtain ⟨i, hi, hb, he⟩ := ih hj
      refine ⟨2^k+i, ?_, ?_, by omega⟩
      · rw [pow_succ]
        omega
      · simpa [Nat.testBit_shiftRight, Nat.add_comm] using hb

set_option maxRecDepth 32768 in
private theorem compactCompat_append (pre : List (Nat × Nat)) (p : Nat × Nat) :
    compactCompat (pre ++ [p]) = compactCompat pre &&& (compactFull ^^^ compactIncompat p.2) := by
  induction pre with
  | nil =>
    change (compactFull ^^^ compactIncompat p.2) &&& compactFull =
      compactFull &&& (compactFull ^^^ compactIncompat p.2)
    exact Nat.and_comm _ _
  | cons a pre ih =>
    simp only [compactCompat, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Nat.and_assoc]

private def prefixMasks (m : Nat) (rs : List Nat) : List (List Nat) :=
  (splitScan m 4 rs []).map (fun p => p.2.map Prod.snd)

private def checkPrefixes (m : Nat) (rs : List Nat) (ps : List (List Nat)) : Bool :=
  ps.all (fun p => fastCompactScan m (rs.drop 4) ((rs.take 4).zip p))

private theorem splitScan_masks_eq (m k : Nat) {rs ts : List Nat}
    (hlen : rs.length = ts.length) (htake : rs.take k = ts.take k)
    (pre : List (Nat × Nat)) :
    (splitScan m k rs pre).map (fun p => p.2.map Prod.snd) =
      (splitScan m k ts pre).map (fun p => p.2.map Prod.snd) := by
  induction k generalizing rs ts pre with
  | zero => simp [splitScan]
  | succ k ih =>
    cases rs with
    | nil =>
      have hnil : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst ts
      rfl
    | cons r rs =>
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        rcases htake with ⟨rfl, htake⟩
        simp only [splitScan, hlen, List.map_flatMap]
        congr 1
        funext b
        exact ih hlen htake _

private theorem prefixMasks_eq (m : Nat) {rs ts : List Nat}
    (hlen : rs.length = ts.length) (htake : rs.take 4 = ts.take 4) :
    prefixMasks m rs = prefixMasks m ts :=
  splitScan_masks_eq m 4 hlen htake []

private theorem checkPrefixes_append {m : Nat} {rs : List Nat} {ps qs : List (List Nat)}
    (hp : checkPrefixes m rs ps = true) (hq : checkPrefixes m rs qs = true) :
    checkPrefixes m rs (ps ++ qs) = true := by
  simp [checkPrefixes, List.all_append] at hp hq ⊢
  exact ⟨hp,hq⟩

private def p0Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24]
private def p0Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p0Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p0Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p0Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p0Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p0Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p0Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p0Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p0Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 596], [3840, 2272, 1176, 644], [3840, 2272, 1176, 646], [3840, 2272, 1176, 1092], [3840, 2272, 1176, 1094]]
private def p0Rows9 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054], [3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 1170], [3840, 2272, 2076, 2051]]
private def p1Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0]
private def p1Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p1Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p1Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p1Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p1Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p1Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p1Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p1Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p1Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 596], [3840, 2272, 1176, 644], [3840, 2272, 1176, 646], [3840, 2272, 1176, 1092], [3840, 2272, 1176, 1094]]
private def p1Rows9 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054], [3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 1170], [3840, 2272, 2076, 2051]]
private def p2Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7]
private def p2Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p2Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p2Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p2Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p2Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p2Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p2Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p2Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p2Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 596], [3840, 2272, 1176, 644], [3840, 2272, 1176, 646], [3840, 2272, 1176, 1092], [3840, 2272, 1176, 1094]]
private def p2Rows9 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054], [3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 1170], [3840, 2272, 2076, 2051]]
private def p3Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0]
private def p3Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p3Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p3Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p3Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p3Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p3Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p3Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p3Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p3Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p3Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p4Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0]
private def p4Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p4Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p4Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p4Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p4Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p4Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p4Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p4Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p4Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p4Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p5Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6]
private def p5Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p5Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p5Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p5Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p5Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p5Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p5Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p5Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p5Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p5Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p6Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6]
private def p6Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p6Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p6Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p6Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p6Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p6Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p6Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p6Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p6Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p6Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p7Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0]
private def p7Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p7Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p7Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p7Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p7Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p7Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p7Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p8Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0, 0]
private def p8Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p8Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p8Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p8Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p8Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p8Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p8Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p9Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6, 0]
private def p9Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p9Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p9Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p9Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p9Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p9Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p9Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p10Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6, 0]
private def p10Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p10Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p10Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p10Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p10Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p10Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p10Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p11Roles : List Nat := [17, 18, 19, 20, 5, 5, 5, 5, 5, 5, 5]
private def p11Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p11Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p11Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p11Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p11Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p11Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p11Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p12Roles : List Nat := [17, 18, 19, 4, 5, 4, 5, 4, 5, 5, 5]
private def p12Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p12Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p12Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p12Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p12Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p12Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p12Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p12Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p12Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p13Roles : List Nat := [17, 18, 3, 4, 5, 3, 4, 5, 3, 4, 5]
private def p13Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p13Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p13Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p13Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p13Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p13Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p13Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p13Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p13Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p14Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0, 0]
private def p14Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p14Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p14Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p14Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p14Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p14Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p14Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p15Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0, 0, 0]
private def p15Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p15Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p15Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p15Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p15Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p15Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p15Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p16Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6, 0, 0]
private def p16Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p16Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p16Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p16Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p16Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p16Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p16Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p17Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6, 0, 0]
private def p17Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p17Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p17Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p17Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p17Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p17Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p17Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p18Roles : List Nat := [17, 18, 19, 20, 5, 5, 5, 5, 5, 5, 5, 0]
private def p18Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p18Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p18Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p18Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p18Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p18Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p18Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p19Roles : List Nat := [17, 18, 19, 4, 5, 4, 5, 4, 5, 5, 5, 0]
private def p19Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p19Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p19Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p19Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p19Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p19Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p19Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p19Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p19Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p20Roles : List Nat := [17, 18, 3, 4, 5, 3, 4, 5, 3, 4, 5, 0]
private def p20Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p20Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p20Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p20Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p20Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p20Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p20Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p20Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p20Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p21Roles : List Nat := [17, 18, 19, 4, 4, 4, 4, 4, 4, 4, 4, 4]
private def p21Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p21Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p21Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p21Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p21Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p21Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p21Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p21Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p21Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p22Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 4, 4, 4, 4]
private def p22Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p22Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p22Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p22Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p22Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p22Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p22Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p22Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p22Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p23Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4]
private def p23Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p23Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p23Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p23Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p23Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p23Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p23Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p23Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p23Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p24Roles : List Nat := [17, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 4]
private def p24Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p24Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p24Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p24Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p24Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p24Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p24Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p24Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p24Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p25Roles : List Nat := [1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4]
private def p25Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p25Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p25Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p25Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p25Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p25Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p25Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p25Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p25Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p26Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0, 0, 0]
private def p26Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p26Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p26Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p26Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p27Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0, 0, 0, 0]
private def p27Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p27Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p27Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p27Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p28Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6, 0, 0, 0]
private def p28Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p28Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p28Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p28Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p29Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6, 0, 0, 0]
private def p29Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p29Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p29Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p29Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p30Roles : List Nat := [17, 18, 19, 20, 5, 5, 5, 5, 5, 5, 5, 0, 0]
private def p30Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p30Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p30Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p30Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p31Roles : List Nat := [17, 18, 19, 4, 5, 4, 5, 4, 5, 5, 5, 0, 0]
private def p31Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p31Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p31Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p31Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p32Roles : List Nat := [17, 18, 3, 4, 5, 3, 4, 5, 3, 4, 5, 0, 0]
private def p32Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p32Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p32Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p32Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p33Roles : List Nat := [17, 18, 19, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0]
private def p33Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p33Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p33Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p33Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p34Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 4, 4, 4, 4, 0]
private def p34Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p34Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p34Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p34Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p35Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 0]
private def p35Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p35Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p35Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p35Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p36Roles : List Nat := [17, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 4, 0]
private def p36Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p36Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p36Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p36Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p37Roles : List Nat := [1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 0]
private def p37Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p37Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p37Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p37Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p39Roles : List Nat := [17, 2, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3]
private def p39Rows0 : List (List Nat) := [[3584, 2432, 1344, 608], [3584, 2432, 1344, 624], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1072], [3584, 2432, 1344, 1080]]
private def p39Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 592], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1048]]
private def p39Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1104], [3584, 2432, 2144, 1112], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p39Rows3 : List (List Nat) := [[3584, 2432, 2160, 1096], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 560], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1048], [3584, 2496, 1312, 1168]]
private def p39Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 1064], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 560], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1048]]
private def p39Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1064], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p40Roles : List Nat := [17, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 3]
private def p40Rows0 : List (List Nat) := [[3584, 2432, 1344, 608], [3584, 2432, 1344, 624], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1072], [3584, 2432, 1344, 1080]]
private def p40Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 592], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1048]]
private def p40Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1104], [3584, 2432, 2144, 1112], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p40Rows3 : List (List Nat) := [[3584, 2432, 2160, 1096], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 560], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1048], [3584, 2496, 1312, 1168]]
private def p40Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 1064], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 560], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1048]]
private def p40Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1064], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p41Roles : List Nat := [1, 2, 3, 1, 2, 3, 1, 2, 3, 3, 3, 3, 3]
private def p41Rows0 : List (List Nat) := [[3584, 2432, 1344, 224], [3584, 2432, 1344, 240], [3584, 2432, 1344, 304], [3584, 2432, 1344, 312], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816]]
private def p41Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 208], [3584, 2432, 1376, 280], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p41Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 336], [3584, 2432, 2144, 344], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p41Rows3 : List (List Nat) := [[3584, 2432, 2160, 328], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 176], [3584, 2496, 1312, 280], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168]]
private def p41Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 296], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 112], [3840, 2240, 1184, 152], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656]]
private def p41Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 168], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p42Roles : List Nat := [1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 3, 2, 3]
private def p42Rows0 : List (List Nat) := [[3584, 2432, 1344, 224], [3584, 2432, 1344, 240], [3584, 2432, 1344, 304], [3584, 2432, 1344, 312], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816]]
private def p42Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 208], [3584, 2432, 1376, 280], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p42Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 336], [3584, 2432, 2144, 344], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p42Rows3 : List (List Nat) := [[3584, 2432, 2160, 328], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 176], [3584, 2496, 1312, 280], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168]]
private def p42Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 296], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 112], [3840, 2240, 1184, 152], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656]]
private def p42Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 168], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private theorem twoSingleton_no_thirteen {L T : Finset Block} (hL : QuadFrame L)
    (hTL : T ⊆ large L) (hT : T.card = 13) {A B : Block}
    (hA : A ∈ T) (hB : B ∈ T) (hAB : A ≠ B) (hmeet : (A ∩ B).Nonempty)
    (hAmeet : ∀ C ∈ T, C ≠ A → C ≠ B → (A ∩ C).Nonempty)
    (hBmeet : ∀ C ∈ T, C ≠ A → C ≠ B → (B ∩ C).Nonempty) : False := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  have inL {C : Block} (h : C ∈ T) : C ∈ L := (mem_filter.mp (hTL h)).1
  have larg {C : Block} (h : C ∈ T) : 3 ≤ C.card := (mem_filter.mp (hTL h)).2
  have common {C D : Block} (hC : C ∈ T) (hD : D ∈ T) (hne : C ≠ D)
      {u v : Point} (hu : u ∈ C ∩ D) (hv : v ∈ C ∩ D) : u = v :=
    Finset.card_le_one_iff.mp (QuadFrame.linear hL C (inL hC) D (inL hD) hne) hu hv
  let J := (T.erase A).erase B
  let S := J.filter fun C => x ∈ C
  let D := J.filter fun C => x ∉ C
  have hJ : J.card = 11 := by
    have hB' : B ∈ T.erase A := mem_erase.mpr ⟨hAB.symm,hB⟩
    change ((T.erase A).erase B).card = 11
    rw [card_erase_of_mem hB', card_erase_of_mem hA, hT]
  have memJ {C : Block} (hC : C ∈ J) : C ∈ T ∧ C ≠ A ∧ C ≠ B := by
    obtain ⟨hneB,hC'⟩ := mem_erase.mp hC
    obtain ⟨hneA,hC''⟩ := mem_erase.mp hC'
    exact ⟨hC'',hneA,hneB⟩
  have hSdisj : Set.PairwiseDisjoint (S : Set Block) (fun C => C.erase x) := by
    intro C hC E hE hne
    obtain ⟨hCJ,hxC⟩ := mem_filter.mp hC
    obtain ⟨hEJ,hxE⟩ := mem_filter.mp hE
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyC hyE
    obtain ⟨hne',hyC'⟩ := mem_erase.mp hyC
    have hyE' := (mem_erase.mp hyE).2
    exact hne' (common (memJ hCJ).1 (memJ hEJ).1 hne
      (mem_inter.mpr ⟨hyC',hyE'⟩) (mem_inter.mpr ⟨hxC,hxE⟩))
  have hSout : S.biUnion (fun C => C.erase x) ⊆ (univ : Finset Point) \ A := by
    intro y hy
    obtain ⟨C,hC,hyC⟩ := mem_biUnion.mp hy
    obtain ⟨hne,hyC'⟩ := mem_erase.mp hyC
    obtain ⟨hCJ,hxC⟩ := mem_filter.mp hC
    refine mem_sdiff.mpr ⟨mem_univ _, fun hyA => ?_⟩
    exact hne (common hA (memJ hCJ).1 (memJ hCJ).2.1.symm
      (mem_inter.mpr ⟨hyA,hyC'⟩) (mem_inter.mpr ⟨hxA,hxC⟩))
  have h9 : ((univ : Finset Point) \ A).card ≤ 9 := by
    have h12 : (univ : Finset Point).card = 12 := by decide
    rw [card_sdiff_of_subset (subset_univ A),h12]
    have hh := larg hA
    omega
  have hS : S.card ≤ 4 := by
    have hh : ∑ C ∈ S, 2 ≤ ∑ C ∈ S, (C.erase x).card := by
      apply Finset.sum_le_sum
      intro C hC
      obtain ⟨hCJ,hxC⟩ := mem_filter.mp hC
      have h3 := larg (memJ hCJ).1
      rw [card_erase_of_mem hxC]
      omega
    have h2S : S.card * 2 ≤ (S.biUnion fun C => C.erase x).card := by
      simpa only [Finset.sum_const, Nat.nsmul_eq_mul, ← card_biUnion hSdisj] using hh
    have hh' := (card_le_card hSout).trans h9
    omega
  let atMeet (P C : Block) : Point := if h : (P ∩ C).Nonempty then h.choose else x
  have atMeet_mem {P C : Block} (h : (P ∩ C).Nonempty) : atMeet P C ∈ P ∩ C := by
    unfold atMeet
    rw [dif_pos h]
    exact h.choose_spec
  let f (C : Block) : Point × Point := (atMeet A C, atMeet B C)
  have f_mem {C : Block} (hC : C ∈ D) :
      f C ∈ (A.erase x) ×ˢ (B.erase x) ∧ (f C).1 ∈ C ∧ (f C).2 ∈ C := by
    obtain ⟨hCJ,hxn⟩ := mem_filter.mp hC
    obtain ⟨hCT,hCA,hCB⟩ := memJ hCJ
    have h₁ := mem_inter.mp (atMeet_mem (hAmeet C hCT hCA hCB))
    have h₂ := mem_inter.mp (atMeet_mem (hBmeet C hCT hCA hCB))
    exact ⟨mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hxn (h ▸ h₁.2),h₁.1⟩,
      mem_erase.mpr ⟨fun h => hxn (h ▸ h₂.2),h₂.1⟩⟩,h₁.2,h₂.2⟩
  have hDcard : D.card ≤ (A.erase x).card * (B.erase x).card := by
    rw [← card_product]
    apply card_le_card_of_injOn f (fun _ h => (f_mem h).1)
    intro C hC E hE he
    obtain ⟨hCF,hC₁,hC₂⟩ := f_mem hC
    obtain ⟨_,hE₁,hE₂⟩ := f_mem hE
    by_contra hne
    have h₁ : (f C).1 ∈ C ∩ E := mem_inter.mpr ⟨hC₁,congrArg Prod.fst he ▸ hE₁⟩
    have h₂ : (f C).2 ∈ C ∩ E := mem_inter.mpr ⟨hC₂,congrArg Prod.snd he ▸ hE₂⟩
    have hf := common (memJ (mem_filter.mp hC).1).1 (memJ (mem_filter.mp hE).1).1 hne h₁ h₂
    obtain ⟨hFA,hFB⟩ := mem_product.mp hCF
    have hEq := common hA hB hAB
      (mem_inter.mpr ⟨(mem_erase.mp hFA).2,hf ▸ (mem_erase.mp hFB).2⟩) hx
    exact (mem_erase.mp hFA).1 hEq
  have hboth : ¬ (A.card = 4 ∧ B.card = 4) := by
    rintro ⟨hA4,hB4⟩
    have hquad : ({A,B} : Finset Block) ⊆ L.filter (fun b => b.card = 4) := by
      simp [insert_subset_iff, mem_filter, inL hA, inL hB,hA4,hB4]
    have hq := card_le_card hquad
    simp [hAB] at hq
    have hsize := card_le_card hTL
    have hb := QuadFrame.budget hL
    omega
  have hAmax := QuadFrame.maxSize hL A (inL hA)
  have hBmax := QuadFrame.maxSize hL B (inL hB)
  have h6 : (A.erase x).card * (B.erase x).card ≤ 6 := by
    rw [card_erase_of_mem hxA,card_erase_of_mem hxB]
    by_cases hA4 : A.card = 4
    · have hh : B.card - 1 ≤ 2 := by omega
      exact (Nat.mul_le_mul (show A.card - 1 ≤ 3 by omega) hh).trans (by decide)
    · have hh : A.card - 1 ≤ 2 := by omega
      exact (Nat.mul_le_mul hh (show B.card - 1 ≤ 3 by omega)).trans (by decide)
  have hpartition : S.card + D.card = J.card := card_filter_add_card_filter_not (s := J) (fun C => x ∈ C)
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk1 :
    ((List.range 715).map poolAt = pool) ∧
    (checkPrefixes 8 p0Roles p0Rows2 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows6 = true) ∧
    (prefixMasks 8 p0Roles = (p0Rows0 ++ p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9)) ∧
    (checkPrefixes 9 p1Roles p1Rows3 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows7 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows0 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows4 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows8 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows1 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows5 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows9 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows2 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows6 = true) ∧
    (prefixMasks 10 p4Roles = (p4Rows0 ++ p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9)) ∧
    (checkPrefixes 10 p5Roles p5Rows3 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows7 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows0 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows4 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows8 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows1 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows5 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows1 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows5 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows1 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows5 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows1 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows5 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows1 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows5 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows1 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows5 = true) ∧
    (prefixMasks 11 p12Roles = (p12Rows0 ++ p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8)) ∧
    (checkPrefixes 11 p13Roles p13Rows3 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows7 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows1 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows5 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows1 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows5 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows1 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows5 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows1 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows5 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows1 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows5 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows1 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows5 = true) ∧
    (prefixMasks 12 p19Roles = (p19Rows0 ++ p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8)) ∧
    (checkPrefixes 12 p20Roles p20Rows3 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows7 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows1 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows5 = true) ∧
    (prefixMasks 12 p21Roles = (p21Rows0 ++ p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8)) ∧
    (checkPrefixes 12 p22Roles p22Rows3 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows7 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows1 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows5 = true) ∧
    (prefixMasks 12 p23Roles = (p23Rows0 ++ p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8)) ∧
    (checkPrefixes 12 p24Roles p24Rows3 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows7 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows1 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows5 = true) ∧
    (prefixMasks 12 p25Roles = (p25Rows0 ++ p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8)) ∧
    (checkPrefixes 13 p26Roles p26Rows3 = true) ∧
    (checkPrefixes 13 p27Roles p27Rows2 = true) ∧
    (checkPrefixes 13 p28Roles p28Rows1 = true) ∧
    (checkPrefixes 13 p29Roles p29Rows0 = true) ∧
    (prefixMasks 13 p29Roles = (p29Rows0 ++ p29Rows1 ++ p29Rows2 ++ p29Rows3)) ∧
    (checkPrefixes 13 p30Roles p30Rows3 = true) ∧
    (checkPrefixes 13 p31Roles p31Rows2 = true) ∧
    (checkPrefixes 13 p32Roles p32Rows1 = true) ∧
    (checkPrefixes 13 p33Roles p33Rows0 = true) ∧
    (prefixMasks 13 p33Roles = (p33Rows0 ++ p33Rows1 ++ p33Rows2 ++ p33Rows3)) ∧
    (checkPrefixes 13 p34Roles p34Rows3 = true) ∧
    (checkPrefixes 13 p35Roles p35Rows2 = true) ∧
    (checkPrefixes 13 p36Roles p36Rows1 = true) ∧
    (checkPrefixes 13 p37Roles p37Rows0 = true) ∧
    (prefixMasks 13 p37Roles = (p37Rows0 ++ p37Rows1 ++ p37Rows2 ++ p37Rows3)) ∧
    (checkPrefixes 13 p39Roles p39Rows3 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows0 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows4 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows1 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows5 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows2 = true) ∧
    (prefixMasks 13 p42Roles = (p42Rows0 ++ p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5)) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk2 :
    ((List.range 12).all (fun n => (List.range 715).all
    (fun i => (compactPoint n).testBit i == (poolAt i).testBit n)) = true) ∧
    (checkPrefixes 8 p0Roles p0Rows3 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows7 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows0 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows4 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows8 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows1 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows5 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows9 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows2 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows6 = true) ∧
    (prefixMasks 10 p3Roles = (p3Rows0 ++ p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9)) ∧
    (checkPrefixes 10 p4Roles p4Rows3 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows7 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows0 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows4 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows8 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows1 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows5 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows9 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows2 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows6 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows2 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows6 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows2 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows6 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows2 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows6 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows2 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows6 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows2 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows6 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows0 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows4 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows8 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows2 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows6 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows2 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows6 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows2 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows6 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows2 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows6 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows2 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows6 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows2 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows6 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows0 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows4 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows8 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows2 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows6 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows0 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows4 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows8 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows2 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows6 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows0 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows4 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows8 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows2 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows6 = true) ∧
    (checkPrefixes 13 p26Roles p26Rows0 = true) ∧
    (prefixMasks 13 p26Roles = (p26Rows0 ++ p26Rows1 ++ p26Rows2 ++ p26Rows3)) ∧
    (checkPrefixes 13 p27Roles p27Rows3 = true) ∧
    (checkPrefixes 13 p28Roles p28Rows2 = true) ∧
    (checkPrefixes 13 p29Roles p29Rows1 = true) ∧
    (checkPrefixes 13 p30Roles p30Rows0 = true) ∧
    (prefixMasks 13 p30Roles = (p30Rows0 ++ p30Rows1 ++ p30Rows2 ++ p30Rows3)) ∧
    (checkPrefixes 13 p31Roles p31Rows3 = true) ∧
    (checkPrefixes 13 p32Roles p32Rows2 = true) ∧
    (checkPrefixes 13 p33Roles p33Rows1 = true) ∧
    (checkPrefixes 13 p34Roles p34Rows0 = true) ∧
    (prefixMasks 13 p34Roles = (p34Rows0 ++ p34Rows1 ++ p34Rows2 ++ p34Rows3)) ∧
    (checkPrefixes 13 p35Roles p35Rows3 = true) ∧
    (checkPrefixes 13 p36Roles p36Rows2 = true) ∧
    (checkPrefixes 13 p37Roles p37Rows1 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows0 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows4 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows1 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows5 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows2 = true) ∧
    (prefixMasks 13 p41Roles = (p41Rows0 ++ p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5)) ∧
    (checkPrefixes 13 p42Roles p42Rows3 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk3 :
    (checkPrefixes 8 p0Roles p0Rows0 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows4 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows8 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows1 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows5 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows9 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows2 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows6 = true) ∧
    (prefixMasks 9 p2Roles = (p2Rows0 ++ p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9)) ∧
    (checkPrefixes 10 p3Roles p3Rows3 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows7 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows0 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows4 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows8 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows1 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows5 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows9 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows2 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows6 = true) ∧
    (prefixMasks 10 p6Roles = (p6Rows0 ++ p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9)) ∧
    (checkPrefixes 11 p7Roles p7Rows3 = true) ∧
    (prefixMasks 11 p7Roles = (p7Rows0 ++ p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6)) ∧
    (checkPrefixes 11 p8Roles p8Rows3 = true) ∧
    (prefixMasks 11 p8Roles = (p8Rows0 ++ p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6)) ∧
    (checkPrefixes 11 p9Roles p9Rows3 = true) ∧
    (prefixMasks 11 p9Roles = (p9Rows0 ++ p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6)) ∧
    (checkPrefixes 11 p10Roles p10Rows3 = true) ∧
    (prefixMasks 11 p10Roles = (p10Rows0 ++ p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6)) ∧
    (checkPrefixes 11 p11Roles p11Rows3 = true) ∧
    (prefixMasks 11 p11Roles = (p11Rows0 ++ p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6)) ∧
    (checkPrefixes 11 p12Roles p12Rows3 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows7 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows1 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows5 = true) ∧
    (prefixMasks 11 p13Roles = (p13Rows0 ++ p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8)) ∧
    (checkPrefixes 12 p14Roles p14Rows3 = true) ∧
    (prefixMasks 12 p14Roles = (p14Rows0 ++ p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6)) ∧
    (checkPrefixes 12 p15Roles p15Rows3 = true) ∧
    (prefixMasks 12 p15Roles = (p15Rows0 ++ p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6)) ∧
    (checkPrefixes 12 p16Roles p16Rows3 = true) ∧
    (prefixMasks 12 p16Roles = (p16Rows0 ++ p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6)) ∧
    (checkPrefixes 12 p17Roles p17Rows3 = true) ∧
    (prefixMasks 12 p17Roles = (p17Rows0 ++ p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6)) ∧
    (checkPrefixes 12 p18Roles p18Rows3 = true) ∧
    (prefixMasks 12 p18Roles = (p18Rows0 ++ p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6)) ∧
    (checkPrefixes 12 p19Roles p19Rows3 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows7 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows1 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows5 = true) ∧
    (prefixMasks 12 p20Roles = (p20Rows0 ++ p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8)) ∧
    (checkPrefixes 12 p21Roles p21Rows3 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows7 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows1 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows5 = true) ∧
    (prefixMasks 12 p22Roles = (p22Rows0 ++ p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8)) ∧
    (checkPrefixes 12 p23Roles p23Rows3 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows7 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows1 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows5 = true) ∧
    (prefixMasks 12 p24Roles = (p24Rows0 ++ p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8)) ∧
    (checkPrefixes 12 p25Roles p25Rows3 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows7 = true) ∧
    (checkPrefixes 13 p26Roles p26Rows1 = true) ∧
    (checkPrefixes 13 p27Roles p27Rows0 = true) ∧
    (prefixMasks 13 p27Roles = (p27Rows0 ++ p27Rows1 ++ p27Rows2 ++ p27Rows3)) ∧
    (checkPrefixes 13 p28Roles p28Rows3 = true) ∧
    (checkPrefixes 13 p29Roles p29Rows2 = true) ∧
    (checkPrefixes 13 p30Roles p30Rows1 = true) ∧
    (checkPrefixes 13 p31Roles p31Rows0 = true) ∧
    (prefixMasks 13 p31Roles = (p31Rows0 ++ p31Rows1 ++ p31Rows2 ++ p31Rows3)) ∧
    (checkPrefixes 13 p32Roles p32Rows3 = true) ∧
    (checkPrefixes 13 p33Roles p33Rows2 = true) ∧
    (checkPrefixes 13 p34Roles p34Rows1 = true) ∧
    (checkPrefixes 13 p35Roles p35Rows0 = true) ∧
    (prefixMasks 13 p35Roles = (p35Rows0 ++ p35Rows1 ++ p35Rows2 ++ p35Rows3)) ∧
    (checkPrefixes 13 p36Roles p36Rows3 = true) ∧
    (checkPrefixes 13 p37Roles p37Rows2 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows1 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows5 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows2 = true) ∧
    (prefixMasks 13 p40Roles = (p40Rows0 ++ p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5)) ∧
    (checkPrefixes 13 p41Roles p41Rows3 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows0 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows4 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk4 :
    (checkPrefixes 8 p0Roles p0Rows1 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows5 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows9 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows2 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows6 = true) ∧
    (prefixMasks 9 p1Roles = (p1Rows0 ++ p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9)) ∧
    (checkPrefixes 9 p2Roles p2Rows3 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows7 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows0 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows4 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows8 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows1 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows5 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows9 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows2 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows6 = true) ∧
    (prefixMasks 10 p5Roles = (p5Rows0 ++ p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9)) ∧
    (checkPrefixes 10 p6Roles p6Rows3 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows7 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows0 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows4 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows0 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows4 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows0 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows4 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows0 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows4 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows0 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows4 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows0 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows4 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows8 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows2 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows6 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows0 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows4 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows0 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows4 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows0 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows4 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows0 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows4 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows0 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows4 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows0 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows4 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows8 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows2 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows6 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows0 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows4 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows8 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows2 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows6 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows0 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows4 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows8 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows2 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows6 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows0 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows4 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows8 = true) ∧
    (checkPrefixes 13 p26Roles p26Rows2 = true) ∧
    (checkPrefixes 13 p27Roles p27Rows1 = true) ∧
    (checkPrefixes 13 p28Roles p28Rows0 = true) ∧
    (prefixMasks 13 p28Roles = (p28Rows0 ++ p28Rows1 ++ p28Rows2 ++ p28Rows3)) ∧
    (checkPrefixes 13 p29Roles p29Rows3 = true) ∧
    (checkPrefixes 13 p30Roles p30Rows2 = true) ∧
    (checkPrefixes 13 p31Roles p31Rows1 = true) ∧
    (checkPrefixes 13 p32Roles p32Rows0 = true) ∧
    (prefixMasks 13 p32Roles = (p32Rows0 ++ p32Rows1 ++ p32Rows2 ++ p32Rows3)) ∧
    (checkPrefixes 13 p33Roles p33Rows3 = true) ∧
    (checkPrefixes 13 p34Roles p34Rows2 = true) ∧
    (checkPrefixes 13 p35Roles p35Rows1 = true) ∧
    (checkPrefixes 13 p36Roles p36Rows0 = true) ∧
    (prefixMasks 13 p36Roles = (p36Rows0 ++ p36Rows1 ++ p36Rows2 ++ p36Rows3)) ∧
    (checkPrefixes 13 p37Roles p37Rows3 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows2 = true) ∧
    (prefixMasks 13 p39Roles = (p39Rows0 ++ p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5)) ∧
    (checkPrefixes 13 p40Roles p40Rows3 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows0 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows4 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows1 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows5 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private theorem poolAt_list : (List.range 715).map poolAt = pool := grpChk1.1
private theorem compactPoints_checked : (List.range 12).all (fun n => (List.range 715).all
    (fun i => (compactPoint n).testBit i == (poolAt i).testBit n)) = true := grpChk2.1
private theorem p0Rows0Checked : checkPrefixes 8 p0Roles p0Rows0 = true := grpChk3.1
private theorem p0Rows1Checked : checkPrefixes 8 p0Roles p0Rows1 = true := grpChk4.1
private theorem p0Rows2Checked : checkPrefixes 8 p0Roles p0Rows2 = true := grpChk1.2.1
private theorem p0Rows3Checked : checkPrefixes 8 p0Roles p0Rows3 = true := grpChk2.2.1
private theorem p0Rows4Checked : checkPrefixes 8 p0Roles p0Rows4 = true := grpChk3.2.1
private theorem p0Rows5Checked : checkPrefixes 8 p0Roles p0Rows5 = true := grpChk4.2.1
private theorem p0Rows6Checked : checkPrefixes 8 p0Roles p0Rows6 = true := grpChk1.2.2.1
private theorem p0Rows7Checked : checkPrefixes 8 p0Roles p0Rows7 = true := grpChk2.2.2.1
private theorem p0Rows8Checked : checkPrefixes 8 p0Roles p0Rows8 = true := grpChk3.2.2.1
private theorem p0Rows9Checked : checkPrefixes 8 p0Roles p0Rows9 = true := grpChk4.2.2.1
private theorem p0Prefix : prefixMasks 8 p0Roles = (p0Rows0 ++ p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) := grpChk1.2.2.2.1
private theorem p1Rows0Checked : checkPrefixes 9 p1Roles p1Rows0 = true := grpChk2.2.2.2.1
private theorem p1Rows1Checked : checkPrefixes 9 p1Roles p1Rows1 = true := grpChk3.2.2.2.1
private theorem p1Rows2Checked : checkPrefixes 9 p1Roles p1Rows2 = true := grpChk4.2.2.2.1
private theorem p1Rows3Checked : checkPrefixes 9 p1Roles p1Rows3 = true := grpChk1.2.2.2.2.1
private theorem p1Rows4Checked : checkPrefixes 9 p1Roles p1Rows4 = true := grpChk2.2.2.2.2.1
private theorem p1Rows5Checked : checkPrefixes 9 p1Roles p1Rows5 = true := grpChk3.2.2.2.2.1
private theorem p1Rows6Checked : checkPrefixes 9 p1Roles p1Rows6 = true := grpChk4.2.2.2.2.1
private theorem p1Rows7Checked : checkPrefixes 9 p1Roles p1Rows7 = true := grpChk1.2.2.2.2.2.1
private theorem p1Rows8Checked : checkPrefixes 9 p1Roles p1Rows8 = true := grpChk2.2.2.2.2.2.1
private theorem p1Rows9Checked : checkPrefixes 9 p1Roles p1Rows9 = true := grpChk3.2.2.2.2.2.1
private theorem p1Prefix : prefixMasks 9 p1Roles = (p1Rows0 ++ p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) := grpChk4.2.2.2.2.2.1
private theorem p2Rows0Checked : checkPrefixes 9 p2Roles p2Rows0 = true := grpChk1.2.2.2.2.2.2.1
private theorem p2Rows1Checked : checkPrefixes 9 p2Roles p2Rows1 = true := grpChk2.2.2.2.2.2.2.1
private theorem p2Rows2Checked : checkPrefixes 9 p2Roles p2Rows2 = true := grpChk3.2.2.2.2.2.2.1
private theorem p2Rows3Checked : checkPrefixes 9 p2Roles p2Rows3 = true := grpChk4.2.2.2.2.2.2.1
private theorem p2Rows4Checked : checkPrefixes 9 p2Roles p2Rows4 = true := grpChk1.2.2.2.2.2.2.2.1
private theorem p2Rows5Checked : checkPrefixes 9 p2Roles p2Rows5 = true := grpChk2.2.2.2.2.2.2.2.1
private theorem p2Rows6Checked : checkPrefixes 9 p2Roles p2Rows6 = true := grpChk3.2.2.2.2.2.2.2.1
private theorem p2Rows7Checked : checkPrefixes 9 p2Roles p2Rows7 = true := grpChk4.2.2.2.2.2.2.2.1
private theorem p2Rows8Checked : checkPrefixes 9 p2Roles p2Rows8 = true := grpChk1.2.2.2.2.2.2.2.2.1
private theorem p2Rows9Checked : checkPrefixes 9 p2Roles p2Rows9 = true := grpChk2.2.2.2.2.2.2.2.2.1
private theorem p2Prefix : prefixMasks 9 p2Roles = (p2Rows0 ++ p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) := grpChk3.2.2.2.2.2.2.2.2.1
private theorem p3Rows0Checked : checkPrefixes 10 p3Roles p3Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.1
private theorem p3Rows1Checked : checkPrefixes 10 p3Roles p3Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows2Checked : checkPrefixes 10 p3Roles p3Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows3Checked : checkPrefixes 10 p3Roles p3Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows4Checked : checkPrefixes 10 p3Roles p3Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows5Checked : checkPrefixes 10 p3Roles p3Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows6Checked : checkPrefixes 10 p3Roles p3Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows7Checked : checkPrefixes 10 p3Roles p3Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows8Checked : checkPrefixes 10 p3Roles p3Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows9Checked : checkPrefixes 10 p3Roles p3Rows9 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Prefix : prefixMasks 10 p3Roles = (p3Rows0 ++ p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows0Checked : checkPrefixes 10 p4Roles p4Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows1Checked : checkPrefixes 10 p4Roles p4Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows2Checked : checkPrefixes 10 p4Roles p4Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows3Checked : checkPrefixes 10 p4Roles p4Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows4Checked : checkPrefixes 10 p4Roles p4Rows4 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows5Checked : checkPrefixes 10 p4Roles p4Rows5 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows6Checked : checkPrefixes 10 p4Roles p4Rows6 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows7Checked : checkPrefixes 10 p4Roles p4Rows7 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows8Checked : checkPrefixes 10 p4Roles p4Rows8 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows9Checked : checkPrefixes 10 p4Roles p4Rows9 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Prefix : prefixMasks 10 p4Roles = (p4Rows0 ++ p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows0Checked : checkPrefixes 10 p5Roles p5Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows1Checked : checkPrefixes 10 p5Roles p5Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows2Checked : checkPrefixes 10 p5Roles p5Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows3Checked : checkPrefixes 10 p5Roles p5Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows4Checked : checkPrefixes 10 p5Roles p5Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows5Checked : checkPrefixes 10 p5Roles p5Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows6Checked : checkPrefixes 10 p5Roles p5Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows7Checked : checkPrefixes 10 p5Roles p5Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows8Checked : checkPrefixes 10 p5Roles p5Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows9Checked : checkPrefixes 10 p5Roles p5Rows9 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Prefix : prefixMasks 10 p5Roles = (p5Rows0 ++ p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows0Checked : checkPrefixes 10 p6Roles p6Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows1Checked : checkPrefixes 10 p6Roles p6Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows2Checked : checkPrefixes 10 p6Roles p6Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows3Checked : checkPrefixes 10 p6Roles p6Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows4Checked : checkPrefixes 10 p6Roles p6Rows4 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows5Checked : checkPrefixes 10 p6Roles p6Rows5 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows6Checked : checkPrefixes 10 p6Roles p6Rows6 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows7Checked : checkPrefixes 10 p6Roles p6Rows7 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows8Checked : checkPrefixes 10 p6Roles p6Rows8 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows9Checked : checkPrefixes 10 p6Roles p6Rows9 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Prefix : prefixMasks 10 p6Roles = (p6Rows0 ++ p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows0Checked : checkPrefixes 11 p7Roles p7Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows1Checked : checkPrefixes 11 p7Roles p7Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows2Checked : checkPrefixes 11 p7Roles p7Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows3Checked : checkPrefixes 11 p7Roles p7Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows4Checked : checkPrefixes 11 p7Roles p7Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows5Checked : checkPrefixes 11 p7Roles p7Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows6Checked : checkPrefixes 11 p7Roles p7Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Prefix : prefixMasks 11 p7Roles = (p7Rows0 ++ p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows0Checked : checkPrefixes 11 p8Roles p8Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows1Checked : checkPrefixes 11 p8Roles p8Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows2Checked : checkPrefixes 11 p8Roles p8Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows3Checked : checkPrefixes 11 p8Roles p8Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows4Checked : checkPrefixes 11 p8Roles p8Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows5Checked : checkPrefixes 11 p8Roles p8Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows6Checked : checkPrefixes 11 p8Roles p8Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Prefix : prefixMasks 11 p8Roles = (p8Rows0 ++ p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows0Checked : checkPrefixes 11 p9Roles p9Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows1Checked : checkPrefixes 11 p9Roles p9Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows2Checked : checkPrefixes 11 p9Roles p9Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows3Checked : checkPrefixes 11 p9Roles p9Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows4Checked : checkPrefixes 11 p9Roles p9Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows5Checked : checkPrefixes 11 p9Roles p9Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows6Checked : checkPrefixes 11 p9Roles p9Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Prefix : prefixMasks 11 p9Roles = (p9Rows0 ++ p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows0Checked : checkPrefixes 11 p10Roles p10Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows1Checked : checkPrefixes 11 p10Roles p10Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows2Checked : checkPrefixes 11 p10Roles p10Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows3Checked : checkPrefixes 11 p10Roles p10Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows4Checked : checkPrefixes 11 p10Roles p10Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows5Checked : checkPrefixes 11 p10Roles p10Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows6Checked : checkPrefixes 11 p10Roles p10Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Prefix : prefixMasks 11 p10Roles = (p10Rows0 ++ p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows0Checked : checkPrefixes 11 p11Roles p11Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows1Checked : checkPrefixes 11 p11Roles p11Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows2Checked : checkPrefixes 11 p11Roles p11Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows3Checked : checkPrefixes 11 p11Roles p11Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows4Checked : checkPrefixes 11 p11Roles p11Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows5Checked : checkPrefixes 11 p11Roles p11Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows6Checked : checkPrefixes 11 p11Roles p11Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Prefix : prefixMasks 11 p11Roles = (p11Rows0 ++ p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows0Checked : checkPrefixes 11 p12Roles p12Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows1Checked : checkPrefixes 11 p12Roles p12Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows2Checked : checkPrefixes 11 p12Roles p12Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows3Checked : checkPrefixes 11 p12Roles p12Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows4Checked : checkPrefixes 11 p12Roles p12Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows5Checked : checkPrefixes 11 p12Roles p12Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows6Checked : checkPrefixes 11 p12Roles p12Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows7Checked : checkPrefixes 11 p12Roles p12Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows8Checked : checkPrefixes 11 p12Roles p12Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Prefix : prefixMasks 11 p12Roles = (p12Rows0 ++ p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows0Checked : checkPrefixes 11 p13Roles p13Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows1Checked : checkPrefixes 11 p13Roles p13Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows2Checked : checkPrefixes 11 p13Roles p13Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows3Checked : checkPrefixes 11 p13Roles p13Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows4Checked : checkPrefixes 11 p13Roles p13Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows5Checked : checkPrefixes 11 p13Roles p13Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows6Checked : checkPrefixes 11 p13Roles p13Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows7Checked : checkPrefixes 11 p13Roles p13Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows8Checked : checkPrefixes 11 p13Roles p13Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Prefix : prefixMasks 11 p13Roles = (p13Rows0 ++ p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows0Checked : checkPrefixes 12 p14Roles p14Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows1Checked : checkPrefixes 12 p14Roles p14Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows2Checked : checkPrefixes 12 p14Roles p14Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows3Checked : checkPrefixes 12 p14Roles p14Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows4Checked : checkPrefixes 12 p14Roles p14Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows5Checked : checkPrefixes 12 p14Roles p14Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows6Checked : checkPrefixes 12 p14Roles p14Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Prefix : prefixMasks 12 p14Roles = (p14Rows0 ++ p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows0Checked : checkPrefixes 12 p15Roles p15Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows1Checked : checkPrefixes 12 p15Roles p15Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows2Checked : checkPrefixes 12 p15Roles p15Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows3Checked : checkPrefixes 12 p15Roles p15Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows4Checked : checkPrefixes 12 p15Roles p15Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows5Checked : checkPrefixes 12 p15Roles p15Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows6Checked : checkPrefixes 12 p15Roles p15Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Prefix : prefixMasks 12 p15Roles = (p15Rows0 ++ p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows0Checked : checkPrefixes 12 p16Roles p16Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows1Checked : checkPrefixes 12 p16Roles p16Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows2Checked : checkPrefixes 12 p16Roles p16Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows3Checked : checkPrefixes 12 p16Roles p16Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows4Checked : checkPrefixes 12 p16Roles p16Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows5Checked : checkPrefixes 12 p16Roles p16Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows6Checked : checkPrefixes 12 p16Roles p16Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Prefix : prefixMasks 12 p16Roles = (p16Rows0 ++ p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows0Checked : checkPrefixes 12 p17Roles p17Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows1Checked : checkPrefixes 12 p17Roles p17Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows2Checked : checkPrefixes 12 p17Roles p17Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows3Checked : checkPrefixes 12 p17Roles p17Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows4Checked : checkPrefixes 12 p17Roles p17Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows5Checked : checkPrefixes 12 p17Roles p17Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows6Checked : checkPrefixes 12 p17Roles p17Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Prefix : prefixMasks 12 p17Roles = (p17Rows0 ++ p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows0Checked : checkPrefixes 12 p18Roles p18Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows1Checked : checkPrefixes 12 p18Roles p18Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows2Checked : checkPrefixes 12 p18Roles p18Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows3Checked : checkPrefixes 12 p18Roles p18Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows4Checked : checkPrefixes 12 p18Roles p18Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows5Checked : checkPrefixes 12 p18Roles p18Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows6Checked : checkPrefixes 12 p18Roles p18Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Prefix : prefixMasks 12 p18Roles = (p18Rows0 ++ p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows0Checked : checkPrefixes 12 p19Roles p19Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows1Checked : checkPrefixes 12 p19Roles p19Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows2Checked : checkPrefixes 12 p19Roles p19Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows3Checked : checkPrefixes 12 p19Roles p19Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows4Checked : checkPrefixes 12 p19Roles p19Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows5Checked : checkPrefixes 12 p19Roles p19Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows6Checked : checkPrefixes 12 p19Roles p19Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows7Checked : checkPrefixes 12 p19Roles p19Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows8Checked : checkPrefixes 12 p19Roles p19Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Prefix : prefixMasks 12 p19Roles = (p19Rows0 ++ p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows0Checked : checkPrefixes 12 p20Roles p20Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows1Checked : checkPrefixes 12 p20Roles p20Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows2Checked : checkPrefixes 12 p20Roles p20Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows3Checked : checkPrefixes 12 p20Roles p20Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows4Checked : checkPrefixes 12 p20Roles p20Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows5Checked : checkPrefixes 12 p20Roles p20Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows6Checked : checkPrefixes 12 p20Roles p20Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows7Checked : checkPrefixes 12 p20Roles p20Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows8Checked : checkPrefixes 12 p20Roles p20Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Prefix : prefixMasks 12 p20Roles = (p20Rows0 ++ p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows0Checked : checkPrefixes 12 p21Roles p21Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows1Checked : checkPrefixes 12 p21Roles p21Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows2Checked : checkPrefixes 12 p21Roles p21Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows3Checked : checkPrefixes 12 p21Roles p21Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows4Checked : checkPrefixes 12 p21Roles p21Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows5Checked : checkPrefixes 12 p21Roles p21Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows6Checked : checkPrefixes 12 p21Roles p21Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows7Checked : checkPrefixes 12 p21Roles p21Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows8Checked : checkPrefixes 12 p21Roles p21Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Prefix : prefixMasks 12 p21Roles = (p21Rows0 ++ p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows0Checked : checkPrefixes 12 p22Roles p22Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows1Checked : checkPrefixes 12 p22Roles p22Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows2Checked : checkPrefixes 12 p22Roles p22Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows3Checked : checkPrefixes 12 p22Roles p22Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows4Checked : checkPrefixes 12 p22Roles p22Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows5Checked : checkPrefixes 12 p22Roles p22Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows6Checked : checkPrefixes 12 p22Roles p22Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows7Checked : checkPrefixes 12 p22Roles p22Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows8Checked : checkPrefixes 12 p22Roles p22Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Prefix : prefixMasks 12 p22Roles = (p22Rows0 ++ p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows0Checked : checkPrefixes 12 p23Roles p23Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows1Checked : checkPrefixes 12 p23Roles p23Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows2Checked : checkPrefixes 12 p23Roles p23Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows3Checked : checkPrefixes 12 p23Roles p23Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows4Checked : checkPrefixes 12 p23Roles p23Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows5Checked : checkPrefixes 12 p23Roles p23Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows6Checked : checkPrefixes 12 p23Roles p23Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows7Checked : checkPrefixes 12 p23Roles p23Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows8Checked : checkPrefixes 12 p23Roles p23Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Prefix : prefixMasks 12 p23Roles = (p23Rows0 ++ p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows0Checked : checkPrefixes 12 p24Roles p24Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows1Checked : checkPrefixes 12 p24Roles p24Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows2Checked : checkPrefixes 12 p24Roles p24Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows3Checked : checkPrefixes 12 p24Roles p24Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows4Checked : checkPrefixes 12 p24Roles p24Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows5Checked : checkPrefixes 12 p24Roles p24Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows6Checked : checkPrefixes 12 p24Roles p24Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows7Checked : checkPrefixes 12 p24Roles p24Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows8Checked : checkPrefixes 12 p24Roles p24Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Prefix : prefixMasks 12 p24Roles = (p24Rows0 ++ p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows0Checked : checkPrefixes 12 p25Roles p25Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows1Checked : checkPrefixes 12 p25Roles p25Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows2Checked : checkPrefixes 12 p25Roles p25Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows3Checked : checkPrefixes 12 p25Roles p25Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows4Checked : checkPrefixes 12 p25Roles p25Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows5Checked : checkPrefixes 12 p25Roles p25Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows6Checked : checkPrefixes 12 p25Roles p25Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows7Checked : checkPrefixes 12 p25Roles p25Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows8Checked : checkPrefixes 12 p25Roles p25Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Prefix : prefixMasks 12 p25Roles = (p25Rows0 ++ p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows0Checked : checkPrefixes 13 p26Roles p26Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows1Checked : checkPrefixes 13 p26Roles p26Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows2Checked : checkPrefixes 13 p26Roles p26Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows3Checked : checkPrefixes 13 p26Roles p26Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Prefix : prefixMasks 13 p26Roles = (p26Rows0 ++ p26Rows1 ++ p26Rows2 ++ p26Rows3) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows0Checked : checkPrefixes 13 p27Roles p27Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows1Checked : checkPrefixes 13 p27Roles p27Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows2Checked : checkPrefixes 13 p27Roles p27Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows3Checked : checkPrefixes 13 p27Roles p27Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Prefix : prefixMasks 13 p27Roles = (p27Rows0 ++ p27Rows1 ++ p27Rows2 ++ p27Rows3) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows0Checked : checkPrefixes 13 p28Roles p28Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows1Checked : checkPrefixes 13 p28Roles p28Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows2Checked : checkPrefixes 13 p28Roles p28Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows3Checked : checkPrefixes 13 p28Roles p28Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Prefix : prefixMasks 13 p28Roles = (p28Rows0 ++ p28Rows1 ++ p28Rows2 ++ p28Rows3) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows0Checked : checkPrefixes 13 p29Roles p29Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows1Checked : checkPrefixes 13 p29Roles p29Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows2Checked : checkPrefixes 13 p29Roles p29Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows3Checked : checkPrefixes 13 p29Roles p29Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Prefix : prefixMasks 13 p29Roles = (p29Rows0 ++ p29Rows1 ++ p29Rows2 ++ p29Rows3) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows0Checked : checkPrefixes 13 p30Roles p30Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows1Checked : checkPrefixes 13 p30Roles p30Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows2Checked : checkPrefixes 13 p30Roles p30Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows3Checked : checkPrefixes 13 p30Roles p30Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Prefix : prefixMasks 13 p30Roles = (p30Rows0 ++ p30Rows1 ++ p30Rows2 ++ p30Rows3) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows0Checked : checkPrefixes 13 p31Roles p31Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows1Checked : checkPrefixes 13 p31Roles p31Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows2Checked : checkPrefixes 13 p31Roles p31Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows3Checked : checkPrefixes 13 p31Roles p31Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Prefix : prefixMasks 13 p31Roles = (p31Rows0 ++ p31Rows1 ++ p31Rows2 ++ p31Rows3) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows0Checked : checkPrefixes 13 p32Roles p32Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows1Checked : checkPrefixes 13 p32Roles p32Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows2Checked : checkPrefixes 13 p32Roles p32Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows3Checked : checkPrefixes 13 p32Roles p32Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Prefix : prefixMasks 13 p32Roles = (p32Rows0 ++ p32Rows1 ++ p32Rows2 ++ p32Rows3) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows0Checked : checkPrefixes 13 p33Roles p33Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows1Checked : checkPrefixes 13 p33Roles p33Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows2Checked : checkPrefixes 13 p33Roles p33Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows3Checked : checkPrefixes 13 p33Roles p33Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Prefix : prefixMasks 13 p33Roles = (p33Rows0 ++ p33Rows1 ++ p33Rows2 ++ p33Rows3) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows0Checked : checkPrefixes 13 p34Roles p34Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows1Checked : checkPrefixes 13 p34Roles p34Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows2Checked : checkPrefixes 13 p34Roles p34Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows3Checked : checkPrefixes 13 p34Roles p34Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Prefix : prefixMasks 13 p34Roles = (p34Rows0 ++ p34Rows1 ++ p34Rows2 ++ p34Rows3) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows0Checked : checkPrefixes 13 p35Roles p35Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows1Checked : checkPrefixes 13 p35Roles p35Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows2Checked : checkPrefixes 13 p35Roles p35Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows3Checked : checkPrefixes 13 p35Roles p35Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Prefix : prefixMasks 13 p35Roles = (p35Rows0 ++ p35Rows1 ++ p35Rows2 ++ p35Rows3) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows0Checked : checkPrefixes 13 p36Roles p36Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows1Checked : checkPrefixes 13 p36Roles p36Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows2Checked : checkPrefixes 13 p36Roles p36Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows3Checked : checkPrefixes 13 p36Roles p36Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Prefix : prefixMasks 13 p36Roles = (p36Rows0 ++ p36Rows1 ++ p36Rows2 ++ p36Rows3) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows0Checked : checkPrefixes 13 p37Roles p37Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows1Checked : checkPrefixes 13 p37Roles p37Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows2Checked : checkPrefixes 13 p37Roles p37Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows3Checked : checkPrefixes 13 p37Roles p37Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Prefix : prefixMasks 13 p37Roles = (p37Rows0 ++ p37Rows1 ++ p37Rows2 ++ p37Rows3) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows0Checked : checkPrefixes 13 p39Roles p39Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows1Checked : checkPrefixes 13 p39Roles p39Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows2Checked : checkPrefixes 13 p39Roles p39Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows3Checked : checkPrefixes 13 p39Roles p39Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows4Checked : checkPrefixes 13 p39Roles p39Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows5Checked : checkPrefixes 13 p39Roles p39Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Prefix : prefixMasks 13 p39Roles = (p39Rows0 ++ p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows0Checked : checkPrefixes 13 p40Roles p40Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows1Checked : checkPrefixes 13 p40Roles p40Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows2Checked : checkPrefixes 13 p40Roles p40Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows3Checked : checkPrefixes 13 p40Roles p40Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows4Checked : checkPrefixes 13 p40Roles p40Rows4 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows5Checked : checkPrefixes 13 p40Roles p40Rows5 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Prefix : prefixMasks 13 p40Roles = (p40Rows0 ++ p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows0Checked : checkPrefixes 13 p41Roles p41Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows1Checked : checkPrefixes 13 p41Roles p41Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows2Checked : checkPrefixes 13 p41Roles p41Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows3Checked : checkPrefixes 13 p41Roles p41Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows4Checked : checkPrefixes 13 p41Roles p41Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows5Checked : checkPrefixes 13 p41Roles p41Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Prefix : prefixMasks 13 p41Roles = (p41Rows0 ++ p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows0Checked : checkPrefixes 13 p42Roles p42Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows1Checked : checkPrefixes 13 p42Roles p42Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows2Checked : checkPrefixes 13 p42Roles p42Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows3Checked : checkPrefixes 13 p42Roles p42Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem p42Rows4Checked : checkPrefixes 13 p42Roles p42Rows4 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem p42Rows5Checked : checkPrefixes 13 p42Roles p42Rows5 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem p42Prefix : prefixMasks 13 p42Roles = (p42Rows0 ++ p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem poolAt_mem {i : Nat} (hi : i < 715) : poolAt i ∈ pool := by
  rw [← poolAt_list]
  exact List.mem_map_of_mem (List.mem_range.mpr hi)

private theorem poolAt_bound {i : Nat} (hi : i < 715) : poolAt i < 4096 :=
  List.mem_range.mp (List.mem_filter.mp (poolAt_mem hi)).1

private theorem poolAt_cover {b : Nat} (hb : b ∈ pool) : ∃ i < 715, poolAt i = b := by
  rw [← poolAt_list] at hb
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hb
  exact ⟨i, List.mem_range.mp hi, he⟩

private theorem compressPoint (n : Nat) : Compress (pointMask n) (compactPoint n) := by
  intro i hi
  by_cases hn : n < 12
  · have h := List.all_eq_true.mp (List.all_eq_true.mp compactPoints_checked n
      (List.mem_range.mpr hn)) i (List.mem_range.mpr hi)
    exact (beq_iff_eq.mp h).trans (pointMask_bit hn (poolAt_bound hi)).symm
  · have ht := Nat.le_of_not_gt hn
    have hp : pointsMask.length ≤ n := ht
    have hc : compactPoints.length ≤ n := ht
    simp [pointMask, compactPoint, List.getElem?_eq_none hp, List.getElem?_eq_none hc]

private theorem compressFull : Compress fullMask compactFull := by
  intro i hi
  rw [compactFull_bit hi, fullMask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true (poolAt_bound hi)]

private theorem compressPool : Compress poolMask compactFull := by
  intro i hi
  have hm := List.mem_filter.mp (poolAt_mem hi)
  have hpool := (beq_iff_eq.mp (List.all_eq_true.mp poolMask_checked _ hm.1)).trans hm.2
  rw [compactFull_bit hi, hpool]

private theorem compressMeets (a : Nat) : Compress (meetsMask a) (compactMeets a) := by
  unfold meetsMask compactMeets
  exact compressFoldr _ compressZero (fun j _ _ h => compressOr (compressPoint j) h)

private theorem compressIncompat (a : Nat) : Compress (incompatibleMask a) (compactIncompat a) := by
  unfold incompatibleMask compactIncompat
  apply compressFoldr _ compressZero
  intro i x z h
  apply compressOr h
  apply compressAnd (compressPoint i)
  exact compressFoldr _ compressZero (fun j _ _ h => compressOr (compressPoint j) h)

private theorem compressRows (eq : Nat) : Compress (rowsMask eq) (compactRows eq) := by
  unfold rowsMask compactRows
  exact compressFoldr _ compressZero (fun i _ _ h =>
    compressOr h (compressAnd (compressPoint i) (compressXor compressFull (compressPoint (i+1)))))

private theorem compressCompat (pre : List (Nat × Nat)) : Compress (compatMask pre) (compactCompat pre) := by
  unfold compatMask compactCompat
  exact compressFoldr _ compressFull (fun a _ _ h =>
    compressAnd (compressXor compressFull (compressIncompat a.2)) h)

private theorem compressMeet (m r role : Nat) (pre : List (Nat × Nat)) :
    Compress (meetMask m r role pre) (compactMeet m r role pre) := by
  unfold meetMask compactMeet
  apply compressFoldr _ compressFull
  intro a x z h
  split <;> first | exact h | exact compressAnd h (compressMeets a.2)

private theorem compressShort (m r role eq : Nat) (pre : List (Nat × Nat)) :
    Compress (shortCached m r role pre (compatMask pre) eq)
      (compactShort m r role pre (compactCompat pre) eq) := by
  have h := compressAnd (compressAnd
    (compressAnd compressPool (compressXor compressFull (compressRows eq))) (compressCompat pre))
      (compressMeet m r role pre)
  intro i hi
  simpa only [shortCached, compactShort, Nat.testBit_and, compactFull_bit hi, Bool.true_and] using h i hi

set_option maxRecDepth 32768 in
private theorem fastCompactScan_sound (m : Nat) (rs : List Nat) (pre : List (Nat × Nat))
    (h : fastCompactScan m rs pre = true) : scan m rs pre = true := by
  induction rs generalizing pre with
  | nil => exact h
  | cons role tail ih =>
    simp only [fastCompactScan, compactScan] at h
    unfold scan
    apply List.all_eq_true.mpr
    intro b hb
    by_cases ha : (allowed m tail.length role pre b && orderCandidate role pre b) = true
    · simp only [ha, Bool.not_true, Bool.false_or]
      apply ih
      have hp := Bool.and_eq_true_iff.mp ha
      have hl : (looseAllowed m tail.length pre b && orderCandidate role pre b) = true := by
        have h' := hp.1
        simp only [allowed, Bool.and_eq_true] at h'
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h'.1.1.2,h'.1.2⟩,hp.2⟩
      obtain ⟨j, hj, hbit, he⟩ := bitList_sound hb
      have hbnd : b < 4096 := by simpa [he] using hj
      have hbit' : (shortCached m tail.length role pre (compatMask pre)
          (sameRows (pre.map Prod.snd))).testBit b = true := by
        rw [← shortlistCache_equivalent]
        simpa [he] using hbit
      have hpool : b ∈ pool := by
        have hlp : b ∈ List.range 4096 := List.mem_range.mpr hbnd
        have hpool := beq_iff_eq.mp (List.all_eq_true.mp poolMask_checked b hlp)
        simp only [shortCached, Nat.testBit_and, Bool.and_eq_true] at hbit'
        exact List.mem_filter.mpr ⟨hlp, hpool.symm.trans hbit'.1.1.1⟩
      obtain ⟨i, hi, rfl⟩ := poolAt_cover hpool
      have hc := (compressShort m tail.length role (sameRows (pre.map Prod.snd)) pre i hi).trans hbit'
      have hi' : i < 2^10 := hi.trans (by decide)
      have hmem : i ∈ bitList 10 (compactShort m tail.length role pre (compactCompat pre)
          (sameRows (pre.map Prod.snd))) 0 := by
        simpa only [Nat.zero_add] using bitList_complete (offset := 0) hi' hc
      have hh := List.all_eq_true.mp h i hmem
      rw [hl, Bool.not_true, Bool.false_or] at hh
      change compactScan m tail (pre ++ [(role,poolAt i)])
        (compactCompat (pre ++ [(role,poolAt i)]))
        (sameRows ((pre ++ [(role,poolAt i)]).map Prod.snd)) = true
      rw [compactCompat_append, List.map_append, List.map_cons, List.map_nil, sameRows_append]
      exact hh
    · simp [Bool.eq_false_iff.mpr ha]

private theorem scan_ofPrefixes {m : Nat} {rs : List Nat} {ps : List (List Nat)}
    (he : prefixMasks m rs = ps) (hs : checkPrefixes m rs ps = true) :
    scan m rs [] = true := by
  apply splitScan_sound m 4
  apply List.all_eq_true.mpr
  intro p hp
  have hprs := splitScan_roles hp
  have hpm : p.2.map Prod.snd ∈ ps := he ▸ (List.mem_map_of_mem hp)
  have hc := List.all_eq_true.mp hs _ hpm
  change fastCompactScan m (rs.drop 4) ((rs.take 4).zip (p.2.map Prod.snd)) = true at hc
  have hm : p.2.map Prod.fst = rs.take 4 := by simpa using hprs.2
  rw [← hprs.1, ← hm, zip_projections] at hc
  exact fastCompactScan_sound _ _ _ hc

private theorem p0Scanned : scan 8 (roles 8 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 8 8 [1, 1, 1, 1, 1, 1, 1, 1] = p0Roles := by decide_cbv
  exact (congrArg (fun rs => scan 8 rs []) hRoles).trans
    (@scan_ofPrefixes 8 p0Roles (p0Rows0 ++ p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Prefix (@checkPrefixes_append 8 p0Roles p0Rows0 (p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows0Checked (@checkPrefixes_append 8 p0Roles p0Rows1 (p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows1Checked (@checkPrefixes_append 8 p0Roles p0Rows2 (p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows2Checked (@checkPrefixes_append 8 p0Roles p0Rows3 (p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows3Checked (@checkPrefixes_append 8 p0Roles p0Rows4 (p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows4Checked (@checkPrefixes_append 8 p0Roles p0Rows5 (p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows5Checked (@checkPrefixes_append 8 p0Roles p0Rows6 (p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows6Checked (@checkPrefixes_append 8 p0Roles p0Rows7 (p0Rows8 ++ p0Rows9) p0Rows7Checked (@checkPrefixes_append 8 p0Roles p0Rows8 (p0Rows9) p0Rows8Checked (p0Rows9Checked)))))))))))
private theorem p1Scanned : scan 9 (roles 9 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 9 8 [1, 1, 1, 1, 1, 1, 1, 1] = p1Roles := by decide_cbv
  exact (congrArg (fun rs => scan 9 rs []) hRoles).trans
    (@scan_ofPrefixes 9 p1Roles (p1Rows0 ++ p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Prefix (@checkPrefixes_append 9 p1Roles p1Rows0 (p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows0Checked (@checkPrefixes_append 9 p1Roles p1Rows1 (p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows1Checked (@checkPrefixes_append 9 p1Roles p1Rows2 (p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows2Checked (@checkPrefixes_append 9 p1Roles p1Rows3 (p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows3Checked (@checkPrefixes_append 9 p1Roles p1Rows4 (p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows4Checked (@checkPrefixes_append 9 p1Roles p1Rows5 (p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows5Checked (@checkPrefixes_append 9 p1Roles p1Rows6 (p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows6Checked (@checkPrefixes_append 9 p1Roles p1Rows7 (p1Rows8 ++ p1Rows9) p1Rows7Checked (@checkPrefixes_append 9 p1Roles p1Rows8 (p1Rows9) p1Rows8Checked (p1Rows9Checked)))))))))))
private theorem p2Scanned : scan 9 (roles 9 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 9 9 [1, 1, 1, 1, 1, 1, 3] = p2Roles := by decide_cbv
  exact (congrArg (fun rs => scan 9 rs []) hRoles).trans
    (@scan_ofPrefixes 9 p2Roles (p2Rows0 ++ p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Prefix (@checkPrefixes_append 9 p2Roles p2Rows0 (p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows0Checked (@checkPrefixes_append 9 p2Roles p2Rows1 (p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows1Checked (@checkPrefixes_append 9 p2Roles p2Rows2 (p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows2Checked (@checkPrefixes_append 9 p2Roles p2Rows3 (p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows3Checked (@checkPrefixes_append 9 p2Roles p2Rows4 (p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows4Checked (@checkPrefixes_append 9 p2Roles p2Rows5 (p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows5Checked (@checkPrefixes_append 9 p2Roles p2Rows6 (p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows6Checked (@checkPrefixes_append 9 p2Roles p2Rows7 (p2Rows8 ++ p2Rows9) p2Rows7Checked (@checkPrefixes_append 9 p2Roles p2Rows8 (p2Rows9) p2Rows8Checked (p2Rows9Checked)))))))))))
private theorem p3Scanned : scan 10 (roles 10 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 10 8 [1, 1, 1, 1, 1, 1, 1, 1] = p3Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p3Roles (p3Rows0 ++ p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Prefix (@checkPrefixes_append 10 p3Roles p3Rows0 (p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows0Checked (@checkPrefixes_append 10 p3Roles p3Rows1 (p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows1Checked (@checkPrefixes_append 10 p3Roles p3Rows2 (p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows2Checked (@checkPrefixes_append 10 p3Roles p3Rows3 (p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows3Checked (@checkPrefixes_append 10 p3Roles p3Rows4 (p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows4Checked (@checkPrefixes_append 10 p3Roles p3Rows5 (p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows5Checked (@checkPrefixes_append 10 p3Roles p3Rows6 (p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows6Checked (@checkPrefixes_append 10 p3Roles p3Rows7 (p3Rows8 ++ p3Rows9) p3Rows7Checked (@checkPrefixes_append 10 p3Roles p3Rows8 (p3Rows9) p3Rows8Checked (p3Rows9Checked)))))))))))
private theorem p4Scanned : scan 10 (roles 10 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 10 9 [1, 1, 1, 1, 1, 1, 3] = p4Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p4Roles (p4Rows0 ++ p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Prefix (@checkPrefixes_append 10 p4Roles p4Rows0 (p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows0Checked (@checkPrefixes_append 10 p4Roles p4Rows1 (p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows1Checked (@checkPrefixes_append 10 p4Roles p4Rows2 (p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows2Checked (@checkPrefixes_append 10 p4Roles p4Rows3 (p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows3Checked (@checkPrefixes_append 10 p4Roles p4Rows4 (p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows4Checked (@checkPrefixes_append 10 p4Roles p4Rows5 (p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows5Checked (@checkPrefixes_append 10 p4Roles p4Rows6 (p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows6Checked (@checkPrefixes_append 10 p4Roles p4Rows7 (p4Rows8 ++ p4Rows9) p4Rows7Checked (@checkPrefixes_append 10 p4Roles p4Rows8 (p4Rows9) p4Rows8Checked (p4Rows9Checked)))))))))))
private theorem p5Scanned : scan 10 (roles 10 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 10 10 [1, 1, 1, 1, 1, 5] = p5Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p5Roles (p5Rows0 ++ p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Prefix (@checkPrefixes_append 10 p5Roles p5Rows0 (p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows0Checked (@checkPrefixes_append 10 p5Roles p5Rows1 (p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows1Checked (@checkPrefixes_append 10 p5Roles p5Rows2 (p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows2Checked (@checkPrefixes_append 10 p5Roles p5Rows3 (p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows3Checked (@checkPrefixes_append 10 p5Roles p5Rows4 (p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows4Checked (@checkPrefixes_append 10 p5Roles p5Rows5 (p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows5Checked (@checkPrefixes_append 10 p5Roles p5Rows6 (p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows6Checked (@checkPrefixes_append 10 p5Roles p5Rows7 (p5Rows8 ++ p5Rows9) p5Rows7Checked (@checkPrefixes_append 10 p5Roles p5Rows8 (p5Rows9) p5Rows8Checked (p5Rows9Checked)))))))))))
private theorem p6Scanned : scan 10 (roles 10 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 10 10 [1, 1, 1, 1, 3, 3] = p6Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p6Roles (p6Rows0 ++ p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Prefix (@checkPrefixes_append 10 p6Roles p6Rows0 (p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows0Checked (@checkPrefixes_append 10 p6Roles p6Rows1 (p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows1Checked (@checkPrefixes_append 10 p6Roles p6Rows2 (p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows2Checked (@checkPrefixes_append 10 p6Roles p6Rows3 (p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows3Checked (@checkPrefixes_append 10 p6Roles p6Rows4 (p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows4Checked (@checkPrefixes_append 10 p6Roles p6Rows5 (p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows5Checked (@checkPrefixes_append 10 p6Roles p6Rows6 (p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows6Checked (@checkPrefixes_append 10 p6Roles p6Rows7 (p6Rows8 ++ p6Rows9) p6Rows7Checked (@checkPrefixes_append 10 p6Roles p6Rows8 (p6Rows9) p6Rows8Checked (p6Rows9Checked)))))))))))
private theorem p7Scanned : scan 11 (roles 11 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 11 8 [1, 1, 1, 1, 1, 1, 1, 1] = p7Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p7Roles (p7Rows0 ++ p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Prefix (@checkPrefixes_append 11 p7Roles p7Rows0 (p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows0Checked (@checkPrefixes_append 11 p7Roles p7Rows1 (p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows1Checked (@checkPrefixes_append 11 p7Roles p7Rows2 (p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows2Checked (@checkPrefixes_append 11 p7Roles p7Rows3 (p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows3Checked (@checkPrefixes_append 11 p7Roles p7Rows4 (p7Rows5 ++ p7Rows6) p7Rows4Checked (@checkPrefixes_append 11 p7Roles p7Rows5 (p7Rows6) p7Rows5Checked (p7Rows6Checked))))))))
private theorem p8Scanned : scan 11 (roles 11 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 11 9 [1, 1, 1, 1, 1, 1, 3] = p8Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p8Roles (p8Rows0 ++ p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Prefix (@checkPrefixes_append 11 p8Roles p8Rows0 (p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows0Checked (@checkPrefixes_append 11 p8Roles p8Rows1 (p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows1Checked (@checkPrefixes_append 11 p8Roles p8Rows2 (p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows2Checked (@checkPrefixes_append 11 p8Roles p8Rows3 (p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows3Checked (@checkPrefixes_append 11 p8Roles p8Rows4 (p8Rows5 ++ p8Rows6) p8Rows4Checked (@checkPrefixes_append 11 p8Roles p8Rows5 (p8Rows6) p8Rows5Checked (p8Rows6Checked))))))))
private theorem p9Scanned : scan 11 (roles 11 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 11 10 [1, 1, 1, 1, 1, 5] = p9Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p9Roles (p9Rows0 ++ p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Prefix (@checkPrefixes_append 11 p9Roles p9Rows0 (p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows0Checked (@checkPrefixes_append 11 p9Roles p9Rows1 (p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows1Checked (@checkPrefixes_append 11 p9Roles p9Rows2 (p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows2Checked (@checkPrefixes_append 11 p9Roles p9Rows3 (p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows3Checked (@checkPrefixes_append 11 p9Roles p9Rows4 (p9Rows5 ++ p9Rows6) p9Rows4Checked (@checkPrefixes_append 11 p9Roles p9Rows5 (p9Rows6) p9Rows5Checked (p9Rows6Checked))))))))
private theorem p10Scanned : scan 11 (roles 11 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 11 10 [1, 1, 1, 1, 3, 3] = p10Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p10Roles (p10Rows0 ++ p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Prefix (@checkPrefixes_append 11 p10Roles p10Rows0 (p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows0Checked (@checkPrefixes_append 11 p10Roles p10Rows1 (p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows1Checked (@checkPrefixes_append 11 p10Roles p10Rows2 (p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows2Checked (@checkPrefixes_append 11 p10Roles p10Rows3 (p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows3Checked (@checkPrefixes_append 11 p10Roles p10Rows4 (p10Rows5 ++ p10Rows6) p10Rows4Checked (@checkPrefixes_append 11 p10Roles p10Rows5 (p10Rows6) p10Rows5Checked (p10Rows6Checked))))))))
private theorem p11Scanned : scan 11 (roles 11 11 [1, 1, 1, 1, 7]) [] = true := by
  have hRoles : roles 11 11 [1, 1, 1, 1, 7] = p11Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p11Roles (p11Rows0 ++ p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Prefix (@checkPrefixes_append 11 p11Roles p11Rows0 (p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows0Checked (@checkPrefixes_append 11 p11Roles p11Rows1 (p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows1Checked (@checkPrefixes_append 11 p11Roles p11Rows2 (p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows2Checked (@checkPrefixes_append 11 p11Roles p11Rows3 (p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows3Checked (@checkPrefixes_append 11 p11Roles p11Rows4 (p11Rows5 ++ p11Rows6) p11Rows4Checked (@checkPrefixes_append 11 p11Roles p11Rows5 (p11Rows6) p11Rows5Checked (p11Rows6Checked))))))))
private theorem p12Scanned : scan 11 (roles 11 11 [1, 1, 1, 3, 5]) [] = true := by
  have hRoles : roles 11 11 [1, 1, 1, 3, 5] = p12Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p12Roles (p12Rows0 ++ p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Prefix (@checkPrefixes_append 11 p12Roles p12Rows0 (p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows0Checked (@checkPrefixes_append 11 p12Roles p12Rows1 (p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows1Checked (@checkPrefixes_append 11 p12Roles p12Rows2 (p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows2Checked (@checkPrefixes_append 11 p12Roles p12Rows3 (p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows3Checked (@checkPrefixes_append 11 p12Roles p12Rows4 (p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows4Checked (@checkPrefixes_append 11 p12Roles p12Rows5 (p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows5Checked (@checkPrefixes_append 11 p12Roles p12Rows6 (p12Rows7 ++ p12Rows8) p12Rows6Checked (@checkPrefixes_append 11 p12Roles p12Rows7 (p12Rows8) p12Rows7Checked (p12Rows8Checked))))))))))
private theorem p13Scanned : scan 11 (roles 11 11 [1, 1, 3, 3, 3]) [] = true := by
  have hRoles : roles 11 11 [1, 1, 3, 3, 3] = p13Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p13Roles (p13Rows0 ++ p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Prefix (@checkPrefixes_append 11 p13Roles p13Rows0 (p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows0Checked (@checkPrefixes_append 11 p13Roles p13Rows1 (p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows1Checked (@checkPrefixes_append 11 p13Roles p13Rows2 (p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows2Checked (@checkPrefixes_append 11 p13Roles p13Rows3 (p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows3Checked (@checkPrefixes_append 11 p13Roles p13Rows4 (p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows4Checked (@checkPrefixes_append 11 p13Roles p13Rows5 (p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows5Checked (@checkPrefixes_append 11 p13Roles p13Rows6 (p13Rows7 ++ p13Rows8) p13Rows6Checked (@checkPrefixes_append 11 p13Roles p13Rows7 (p13Rows8) p13Rows7Checked (p13Rows8Checked))))))))))
private theorem p14Scanned : scan 12 (roles 12 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 12 8 [1, 1, 1, 1, 1, 1, 1, 1] = p14Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p14Roles (p14Rows0 ++ p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Prefix (@checkPrefixes_append 12 p14Roles p14Rows0 (p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows0Checked (@checkPrefixes_append 12 p14Roles p14Rows1 (p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows1Checked (@checkPrefixes_append 12 p14Roles p14Rows2 (p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows2Checked (@checkPrefixes_append 12 p14Roles p14Rows3 (p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows3Checked (@checkPrefixes_append 12 p14Roles p14Rows4 (p14Rows5 ++ p14Rows6) p14Rows4Checked (@checkPrefixes_append 12 p14Roles p14Rows5 (p14Rows6) p14Rows5Checked (p14Rows6Checked))))))))
private theorem p15Scanned : scan 12 (roles 12 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 12 9 [1, 1, 1, 1, 1, 1, 3] = p15Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p15Roles (p15Rows0 ++ p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Prefix (@checkPrefixes_append 12 p15Roles p15Rows0 (p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows0Checked (@checkPrefixes_append 12 p15Roles p15Rows1 (p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows1Checked (@checkPrefixes_append 12 p15Roles p15Rows2 (p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows2Checked (@checkPrefixes_append 12 p15Roles p15Rows3 (p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows3Checked (@checkPrefixes_append 12 p15Roles p15Rows4 (p15Rows5 ++ p15Rows6) p15Rows4Checked (@checkPrefixes_append 12 p15Roles p15Rows5 (p15Rows6) p15Rows5Checked (p15Rows6Checked))))))))
private theorem p16Scanned : scan 12 (roles 12 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 12 10 [1, 1, 1, 1, 1, 5] = p16Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p16Roles (p16Rows0 ++ p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Prefix (@checkPrefixes_append 12 p16Roles p16Rows0 (p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows0Checked (@checkPrefixes_append 12 p16Roles p16Rows1 (p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows1Checked (@checkPrefixes_append 12 p16Roles p16Rows2 (p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows2Checked (@checkPrefixes_append 12 p16Roles p16Rows3 (p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows3Checked (@checkPrefixes_append 12 p16Roles p16Rows4 (p16Rows5 ++ p16Rows6) p16Rows4Checked (@checkPrefixes_append 12 p16Roles p16Rows5 (p16Rows6) p16Rows5Checked (p16Rows6Checked))))))))
private theorem p17Scanned : scan 12 (roles 12 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 12 10 [1, 1, 1, 1, 3, 3] = p17Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p17Roles (p17Rows0 ++ p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Prefix (@checkPrefixes_append 12 p17Roles p17Rows0 (p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows0Checked (@checkPrefixes_append 12 p17Roles p17Rows1 (p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows1Checked (@checkPrefixes_append 12 p17Roles p17Rows2 (p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows2Checked (@checkPrefixes_append 12 p17Roles p17Rows3 (p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows3Checked (@checkPrefixes_append 12 p17Roles p17Rows4 (p17Rows5 ++ p17Rows6) p17Rows4Checked (@checkPrefixes_append 12 p17Roles p17Rows5 (p17Rows6) p17Rows5Checked (p17Rows6Checked))))))))
private theorem p18Scanned : scan 12 (roles 12 11 [1, 1, 1, 1, 7]) [] = true := by
  have hRoles : roles 12 11 [1, 1, 1, 1, 7] = p18Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p18Roles (p18Rows0 ++ p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Prefix (@checkPrefixes_append 12 p18Roles p18Rows0 (p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows0Checked (@checkPrefixes_append 12 p18Roles p18Rows1 (p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows1Checked (@checkPrefixes_append 12 p18Roles p18Rows2 (p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows2Checked (@checkPrefixes_append 12 p18Roles p18Rows3 (p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows3Checked (@checkPrefixes_append 12 p18Roles p18Rows4 (p18Rows5 ++ p18Rows6) p18Rows4Checked (@checkPrefixes_append 12 p18Roles p18Rows5 (p18Rows6) p18Rows5Checked (p18Rows6Checked))))))))
private theorem p19Scanned : scan 12 (roles 12 11 [1, 1, 1, 3, 5]) [] = true := by
  have hRoles : roles 12 11 [1, 1, 1, 3, 5] = p19Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p19Roles (p19Rows0 ++ p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Prefix (@checkPrefixes_append 12 p19Roles p19Rows0 (p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows0Checked (@checkPrefixes_append 12 p19Roles p19Rows1 (p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows1Checked (@checkPrefixes_append 12 p19Roles p19Rows2 (p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows2Checked (@checkPrefixes_append 12 p19Roles p19Rows3 (p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows3Checked (@checkPrefixes_append 12 p19Roles p19Rows4 (p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows4Checked (@checkPrefixes_append 12 p19Roles p19Rows5 (p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows5Checked (@checkPrefixes_append 12 p19Roles p19Rows6 (p19Rows7 ++ p19Rows8) p19Rows6Checked (@checkPrefixes_append 12 p19Roles p19Rows7 (p19Rows8) p19Rows7Checked (p19Rows8Checked))))))))))
private theorem p20Scanned : scan 12 (roles 12 11 [1, 1, 3, 3, 3]) [] = true := by
  have hRoles : roles 12 11 [1, 1, 3, 3, 3] = p20Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p20Roles (p20Rows0 ++ p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Prefix (@checkPrefixes_append 12 p20Roles p20Rows0 (p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows0Checked (@checkPrefixes_append 12 p20Roles p20Rows1 (p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows1Checked (@checkPrefixes_append 12 p20Roles p20Rows2 (p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows2Checked (@checkPrefixes_append 12 p20Roles p20Rows3 (p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows3Checked (@checkPrefixes_append 12 p20Roles p20Rows4 (p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows4Checked (@checkPrefixes_append 12 p20Roles p20Rows5 (p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows5Checked (@checkPrefixes_append 12 p20Roles p20Rows6 (p20Rows7 ++ p20Rows8) p20Rows6Checked (@checkPrefixes_append 12 p20Roles p20Rows7 (p20Rows8) p20Rows7Checked (p20Rows8Checked))))))))))
private theorem p21Scanned : scan 12 (roles 12 12 [1, 1, 1, 9]) [] = true := by
  have hRoles : roles 12 12 [1, 1, 1, 9] = p21Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p21Roles (p21Rows0 ++ p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Prefix (@checkPrefixes_append 12 p21Roles p21Rows0 (p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows0Checked (@checkPrefixes_append 12 p21Roles p21Rows1 (p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows1Checked (@checkPrefixes_append 12 p21Roles p21Rows2 (p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows2Checked (@checkPrefixes_append 12 p21Roles p21Rows3 (p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows3Checked (@checkPrefixes_append 12 p21Roles p21Rows4 (p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows4Checked (@checkPrefixes_append 12 p21Roles p21Rows5 (p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows5Checked (@checkPrefixes_append 12 p21Roles p21Rows6 (p21Rows7 ++ p21Rows8) p21Rows6Checked (@checkPrefixes_append 12 p21Roles p21Rows7 (p21Rows8) p21Rows7Checked (p21Rows8Checked))))))))))
private theorem p22Scanned : scan 12 (roles 12 12 [1, 1, 3, 7]) [] = true := by
  have hRoles : roles 12 12 [1, 1, 3, 7] = p22Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p22Roles (p22Rows0 ++ p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Prefix (@checkPrefixes_append 12 p22Roles p22Rows0 (p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows0Checked (@checkPrefixes_append 12 p22Roles p22Rows1 (p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows1Checked (@checkPrefixes_append 12 p22Roles p22Rows2 (p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows2Checked (@checkPrefixes_append 12 p22Roles p22Rows3 (p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows3Checked (@checkPrefixes_append 12 p22Roles p22Rows4 (p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows4Checked (@checkPrefixes_append 12 p22Roles p22Rows5 (p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows5Checked (@checkPrefixes_append 12 p22Roles p22Rows6 (p22Rows7 ++ p22Rows8) p22Rows6Checked (@checkPrefixes_append 12 p22Roles p22Rows7 (p22Rows8) p22Rows7Checked (p22Rows8Checked))))))))))
private theorem p23Scanned : scan 12 (roles 12 12 [1, 1, 5, 5]) [] = true := by
  have hRoles : roles 12 12 [1, 1, 5, 5] = p23Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p23Roles (p23Rows0 ++ p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Prefix (@checkPrefixes_append 12 p23Roles p23Rows0 (p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows0Checked (@checkPrefixes_append 12 p23Roles p23Rows1 (p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows1Checked (@checkPrefixes_append 12 p23Roles p23Rows2 (p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows2Checked (@checkPrefixes_append 12 p23Roles p23Rows3 (p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows3Checked (@checkPrefixes_append 12 p23Roles p23Rows4 (p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows4Checked (@checkPrefixes_append 12 p23Roles p23Rows5 (p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows5Checked (@checkPrefixes_append 12 p23Roles p23Rows6 (p23Rows7 ++ p23Rows8) p23Rows6Checked (@checkPrefixes_append 12 p23Roles p23Rows7 (p23Rows8) p23Rows7Checked (p23Rows8Checked))))))))))
private theorem p24Scanned : scan 12 (roles 12 12 [1, 3, 3, 5]) [] = true := by
  have hRoles : roles 12 12 [1, 3, 3, 5] = p24Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p24Roles (p24Rows0 ++ p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Prefix (@checkPrefixes_append 12 p24Roles p24Rows0 (p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows0Checked (@checkPrefixes_append 12 p24Roles p24Rows1 (p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows1Checked (@checkPrefixes_append 12 p24Roles p24Rows2 (p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows2Checked (@checkPrefixes_append 12 p24Roles p24Rows3 (p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows3Checked (@checkPrefixes_append 12 p24Roles p24Rows4 (p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows4Checked (@checkPrefixes_append 12 p24Roles p24Rows5 (p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows5Checked (@checkPrefixes_append 12 p24Roles p24Rows6 (p24Rows7 ++ p24Rows8) p24Rows6Checked (@checkPrefixes_append 12 p24Roles p24Rows7 (p24Rows8) p24Rows7Checked (p24Rows8Checked))))))))))
private theorem p25Scanned : scan 12 (roles 12 12 [3, 3, 3, 3]) [] = true := by
  have hRoles : roles 12 12 [3, 3, 3, 3] = p25Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p25Roles (p25Rows0 ++ p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Prefix (@checkPrefixes_append 12 p25Roles p25Rows0 (p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows0Checked (@checkPrefixes_append 12 p25Roles p25Rows1 (p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows1Checked (@checkPrefixes_append 12 p25Roles p25Rows2 (p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows2Checked (@checkPrefixes_append 12 p25Roles p25Rows3 (p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows3Checked (@checkPrefixes_append 12 p25Roles p25Rows4 (p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows4Checked (@checkPrefixes_append 12 p25Roles p25Rows5 (p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows5Checked (@checkPrefixes_append 12 p25Roles p25Rows6 (p25Rows7 ++ p25Rows8) p25Rows6Checked (@checkPrefixes_append 12 p25Roles p25Rows7 (p25Rows8) p25Rows7Checked (p25Rows8Checked))))))))))
private theorem p26Scanned : scan 13 (roles 13 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 13 8 [1, 1, 1, 1, 1, 1, 1, 1] = p26Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p26Roles (p26Rows0 ++ p26Rows1 ++ p26Rows2 ++ p26Rows3) p26Prefix (@checkPrefixes_append 13 p26Roles p26Rows0 (p26Rows1 ++ p26Rows2 ++ p26Rows3) p26Rows0Checked (@checkPrefixes_append 13 p26Roles p26Rows1 (p26Rows2 ++ p26Rows3) p26Rows1Checked (@checkPrefixes_append 13 p26Roles p26Rows2 (p26Rows3) p26Rows2Checked (p26Rows3Checked)))))
private theorem p27Scanned : scan 13 (roles 13 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 13 9 [1, 1, 1, 1, 1, 1, 3] = p27Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p27Roles (p27Rows0 ++ p27Rows1 ++ p27Rows2 ++ p27Rows3) p27Prefix (@checkPrefixes_append 13 p27Roles p27Rows0 (p27Rows1 ++ p27Rows2 ++ p27Rows3) p27Rows0Checked (@checkPrefixes_append 13 p27Roles p27Rows1 (p27Rows2 ++ p27Rows3) p27Rows1Checked (@checkPrefixes_append 13 p27Roles p27Rows2 (p27Rows3) p27Rows2Checked (p27Rows3Checked)))))
private theorem p28Scanned : scan 13 (roles 13 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 13 10 [1, 1, 1, 1, 1, 5] = p28Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p28Roles (p28Rows0 ++ p28Rows1 ++ p28Rows2 ++ p28Rows3) p28Prefix (@checkPrefixes_append 13 p28Roles p28Rows0 (p28Rows1 ++ p28Rows2 ++ p28Rows3) p28Rows0Checked (@checkPrefixes_append 13 p28Roles p28Rows1 (p28Rows2 ++ p28Rows3) p28Rows1Checked (@checkPrefixes_append 13 p28Roles p28Rows2 (p28Rows3) p28Rows2Checked (p28Rows3Checked)))))
private theorem p29Scanned : scan 13 (roles 13 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 13 10 [1, 1, 1, 1, 3, 3] = p29Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p29Roles (p29Rows0 ++ p29Rows1 ++ p29Rows2 ++ p29Rows3) p29Prefix (@checkPrefixes_append 13 p29Roles p29Rows0 (p29Rows1 ++ p29Rows2 ++ p29Rows3) p29Rows0Checked (@checkPrefixes_append 13 p29Roles p29Rows1 (p29Rows2 ++ p29Rows3) p29Rows1Checked (@checkPrefixes_append 13 p29Roles p29Rows2 (p29Rows3) p29Rows2Checked (p29Rows3Checked)))))
private theorem p30Scanned : scan 13 (roles 13 11 [1, 1, 1, 1, 7]) [] = true := by
  have hRoles : roles 13 11 [1, 1, 1, 1, 7] = p30Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p30Roles (p30Rows0 ++ p30Rows1 ++ p30Rows2 ++ p30Rows3) p30Prefix (@checkPrefixes_append 13 p30Roles p30Rows0 (p30Rows1 ++ p30Rows2 ++ p30Rows3) p30Rows0Checked (@checkPrefixes_append 13 p30Roles p30Rows1 (p30Rows2 ++ p30Rows3) p30Rows1Checked (@checkPrefixes_append 13 p30Roles p30Rows2 (p30Rows3) p30Rows2Checked (p30Rows3Checked)))))
private theorem p31Scanned : scan 13 (roles 13 11 [1, 1, 1, 3, 5]) [] = true := by
  have hRoles : roles 13 11 [1, 1, 1, 3, 5] = p31Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p31Roles (p31Rows0 ++ p31Rows1 ++ p31Rows2 ++ p31Rows3) p31Prefix (@checkPrefixes_append 13 p31Roles p31Rows0 (p31Rows1 ++ p31Rows2 ++ p31Rows3) p31Rows0Checked (@checkPrefixes_append 13 p31Roles p31Rows1 (p31Rows2 ++ p31Rows3) p31Rows1Checked (@checkPrefixes_append 13 p31Roles p31Rows2 (p31Rows3) p31Rows2Checked (p31Rows3Checked)))))
private theorem p32Scanned : scan 13 (roles 13 11 [1, 1, 3, 3, 3]) [] = true := by
  have hRoles : roles 13 11 [1, 1, 3, 3, 3] = p32Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p32Roles (p32Rows0 ++ p32Rows1 ++ p32Rows2 ++ p32Rows3) p32Prefix (@checkPrefixes_append 13 p32Roles p32Rows0 (p32Rows1 ++ p32Rows2 ++ p32Rows3) p32Rows0Checked (@checkPrefixes_append 13 p32Roles p32Rows1 (p32Rows2 ++ p32Rows3) p32Rows1Checked (@checkPrefixes_append 13 p32Roles p32Rows2 (p32Rows3) p32Rows2Checked (p32Rows3Checked)))))
private theorem p33Scanned : scan 13 (roles 13 12 [1, 1, 1, 9]) [] = true := by
  have hRoles : roles 13 12 [1, 1, 1, 9] = p33Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p33Roles (p33Rows0 ++ p33Rows1 ++ p33Rows2 ++ p33Rows3) p33Prefix (@checkPrefixes_append 13 p33Roles p33Rows0 (p33Rows1 ++ p33Rows2 ++ p33Rows3) p33Rows0Checked (@checkPrefixes_append 13 p33Roles p33Rows1 (p33Rows2 ++ p33Rows3) p33Rows1Checked (@checkPrefixes_append 13 p33Roles p33Rows2 (p33Rows3) p33Rows2Checked (p33Rows3Checked)))))
private theorem p34Scanned : scan 13 (roles 13 12 [1, 1, 3, 7]) [] = true := by
  have hRoles : roles 13 12 [1, 1, 3, 7] = p34Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p34Roles (p34Rows0 ++ p34Rows1 ++ p34Rows2 ++ p34Rows3) p34Prefix (@checkPrefixes_append 13 p34Roles p34Rows0 (p34Rows1 ++ p34Rows2 ++ p34Rows3) p34Rows0Checked (@checkPrefixes_append 13 p34Roles p34Rows1 (p34Rows2 ++ p34Rows3) p34Rows1Checked (@checkPrefixes_append 13 p34Roles p34Rows2 (p34Rows3) p34Rows2Checked (p34Rows3Checked)))))
private theorem p35Scanned : scan 13 (roles 13 12 [1, 1, 5, 5]) [] = true := by
  have hRoles : roles 13 12 [1, 1, 5, 5] = p35Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p35Roles (p35Rows0 ++ p35Rows1 ++ p35Rows2 ++ p35Rows3) p35Prefix (@checkPrefixes_append 13 p35Roles p35Rows0 (p35Rows1 ++ p35Rows2 ++ p35Rows3) p35Rows0Checked (@checkPrefixes_append 13 p35Roles p35Rows1 (p35Rows2 ++ p35Rows3) p35Rows1Checked (@checkPrefixes_append 13 p35Roles p35Rows2 (p35Rows3) p35Rows2Checked (p35Rows3Checked)))))
private theorem p36Scanned : scan 13 (roles 13 12 [1, 3, 3, 5]) [] = true := by
  have hRoles : roles 13 12 [1, 3, 3, 5] = p36Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p36Roles (p36Rows0 ++ p36Rows1 ++ p36Rows2 ++ p36Rows3) p36Prefix (@checkPrefixes_append 13 p36Roles p36Rows0 (p36Rows1 ++ p36Rows2 ++ p36Rows3) p36Rows0Checked (@checkPrefixes_append 13 p36Roles p36Rows1 (p36Rows2 ++ p36Rows3) p36Rows1Checked (@checkPrefixes_append 13 p36Roles p36Rows2 (p36Rows3) p36Rows2Checked (p36Rows3Checked)))))
private theorem p37Scanned : scan 13 (roles 13 12 [3, 3, 3, 3]) [] = true := by
  have hRoles : roles 13 12 [3, 3, 3, 3] = p37Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p37Roles (p37Rows0 ++ p37Rows1 ++ p37Rows2 ++ p37Rows3) p37Prefix (@checkPrefixes_append 13 p37Roles p37Rows0 (p37Rows1 ++ p37Rows2 ++ p37Rows3) p37Rows0Checked (@checkPrefixes_append 13 p37Roles p37Rows1 (p37Rows2 ++ p37Rows3) p37Rows1Checked (@checkPrefixes_append 13 p37Roles p37Rows2 (p37Rows3) p37Rows2Checked (p37Rows3Checked)))))
private theorem p39Scanned : scan 13 (roles 13 13 [1, 3, 9]) [] = true := by
  have hRoles : roles 13 13 [1, 3, 9] = p39Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p39Roles (p39Rows0 ++ p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Prefix (@checkPrefixes_append 13 p39Roles p39Rows0 (p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Rows0Checked (@checkPrefixes_append 13 p39Roles p39Rows1 (p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Rows1Checked (@checkPrefixes_append 13 p39Roles p39Rows2 (p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Rows2Checked (@checkPrefixes_append 13 p39Roles p39Rows3 (p39Rows4 ++ p39Rows5) p39Rows3Checked (@checkPrefixes_append 13 p39Roles p39Rows4 (p39Rows5) p39Rows4Checked (p39Rows5Checked)))))))
private theorem p40Scanned : scan 13 (roles 13 13 [1, 5, 7]) [] = true := by
  have hRoles : roles 13 13 [1, 5, 7] = p40Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p40Roles (p40Rows0 ++ p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Prefix (@checkPrefixes_append 13 p40Roles p40Rows0 (p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Rows0Checked (@checkPrefixes_append 13 p40Roles p40Rows1 (p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Rows1Checked (@checkPrefixes_append 13 p40Roles p40Rows2 (p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Rows2Checked (@checkPrefixes_append 13 p40Roles p40Rows3 (p40Rows4 ++ p40Rows5) p40Rows3Checked (@checkPrefixes_append 13 p40Roles p40Rows4 (p40Rows5) p40Rows4Checked (p40Rows5Checked)))))))
private theorem p41Scanned : scan 13 (roles 13 13 [3, 3, 7]) [] = true := by
  have hRoles : roles 13 13 [3, 3, 7] = p41Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p41Roles (p41Rows0 ++ p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Prefix (@checkPrefixes_append 13 p41Roles p41Rows0 (p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Rows0Checked (@checkPrefixes_append 13 p41Roles p41Rows1 (p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Rows1Checked (@checkPrefixes_append 13 p41Roles p41Rows2 (p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Rows2Checked (@checkPrefixes_append 13 p41Roles p41Rows3 (p41Rows4 ++ p41Rows5) p41Rows3Checked (@checkPrefixes_append 13 p41Roles p41Rows4 (p41Rows5) p41Rows4Checked (p41Rows5Checked)))))))
private theorem p42Scanned : scan 13 (roles 13 13 [3, 5, 5]) [] = true := by
  have hRoles : roles 13 13 [3, 5, 5] = p42Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p42Roles (p42Rows0 ++ p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Prefix (@checkPrefixes_append 13 p42Roles p42Rows0 (p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Rows0Checked (@checkPrefixes_append 13 p42Roles p42Rows1 (p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Rows1Checked (@checkPrefixes_append 13 p42Roles p42Rows2 (p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Rows2Checked (@checkPrefixes_append 13 p42Roles p42Rows3 (p42Rows4 ++ p42Rows5) p42Rows3Checked (@checkPrefixes_append 13 p42Roles p42Rows4 (p42Rows5) p42Rows4Checked (p42Rows5Checked)))))))
private theorem checked8_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 8 (roles 8 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p0Scanned, Bool.and_self]
private theorem checked9_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 9 (roles 9 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p1Scanned, Bool.and_self]
private theorem checked9_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 9 (roles 9 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p2Scanned, Bool.and_self]
private theorem checked10_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 10 (roles 10 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p3Scanned, Bool.and_self]
private theorem checked10_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 10 (roles 10 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p4Scanned, Bool.and_self]
private theorem checked10_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 10 (roles 10 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p5Scanned, p6Scanned, Bool.and_self]
private theorem checked11_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 11 (roles 11 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p7Scanned, Bool.and_self]
private theorem checked11_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 11 (roles 11 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p8Scanned, Bool.and_self]
private theorem checked11_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 11 (roles 11 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p9Scanned, p10Scanned, Bool.and_self]
private theorem checked11_11 : (parts 11 1 (16-11)).all
    (fun ss => scan 11 (roles 11 11 ss) []) = true := by
  simp only [show parts 11 1 (16-11) = [[1, 1, 1, 1, 7], [1, 1, 1, 3, 5], [1, 1, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p11Scanned, p12Scanned, p13Scanned, Bool.and_self]
private theorem checked12_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 12 (roles 12 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p14Scanned, Bool.and_self]
private theorem checked12_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 12 (roles 12 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p15Scanned, Bool.and_self]
private theorem checked12_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 12 (roles 12 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p16Scanned, p17Scanned, Bool.and_self]
private theorem checked12_11 : (parts 11 1 (16-11)).all
    (fun ss => scan 12 (roles 12 11 ss) []) = true := by
  simp only [show parts 11 1 (16-11) = [[1, 1, 1, 1, 7], [1, 1, 1, 3, 5], [1, 1, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p18Scanned, p19Scanned, p20Scanned, Bool.and_self]
private theorem checked12_12 : (parts 12 1 (16-12)).all
    (fun ss => scan 12 (roles 12 12 ss) []) = true := by
  simp only [show parts 12 1 (16-12) = [[1, 1, 1, 9], [1, 1, 3, 7], [1, 1, 5, 5], [1, 3, 3, 5], [3, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p21Scanned, p22Scanned, p23Scanned, p24Scanned, p25Scanned, Bool.and_self]
private theorem checked13_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 13 (roles 13 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p26Scanned, Bool.and_self]
private theorem checked13_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 13 (roles 13 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p27Scanned, Bool.and_self]
private theorem checked13_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 13 (roles 13 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p28Scanned, p29Scanned, Bool.and_self]
private theorem checked13_11 : (parts 11 1 (16-11)).all
    (fun ss => scan 13 (roles 13 11 ss) []) = true := by
  simp only [show parts 11 1 (16-11) = [[1, 1, 1, 1, 7], [1, 1, 1, 3, 5], [1, 1, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p30Scanned, p31Scanned, p32Scanned, Bool.and_self]
private theorem checked13_12 : (parts 12 1 (16-12)).all
    (fun ss => scan 13 (roles 13 12 ss) []) = true := by
  simp only [show parts 12 1 (16-12) = [[1, 1, 1, 9], [1, 1, 3, 7], [1, 1, 5, 5], [1, 3, 3, 5], [3, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p33Scanned, p34Scanned, p35Scanned, p36Scanned, p37Scanned, Bool.and_self]
private theorem checked13_13 : ([[1, 3, 9], [1, 5, 7], [3, 3, 7], [3, 5, 5]] : List (List Nat)).all
    (fun ss => scan 13 (roles 13 13 ss) []) = true := by
  simp only [List.all_cons, List.all_nil, p39Scanned, p40Scanned, p41Scanned, p42Scanned, Bool.and_self]
private theorem checked_scan {m n : Nat} {ss : List Nat}
    (hn : 8 ≤ n) (hnm : n ≤ m) (hm : m ≤ 13) (hss : ss ∈ parts n 1 (16-n))
    (hExclude : ¬ (m = 13 ∧ n = 13 ∧ ss = [1,1,11])) :
    scan m (roles m n ss) [] = true := by
  have hnu : n ≤ 13 := hnm.trans hm
  interval_cases n <;> interval_cases m

  · exact List.all_eq_true.mp checked8_8 ss hss
  · exact List.all_eq_true.mp checked9_8 ss hss
  · exact List.all_eq_true.mp checked10_8 ss hss
  · exact List.all_eq_true.mp checked11_8 ss hss
  · exact List.all_eq_true.mp checked12_8 ss hss
  · exact List.all_eq_true.mp checked13_8 ss hss
  · exact List.all_eq_true.mp checked9_9 ss hss
  · exact List.all_eq_true.mp checked10_9 ss hss
  · exact List.all_eq_true.mp checked11_9 ss hss
  · exact List.all_eq_true.mp checked12_9 ss hss
  · exact List.all_eq_true.mp checked13_9 ss hss
  · exact List.all_eq_true.mp checked10_10 ss hss
  · exact List.all_eq_true.mp checked11_10 ss hss
  · exact List.all_eq_true.mp checked12_10 ss hss
  · exact List.all_eq_true.mp checked13_10 ss hss
  · exact List.all_eq_true.mp checked11_11 ss hss
  · exact List.all_eq_true.mp checked12_11 ss hss
  · exact List.all_eq_true.mp checked13_11 ss hss
  · exact List.all_eq_true.mp checked12_12 ss hss
  · exact List.all_eq_true.mp checked13_12 ss hss
  · rw [show parts 13 1 (16-13) = [[1, 1, 11], [1, 3, 9], [1, 5, 7], [3, 3, 7], [3, 5, 5]] by decide +kernel] at hss
    rcases List.mem_cons.mp hss with h | h
    · exact (hExclude ⟨rfl,rfl,h⟩).elim
    · exact List.all_eq_true.mp checked13_13 ss h
private theorem colorCritical {L T H : Finset Block} (hL : QuadFrame L)
    (hTL : T ⊆ large L) (ht : ∀ a ∈ T, 7 ≤ degree T a)
    (hHT : H ⊆ T) (hT : T.card ≤ 13) (hv : 14 < H.card + (disjGraph H).oddComponents.ncard) :
    Colorable T 7 := by
  classical
  have hH := (card_le_card hHT).trans hT
  obtain ⟨gs, hn, hnm, hl, hs, ho, hod, hmem, hcross⟩ := oddGroups hHT hH hv
  let rest := (T \ H).toList
  let xs := tagGroups gs rest
  have hrest : rest.length = T.card - H.card := by
    simp [rest, card_sdiff_of_subset hHT]
  have hK : (xs.map Prod.snd).toFinset = T := by
    ext a
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases tagGroups_mem.mp hp with ⟨_, hr⟩ | ⟨i, _, hi⟩
      · exact (mem_sdiff.mp (mem_toList.mp hr)).1
      · exact hHT ((hmem _).mp (List.mem_flatten.mpr ⟨_, List.get_mem _ i, hi⟩))
    · intro ha
      by_cases haq : a ∈ H
      · obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp ((hmem a).mpr haq)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
        exact ⟨(groupRole (gs.map List.length) i.val,a), tagGroups_mem.mpr (Or.inr ⟨i,rfl,ha⟩),rfl⟩
      · exact ⟨(0,a), tagGroups_mem.mpr (Or.inl ⟨rfl,mem_toList.mpr (mem_sdiff.mpr ⟨ha,haq⟩)⟩),rfl⟩
  have hxs : (xs.map Prod.snd).Nodup := by
    apply List.dedup_eq_self.mp
    apply List.Sublist.eq_of_length (List.dedup_sublist _)
    rw [← List.card_toFinset]
    rw [hK, List.length_map, tagGroups_length, hs, hrest]
    omega
  have hinc : ∀ a ∈ xs, ∀ b ∈ xs, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty := by
    intro a ha b hb ha0 hb0 hn
    obtain ⟨i, hi, hai⟩ := (tagGroups_mem.mp ha).resolve_left (fun h => ha0 h.1)
    obtain ⟨j, hj, hbj⟩ := (tagGroups_mem.mp hb).resolve_left (fun h => hb0 h.1)
    exact hcross i j (fun h => hn (hi.trans (h ▸ hj.symm))) _ hai _ hbj
  have hsingle (a : Tag) (ha : a ∈ xs) (b : Tag) (hb : b ∈ xs)
      (hhigh : 16 < a.1) (he : a.1 = b.1) : a.2 = b.2 := by
    obtain ⟨i,hi,hai⟩ := (tagGroups_mem.mp ha).resolve_left (fun h => by have h0 := h.1; omega)
    obtain ⟨j,hj,hbj⟩ := (tagGroups_mem.mp hb).resolve_left (fun h => by have h0 := h.1; omega)
    have hil : i.val < 16 := by have hi0 := i.isLt; omega
    have hjl : j.val < 16 := by have hj0 := j.isLt; omega
    have hij : i = j := Fin.ext (groupRole_inj hil hjl (hi.symm.trans (he.trans hj)))
    subst j
    have hg := groupRole_high hil (hi ▸ hhigh)
    have hi' : i.val < (gs.map List.length).length := by simp
    have hg' : (gs.get i).length = 1 := by
      simpa [List.getElem?_eq_getElem hi', List.get_eq_getElem] using hg
    change (gs.get i).length = 1 at hg'
    cases hgi : gs.get i with
    | nil =>
      rw [hgi] at hg'
      simp at hg'
    | cons x tl =>
      rw [hgi] at hg' hai hbj
      have ht : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hg')
      have ha' : a.2 = x := by simpa [ht] using hai
      have hb' : b.2 = x := by simpa [ht] using hbj
      exact ha'.trans hb'.symm
  obtain ⟨ys,hperm,hroles,hcrossY,e,he,horder⟩ := normalizeSingletons xs hxs hsingle hinc
  have hys : (ys.map Prod.snd).Nodup := hperm.nodup_iff.mpr hxs
  have hKY : (ys.map Prod.snd).toFinset = T := by
    ext a
    rw [← hK, List.mem_toFinset, List.mem_toFinset]
    exact hperm.mem_iff
  have hshape := normalized_shape hL hTL ht ys hys hKY hcrossY e horder
  have hparts : (gs.map List.length) ∈ parts H.card 1 (16 - H.card) := by
    have hh (k : Nat) (hk : k ∈ gs.map List.length) : k % 2 = 1 := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
      exact hod _ hg
    have hp := mem_parts ho hh (fun k hk => by have := hh k hk; omega : ∀ k ∈ gs.map List.length, 1 ≤ k)
    rwa [hs, List.length_map, hl] at hp
  have hrole : ((maskTags e ys).map Prod.fst) = roles T.card H.card (gs.map List.length) := by
    have hsum : (gs.map List.length).sum + rest.length = T.card := by rw [hs,hrest]; omega
    simp only [maskTags, List.map_map, Function.comp_def]
    change ys.map Prod.fst = _
    rw [hroles, show xs = tagGroups gs rest from rfl, tagGroups_role, hsum, hs]
  have hExclude : ¬ (T.card = 13 ∧ H.card = 13 ∧ gs.map List.length = [1, 1, 11]) := by
    rintro ⟨hTC,hHC,hgs⟩
    have hHTeq : H = T := eq_of_subset_of_card_le hHT (by omega)
    have hlen : gs.length = 3 := by simpa using congrArg List.length hgs
    have hi0 : 0 < gs.length := by omega
    have hj0 : 1 < gs.length := by omega
    let i : Fin gs.length := ⟨0,hi0⟩
    let j : Fin gs.length := ⟨1,hj0⟩
    have hij : i ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      exact Nat.zero_ne_one hh
    have hi1 : (gs.get i).length = 1 := by
      have hh := congrArg (fun xs : List Nat => xs[0]?) hgs
      simpa [i, List.getElem?_map, List.getElem?_eq_getElem hi0, List.get_eq_getElem] using hh
    have hj1 : (gs.get j).length = 1 := by
      have hh := congrArg (fun xs : List Nat => xs[1]?) hgs
      simpa [j, List.getElem?_map, List.getElem?_eq_getElem hj0, List.get_eq_getElem] using hh
    obtain ⟨A,hAi⟩ := List.length_eq_one_iff.mp hi1
    obtain ⟨B,hBj⟩ := List.length_eq_one_iff.mp hj1
    have hAget : A ∈ gs.get i := by rw [hAi]; simp
    have hBget : B ∈ gs.get j := by rw [hBj]; simp
    have inH (k : Fin gs.length) (z : Block) (hz : z ∈ gs.get k) : z ∈ H :=
      (hmem z).mp (List.mem_flatten.mpr ⟨_,List.get_mem _ k,hz⟩)
    have hAB : A ≠ B := by
      intro he
      have htagA : (groupRole (gs.map List.length) i.val,A) ∈ xs :=
        tagGroups_mem.mpr (Or.inr ⟨i,rfl,hAget⟩)
      have htagB : (groupRole (gs.map List.length) j.val,B) ∈ xs :=
        tagGroups_mem.mpr (Or.inr ⟨j,rfl,hBget⟩)
      have heq := List.inj_on_of_nodup_map hxs htagA htagB he
      exact hij (Fin.ext (groupRole_inj (by change 0 < 16; decide) (by change 1 < 16; decide)
        (congrArg Prod.fst heq)))
    have hmeet (C : Block) (hCT : C ∈ T) (hCA : C ≠ A) (hCB : C ≠ B) :
        (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty := by
      have hCH : C ∈ H := hHTeq.symm ▸ hCT
      obtain ⟨g,hg,hC⟩ := List.mem_flatten.mp ((hmem C).mpr hCH)
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
      have hik : i ≠ k := by
        intro h
        apply hCA
        rw [← h,hAi] at hC
        simpa using hC
      have hjk : j ≠ k := by
        intro h
        apply hCB
        rw [← h,hBj] at hC
        simpa using hC
      exact ⟨hcross i k hik A hAget C hC,hcross j k hjk B hBget C hC⟩
    exact twoSingleton_no_thirteen hL hTL hTC (hHT (inH i A hAget)) (hHT (inH j B hBget))
      hAB (hcross i j hij A hAget B hBget)
      (fun C hC hA hB => (hmeet C hC hA hB).1) (fun C hC hA hB => (hmeet C hC hA hB).2)
  have hc := checked_scan hn hnm hT hparts hExclude
  rw [← hrole] at hc
  exact coloringOfPacking hKY e (scan_sound (pre := []) hshape he hc)

theorem colorLarge {L : Finset Block} (hL : QuadFrame L) : Colorable (large L) 7 := by
  classical
  by_contra hno
  obtain ⟨T, hTL, hTno, ht⟩ := critical_subset hno
  have hT : T.card ≤ 13 := by
    have hle := card_le_card hTL
    have hb := QuadFrame.budget hL
    obtain ⟨Q,hQL,hQ⟩ := QuadFrame.hasQuad hL
    have hq : 1 ≤ (L.filter fun a => a.card = 4).card :=
      card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL,hQ⟩⟩
    omega
  by_cases hall : ∀ H ⊆ T, H.card + (disjGraph H).oddComponents.ncard ≤ 14
  · obtain ⟨l,r,hl,hr,hli,hri,hlr,hd⟩ := tutte_matching_or_violator (C := 7) T (by omega) hall
    exact hTno (coloring_of_disjoint_matching T (by omega) l r hl hr hli hri hlr hd)
  · push Not at hall
    obtain ⟨H,hHT,hv⟩ := hall
    exact hTno (colorCritical hL hTL ht hHT hT hv)


end E19QuadSeven

open Finset
open scoped Classical

private theorem sevenCore {L M : Finset Block} (hL : QuadFrame L) (hM : QuadCore L M)
    (hle : ∀ x, pairDegree M x ≤ 6) (h : E19QuadSeven.Colorable (large L) 7) : False := by
  obtain ⟨c, hc⟩ := h
  let inc (b : large M) : large L :=
    ⟨b.1, mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp b.2).1, (mem_filter.mp b.2).2⟩⟩
  have hpc : ∀ A B : large M, A ≠ B → (A.val ∩ B.val).Nonempty → c (inc A) ≠ c (inc B) :=
    fun A B hne hmeet => hc (inc A) (inc B)
      (fun he => hne (Subtype.ext (congrArg (fun a : large L => a.val) he))) hmeet
  have hcL : (large L).card ≤ 13 := by
    have hb := QuadFrame.budget hL
    obtain ⟨Q,hQL,hQ⟩ := QuadFrame.hasQuad hL
    have hq : 1 ≤ (L.filter fun a => a.card = 4).card :=
      card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL,hQ⟩⟩
    omega
  have hml : (large M).card ≤ 13 :=
    (card_le_card (filter_subset_filter _ (QuadCore.subset hM))).trans hcL
  exact QuadCore.noAbsorption hM (E19QuadDegreeSix.absorbSeven hL hM hle (c ∘ inc) hpc hml)

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro L M hL hM hdeg _
  exact (sevenCore hL hM hdeg (E19QuadSeven.colorLarge hL)).elim

import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-! Split P4.H3.R1.H3 into max residual degree at most six and no short chordless cycles on S_6. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

namespace E19K6
open Finset E19QuadTight
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 6
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1
private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 6) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 6) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 6) (A : Assign) (x : V) := tc c x ∪ pc A x
private def remaining (M : S) (A : Assign) : S := Pairs M \ A.image Prod.fst
private def rdeg (M : S) (A : Assign) (x : V) : ℕ := PairDegree (remaining M A) x
private def phi (M : S) (A : Assign) : ℕ := ∑ v : V, rdeg M A v * rdeg M A v

private def cblk {M : S} (c : Paint M 6) (i : I) := (Triples M).attach.filter fun T => c T = i
private def csz {M : S} (c : Paint M 6) (i : I) : ℕ := (cblk c i).card
private def balScore {M : S} (c : Paint M 6) : ℕ := ∑ i : I, csz c i * csz c i

private lemma mem_tc {M : S} {c : Paint M 6} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma tc_card {M : S} {c : Paint M 6} (hc : Proper c) (x : V) :
    (tc c x).card = td M x := by
  rw [tc, card_image_of_injOn, ti_card]
  intro a ha b hb he
  by_contra hn
  exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he

private lemma used_card {M : S} {c : Paint M 6} {A : Assign} (hc : Proper c)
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

private lemma valid_sub {M : S} {c : Paint M 6} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e, i) A) := by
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

private lemma used_sub {M : S} {c : Paint M 6} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) : p.2 ∉ used c (A.erase p) x := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨T, hxT, hTp⟩ := mem_tc.mp h
    exact disjoint_left.mp ((hA.1 p hp).2 T hTp) hxT hx
  · obtain ⟨q, hq, hxq, hqp⟩ := mem_pc.mp h
    obtain ⟨hne, hqA⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hqA p hp hne).2 hqp) hxq hx

private lemma fresh_erase {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro h
  obtain ⟨q, hq, hqp⟩ := mem_image.mp h
  obtain ⟨hne, hqA⟩ := mem_erase.mp hq
  exact (hA.2 q hqA p hp hne).1 hqp

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  by_cases hx : x ∈ p.1
  · have hmem : p ∈ ai A x := mem_filter.mpr ⟨hp, hx⟩
    have heq : ai (A.erase p) x = (ai A x).erase p := by
      ext q; simp [ai, mem_erase, and_assoc]
    rw [if_pos hx, ac, ac, heq, card_erase_add_one hmem]
  · have heq : ai (A.erase p) x = ai A x := by
      ext q; simp only [ai, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hq⟩, hxq⟩; exact ⟨hq, hxq⟩
      · rintro ⟨hq, hxq⟩; exact ⟨⟨fun e => hx (e ▸ hxq), hq⟩, hxq⟩
    rw [if_neg hx, ac, ac, heq, add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + if x ∈ p.1 then 1 else 0 := by
  by_cases hx : x ∈ p.1
  · have hmem : p ∉ ai A x := fun h => hp (mem_filter.mp h).1
    have heq : ai (insert p A) x = insert p (ai A x) := by
      ext q; simp only [ai, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hq, hxq⟩; exact Or.inl rfl; exact Or.inr ⟨hq, hxq⟩
      · rintro (rfl | ⟨hq, hxq⟩); exact ⟨Or.inl rfl, hx⟩; exact ⟨Or.inr hq, hxq⟩
    rw [if_pos hx, ac, ac, heq, card_insert_of_notMem hmem]
  · have heq : ai (insert p A) x = ai A x := by
      ext q; simp only [ai, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hq, hxq⟩; exact (hx hxq).elim; exact ⟨hq, hxq⟩
      · rintro ⟨hq, hxq⟩; exact ⟨Or.inr hq, hxq⟩
    rw [if_neg hx, ac, ac, heq, add_zero]

private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x, y} : B) = {y, x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x, y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x, y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x, y} : B)) ?_ ?_ ?_
  · intro y hy; exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y; simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x, z} : B) := heq ▸ (by simp : y ∈ ({x, y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h; have := (mem_filter.mp (mem_nb.mp h)).2; simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x, y} : B) ∈ Pairs M) : x ≠ y := by
  intro he; subst y; exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma d_bound {L M : S} (hC : QuadCore L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma d_bound_quad {L M : S} (hC : QuadCore L M) (x : V) :
    pd M x + 2 * td M x + (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have hq : (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ quadDegree L x :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma residual_split {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A) (x : V) :
    rdeg M A x + ac A x = pd M x := by
  let P := (Pairs M).filter fun e => x ∈ e
  let U := (A.image Prod.fst).filter fun e => x ∈ e
  have hU : U ⊆ P := by
    intro e he
    obtain ⟨heI, hxe⟩ := mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp heI
    exact mem_filter.mpr ⟨(hA.1 p hp).1, hxe⟩
  have hcardU : U.card = ac A x := by
    refine (card_bij (fun p _ => p.1) ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hpA, hxp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hpA, rfl⟩, hxp⟩
    · intro p hp q hq heq
      by_contra hn
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hn).1 heq
    · intro e he
      obtain ⟨heI, hxe⟩ := mem_filter.mp he
      obtain ⟨p, hpA, rfl⟩ := mem_image.mp heI
      exact ⟨p, mem_filter.mpr ⟨hpA, hxe⟩, rfl⟩
  have hdiff : P \ U = (remaining M A).filter fun e => x ∈ e := by
    ext e; simp [P, U, remaining, mem_sdiff, mem_filter]; tauto
  have h := card_sdiff_add_card_eq_card hU
  rw [hdiff, hcardU] at h
  exact h

private lemma large_count {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (Triples M).card ≤ 13 := by
  have hb := QuadFrame.budget hL
  obtain ⟨Q, hQL, hQ⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ⟩⟩
  have hb' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert hb using 2
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle := card_le_card hsub
  omega

-- ============================================================
-- Section 1: Balanced 7-coloring
-- ============================================================

private lemma exists_balanced_paint {M : S} (h6 : ∃ c : Paint M 6, Proper c) :
    ∃ c : Paint M 6, Proper c ∧ ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c' := by
  classical
  let G := (univ : Finset (Paint M 6)).filter Proper
  have hne : G.Nonempty := by
    obtain ⟨c, hc⟩ := h6
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  obtain ⟨c, hcG, hmin⟩ := exists_min_image G balScore hne
  exact ⟨c, (mem_filter.mp hcG).2, fun c' hc' => hmin c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)⟩


private lemma balScore_recolor {M : S} (c : Paint M 6) (T : ↑(Triples M)) (j : I)
    (hji : j ≠ c T) :
    let c' : Paint M 6 := Function.update c T j
    balScore c' + 2 * csz c (c T) = balScore c + 2 * csz c j + 2 := by
  intro c'
  set i := c T
  have hT_in : T ∈ cblk c i := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hT_out : T ∉ cblk c j := fun h => hji ((mem_filter.mp h).2.symm)
  have hci : csz c' i + 1 = csz c i := by
    have heq : cblk c' i = (cblk c i).erase T := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, mem_erase, Function.update]
      by_cases hU : U = T
      · subst hU; simp [hji]
      · simp [hU]
    rw [csz, csz, heq, card_erase_add_one hT_in]
  have hcj : csz c' j = csz c j + 1 := by
    have heq : cblk c' j = insert T (cblk c j) := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, mem_insert, Function.update]
      by_cases hU : U = T
      · subst hU; simp
      · simp [hU]
    rw [csz, csz, heq, card_insert_of_notMem hT_out]
  have hrest (k : I) (hki : k ≠ i) (hkj : k ≠ j) : csz c' k = csz c k := by
    have heq : cblk c' k = cblk c k := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, Function.update]
      by_cases hU : U = T
      · subst hU; simp [hkj.symm, show c U ≠ k from hki.symm]
      · simp [hU]
    rw [csz, csz, heq]
  have hsplit (f : I → ℕ) :
      ∑ k : I, f k = f i + f j + ∑ k ∈ ((univ : Finset I).erase i).erase j, f k := by
    rw [← add_sum_erase (univ : Finset I) f (mem_univ i),
      ← add_sum_erase ((univ : Finset I).erase i) f (mem_erase.mpr ⟨hji, mem_univ j⟩),
      add_assoc]
  unfold balScore
  rw [hsplit (fun k => csz c' k * csz c' k), hsplit (fun k => csz c k * csz c k)]
  have hsum : ∑ k ∈ ((univ : Finset I).erase i).erase j, csz c' k * csz c' k =
      ∑ k ∈ ((univ : Finset I).erase i).erase j, csz c k * csz c k := by
    refine sum_congr rfl fun k hk => ?_
    have hk1 := (mem_erase.mp hk).1
    have hk2 := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [hrest k hk2 hk1]
  rw [hsum]
  have h1 : csz c' i * csz c' i + 2 * csz c i = csz c i * csz c i + 1 := by
    have hci' : csz c i = csz c' i + 1 := hci.symm
    rw [hci']; ring
  have h2 : csz c' j * csz c' j = csz c j * csz c j + 2 * csz c j + 1 := by
    rw [hcj]; ring
  omega

private lemma rebalance_one {M : S} {c : Paint M 6} (hc : Proper c)
    (hmin : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {j : I} (hgap : csz c j + 2 ≤ csz c (c T)) :
    ∃ U ∈ cblk c j, (T.1 ∩ U.1).Nonempty := by
  by_contra! hdisj
  have hji : j ≠ c T := by intro h; rw [h] at hgap; omega
  let c' : Paint M 6 := Function.update c T j
  have hc' : Proper c' := by
    intro A B hAB hm heq
    by_cases hAT : A = T
    · subst hAT
      have hBT : B ≠ A := hAB.symm
      simp only [c', Function.update_self, Function.update_of_ne hBT] at heq
      exact not_nonempty_iff_eq_empty.mpr
        (hdisj B (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩)) hm
    · by_cases hBT : B = T
      · subst hBT
        simp only [c', Function.update_self, Function.update_of_ne hAT] at heq
        exact not_nonempty_iff_eq_empty.mpr
          (hdisj A (mem_filter.mpr ⟨mem_attach _ _, heq⟩)) (inter_comm A.1 B.1 ▸ hm)
      · simp only [c', Function.update_of_ne hAT, Function.update_of_ne hBT] at heq
        exact hc A B hAB hm heq
  have hle := hmin c' hc'
  have hbal := balScore_recolor c T j hji
  change balScore c' + 2 * csz c (c T) = balScore c + 2 * csz c j + 2 at hbal
  omega

private lemma pigeonhole_triple_not_size3 {M : S} {c : Paint M 6} (hc : Proper c)
    (hmin : ∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {x : V} (hxT : x ∈ T.1) (hT3 : T.1.card = 3)
    (hcsz1 : csz c (c T) = 1) {j : I} (hjx : j ∉ tc c x) :
    csz c j ≤ 2 := by
  by_contra! hge3
  have hmeet : ∀ U ∈ cblk c j, (U.1 ∩ (T.1.erase x)).Nonempty := by
    intro U hU
    have hUj : c U = j := (mem_filter.mp hU).2
    have hgap : csz c (c T) + 2 ≤ csz c (c U) := by rw [hUj, hcsz1]; omega
    obtain ⟨W, hW, hUW⟩ := rebalance_one hc hmin hgap
    have hWT : W = T := by
      have h1 : W ∈ cblk c (c T) := hW
      have h2 : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      exact Finset.card_le_one.mp (show (cblk c (c T)).card ≤ 1 by rw [← csz]; omega) W h1 T h2
    subst hWT
    obtain ⟨v, hv⟩ := hUW
    obtain ⟨hvU, hvT⟩ := mem_inter.mp hv
    have hvx : v ≠ x := by
      intro h; subst h
      exact hjx (mem_tc.mpr ⟨U, hvU, hUj⟩)
    exact ⟨v, mem_inter.mpr ⟨hvU, mem_erase.mpr ⟨hvx, hvT⟩⟩⟩
  choose f hf using hmeet
  have hcard : (cblk c j).card ≤ (T.1.erase x).card := by
    refine card_le_card_of_injOn (fun U => if h : U ∈ cblk c j then f U h else x) ?_ ?_
    · intro U hU
      have hU' : U ∈ cblk c j := mem_coe.mp hU
      simp only [hU', dite_true]
      exact (mem_inter.mp (hf U hU')).2
    · intro U hU W hW heq
      have hU' : U ∈ cblk c j := mem_coe.mp hU
      have hW' : W ∈ cblk c j := mem_coe.mp hW
      simp only [hU', hW', dite_true] at heq
      by_contra hne
      have h1 := (mem_inter.mp (hf U hU')).1
      have h2 := heq ▸ (mem_inter.mp (hf W hW')).1
      exact hc U W hne ⟨f U hU', mem_inter.mpr ⟨h1, h2⟩⟩
        ((mem_filter.mp hU').2.trans (mem_filter.mp hW').2.symm)
  rw [card_erase_of_mem hxT, hT3] at hcard
  change csz c j ≤ 2 at hcard
  omega

-- ============================================================
-- Section 2: Phi-minimality and local moves
-- ============================================================

private lemma exists_min_phi {M : S} (c : Paint M 6) :
    ∃ A : Assign, Valid c A ∧ ∀ D : Assign, Valid c D → phi M A ≤ phi M D := by
  classical
  have hex : ∃ n : ℕ, ∃ A : Assign, Valid c A ∧ phi M A = n :=
    ⟨phi M ∅, ∅, ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨A, hA, hm⟩ := Nat.find_spec hex
  refine ⟨A, hA, fun D hD => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨D, hD, rfl⟩

private lemma rdeg_ins_of_valid {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (hfresh : e ∉ A.image Prod.fst)
    (hins : Valid c (insert (e, i) A)) (v : V) :
    rdeg M (insert (e, i) A) v + (if v ∈ e then 1 else 0) = rdeg M A v := by
  have hp : (e, i) ∉ A := fun h => hfresh (mem_image.mpr ⟨(e, i), h, rfl⟩)
  have h1 := residual_split hins v
  have h2 := residual_split hA v
  have h3 := insert_card_inc hp v
  dsimp only at h3
  omega

private lemma no_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    used c A x ∪ used c A y = univ := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne hP
  apply eq_univ_of_forall
  intro i
  by_contra hi
  have hni := not_or.mp (fun h => hi (mem_union.mpr h))
  let D := insert (({x, y} : B), i) A
  have hD : Valid c D := valid_ins hA hP hF (by
    intro v hv; rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
    · exact hni.1
    · exact hni.2)
  have hle := hmin D hD
  have hpt (v : V) : rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := by
    have h := rdeg_ins_of_valid hA hF hD v
    split_ifs at h <;> nlinarith
  have hrx : 1 ≤ rdeg M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hlt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by
    have h := rdeg_ins_of_valid hA hF hD x
    simp only [mem_insert_self, ↓reduceIte] at h
    nlinarith
  have hsum := sum_lt_sum (fun v _ => hpt v) ⟨x, mem_univ _, hlt⟩
  exact Nat.not_lt_of_ge hle hsum

private lemma no_add_gt {M : S} {c : Paint M 6} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    6 ≤ td M x + ac A x + (td M y + ac A y) := by
  have hun := no_add hA hmin he
  have hle := card_union_le (used c A x) (used c A y)
  rw [hun, card_univ, Fintype.card_fin, used_card hc hA, used_card hc hA] at hle
  exact hle

private lemma swap_valid {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ Pairs M) (hfresh : ({x, y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x, y} : B), i) (A.erase (({y, z} : B), i))) := by
  have hR : Valid c (A.erase (({y, z} : B), i)) := valid_sub hA (erase_subset _ _)
  refine valid_ins hR he (fun h => hfresh (image_subset_image (erase_subset _ _) h)) ?_
  intro v hv
  rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
  · exact fun h => hix (used_sub (erase_subset _ _) v h)
  · exact erase_free hA hp (by simp)

private lemma swap_rdeg {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ remaining M A) :
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    Valid c D ∧
    rdeg M D x + 1 = rdeg M A x ∧
    rdeg M D z = rdeg M A z + 1 ∧
    (∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w) := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  intro D
  have hD : Valid c D := swap_valid hA hp hix hP hF
  have hnot : (({x, y} : B), i) ∉ A.erase (({y, z} : B), i) :=
    fun h => hF (mem_image.mpr ⟨_, erase_subset _ _ h, rfl⟩)
  have hac (w : V) :
      ac D w + (if w ∈ ({y, z} : B) then 1 else 0) =
      ac A w + (if w ∈ ({x, y} : B) then 1 else 0) := by
    have h1 := insert_card_inc hnot w
    have h2 := erase_card_inc hp w
    dsimp only [D] at h1 h2 ⊢
    omega
  refine ⟨hD, ?_, ?_, ?_⟩
  · have h1 := residual_split hD x; have h2 := residual_split hA x; have h3 := hac x
    simp [hxy, hxz] at h3; omega
  · have h1 := residual_split hD z; have h2 := residual_split hA z; have h3 := hac z
    simp [hxz.symm, hyz.symm] at h3; omega
  · intro w hwx hwz
    have h1 := residual_split hD w; have h2 := residual_split hA w; have h3 := hac w
    simp [hwx, hwz] at h3; omega

private lemma phi_swap_eq {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hrest : ∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w) :
    phi M D + rdeg M A x * rdeg M A x + rdeg M A z * rdeg M A z =
    phi M A + rdeg M D x * rdeg M D x + rdeg M D z * rdeg M D z := by
  have hsplit (f : V → ℕ) :
      ∑ w : V, f w = f x + f z + ∑ w ∈ ((univ : Finset V).erase x).erase z, f w := by
    rw [← add_sum_erase (univ : Finset V) f (mem_univ x),
      ← add_sum_erase ((univ : Finset V).erase x) f (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩),
      add_assoc]
  unfold phi
  rw [hsplit (fun w => rdeg M D w * rdeg M D w), hsplit (fun w => rdeg M A w * rdeg M A w)]
  have hsum : ∑ w ∈ ((univ : Finset V).erase x).erase z, rdeg M D w * rdeg M D w =
      ∑ w ∈ ((univ : Finset V).erase x).erase z, rdeg M A w * rdeg M A w := by
    refine sum_congr rfl fun w hw => ?_
    have hwz := (mem_erase.mp hw).1
    have hwx := (mem_erase.mp (mem_erase.mp hw).2).1
    rw [hrest w hwx hwz]
  rw [hsum]; omega

private lemma swap_rdeg_ge {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    x ≠ z ∧ rdeg M A x ≤ rdeg M A z + 1 := by
  have hxy := mem_pair_ne (mem_sdiff.mp he).1
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h =>
    hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  obtain ⟨hD, hDx, hDz, hrest⟩ := swap_rdeg hA hxy hxz hyz hp hix he
  have hle := hmin _ hD
  have heq := phi_swap_eq hxz hrest
  refine ⟨hxz, ?_⟩
  nlinarith

private lemma recolor_and_add {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i j : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (hjy : j ∉ used c A y) (hjz : j ∉ used c A z) : False := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  let p : Entry := ({y, z}, i)
  let q : Entry := ({y, z}, j)
  let R := A.erase p
  let C := insert q R
  have hij : i ≠ j := fun eq => hjy (mem_union_right _ (mem_pc.mpr ⟨p, hp, by simp [p], eq⟩))
  have hR : Valid c R := valid_sub hA (erase_subset _ _)
  have hC : Valid c C := valid_ins hR (hA.1 p hp).1 (fresh_erase hA hp) (by
    intro w hw h
    have hu := used_sub (erase_subset p A) w h
    rcases (show w = y ∨ w = z by simpa [p] using hw) with rfl | rfl
    · exact hjy hu
    · exact hjz hu)
  have hq : q ∉ R := fun h => fresh_erase hA hp (mem_image.mpr ⟨q, h, rfl⟩)
  have hacC (w : V) : ac C w = ac A w := by
    have h1 := insert_card_inc hq w
    have h2 := erase_card_inc hp w
    dsimp only [C, R, p, q] at h1 h2 ⊢
    omega
  have hrdegC (w : V) : rdeg M C w = rdeg M A w := by
    have h1 := residual_split hC w; have h2 := residual_split hA w; have h3 := hacC w; omega
  have hfC : ({x, y} : B) ∉ C.image Prod.fst := by
    rintro h; obtain ⟨a, ha, hae⟩ := mem_image.mp h
    rcases mem_insert.mp ha with rfl | ha
    · exact hF (mem_image.mpr ⟨p, hp, hae⟩)
    · exact hF (mem_image.mpr ⟨a, erase_subset _ _ ha, hae⟩)
  have hfree (w : V) (hw : w ∈ ({x, y} : B)) : i ∉ used c C w := by
    rintro hiw
    have old : i ∈ used c R w := by
      rcases mem_union.mp hiw with ht | hpw
      · exact mem_union_left _ ht
      · obtain ⟨a, ha, hwa, hai⟩ := mem_pc.mp hpw
        rcases mem_insert.mp ha with rfl | ha
        · exact (hij hai.symm).elim
        · exact mem_union_right _ (mem_pc.mpr ⟨a, ha, hwa, hai⟩)
    rcases (show w = x ∨ w = y by simpa using hw) with rfl | rfl
    · exact hix (used_sub (erase_subset p A) w old)
    · exact erase_free hA hp (by simp) old
  let D := insert (({x, y} : B), i) C
  have hD : Valid c D := valid_ins hC hP hfC hfree
  have hle := hmin D hD
  have hpt (v : V) : rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := by
    have h := rdeg_ins_of_valid hC hfC hD v
    rw [hrdegC] at h
    split_ifs at h <;> nlinarith
  have hrx : 1 ≤ rdeg M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hlt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by
    have h := rdeg_ins_of_valid hC hfC hD x
    rw [hrdegC] at h
    simp only [mem_insert_self, ↓reduceIte] at h
    nlinarith
  exact Nat.not_lt_of_ge hle (sum_lt_sum (fun v _ => hpt v) ⟨x, mem_univ _, hlt⟩)

private lemma recolor_used_univ {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  apply eq_univ_of_forall
  intro j
  by_contra hj
  have hnj := not_or.mp (fun h => hj (mem_union.mpr h))
  exact recolor_and_add hA hmin he hp hix hnj.1 hnj.2

-- ============================================================
-- Section 3: Mass counting (used_cover_stats / used_cover_mass)
-- ============================================================


private lemma lin_disj_pair_triple {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {T : ↑(Triples M)} {u v : V} (huv : u ≠ v) (hu : u ∈ T.1) (hv : v ∈ T.1) :
    ({u, v} : B) ∉ Pairs M := by
  intro hp
  have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
  have hne : ({u, v} : B) ≠ T.1 := by
    intro h; rw [← h, card_pair huv] at hT3; omega
  have hlin := QuadFrame.linear hL ({u, v} : B) (QuadCore.subset hM (mem_filter.mp hp).1)
    T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
  have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ T.1 := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
  have hc := card_le_card hsub
  rw [card_pair huv] at hc
  omega

private lemma sdiff_union_sdiff_eq_sdiff_inter {α : Type*} [DecidableEq α] [Fintype α]
    (s t : Finset α) :
    ((univ : Finset α) \ s) ∪ ((univ : Finset α) \ t) = (univ : Finset α) \ (t ∩ s) := by
  ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · exact h h2
    · exact h h1
  · intro h
    by_cases hs : i ∈ s
    · exact Or.inr (fun ht => h ⟨ht, hs⟩)
    · exact Or.inl hs

set_option maxHeartbeats 800000 in

private def S6 (M : S) (A : Assign) : B := univ.filter fun v => rdeg M A v = 6

private def e6 (M : S) (A : Assign) : ℕ := ((remaining M A).filter fun e => e ⊆ S6 M A).card

private def phi2 (M : S) (A : Assign) : ℕ := 1000 * phi M A + e6 M A

private lemma e6_lt_1000 (M : S) (A : Assign) : e6 M A < 1000 := by
  have hsub : (remaining M A).filter (fun e => e ⊆ S6 M A) ⊆ (univ : B).powersetCard 2 := by
    intro e he
    have hrem := (mem_filter.mp he).1
    have hp := (mem_sdiff.mp hrem).1
    exact mem_powersetCard.mpr ⟨subset_univ e, pair2 hp⟩
  have hle : e6 M A ≤ ((univ : B).powersetCard 2).card := card_le_card hsub
  have h66 : ((univ : B).powersetCard 2).card = 66 := by decide
  omega

private lemma exists_min_phi2 {M : S} (c : Paint M 6) :
    ∃ A, Valid c A ∧ ∀ D, Valid c D → phi2 M A ≤ phi2 M D := by
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image cand (phi2 M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  exact ⟨A, (hm _).mp hA, fun D hD => hmin D ((hm _).mpr hD)⟩

private lemma phi_le_of_phi2_le {M : S} {A D : Assign} (h : phi2 M A ≤ phi2 M D) :
    phi M A ≤ phi M D := by
  unfold phi2 at h
  have hA := e6_lt_1000 M A
  have hD := e6_lt_1000 M D
  omega

private lemma e6_le_of_phi2_le {M : S} {A D : Assign} (h : phi2 M A ≤ phi2 M D)
    (heq : phi M A = phi M D) : e6 M A ≤ e6 M D := by
  unfold phi2 at h
  omega


private lemma no_two_add_after_drop {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {v w u z : V} {i : I}
    (hp : (({v, w} : B), i) ∈ A)
    (hvu : ({v, u} : B) ∈ remaining M A)
    (hiu : i ∉ used c A u)
    (hwz : ({w, z} : B) ∈ remaining M A)
    (hzu : z ≠ u) :
    i ∈ used c A z := by
  by_contra hiz
  have hvuP : ({v, u} : B) ∈ Pairs M := (mem_sdiff.mp hvu).1
  have hvuN : ({v, u} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hvu).2
  have hwzP : ({w, z} : B) ∈ Pairs M := (mem_sdiff.mp hwz).1
  have hwzN : ({w, z} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hwz).2
  have hvwP : ({v, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hvw : v ≠ w := mem_pair_ne hvwP
  have hvu_ne : v ≠ u := mem_pair_ne hvuP
  have hwz_ne : w ≠ z := mem_pair_ne hwzP
  have huw : u ≠ w := by
    intro h; subst h
    exact hvuN (mem_image.mpr ⟨_, hp, rfl⟩)
  have hzv : z ≠ v := by
    intro h; subst h
    exact hwzN (mem_image.mpr ⟨_, hp, pair_comm z w⟩)
  let p : Entry := ({v, w}, i)
  let q : Entry := ({v, u}, i)
  let r : Entry := ({w, z}, i)
  have hA1 : Valid c (insert q (A.erase p)) := by
    have hvuP' : ({u, v} : B) ∈ Pairs M := by simpa [pair_comm] using hvuP
    have hvuN' : ({u, v} : B) ∉ A.image Prod.fst := by simpa [pair_comm] using hvuN
    have hv1 := swap_valid hA hp hiu hvuP' hvuN'
    simpa [q, p, pair_comm] using hv1
  have hrN : ({w, z} : B) ∉ (insert q (A.erase p)).image Prod.fst := by
    intro hmem
    obtain ⟨e, he, hef⟩ := mem_image.mp hmem
    rcases mem_insert.mp he with rfl | he'
    · dsimp only [q] at hef; have hw_in : w ∈ ({v, u} : B) := by rw [hef]; simp
      simp [hvw.symm, huw.symm] at hw_in
    · exact hwzN (mem_image.mpr ⟨e, mem_of_mem_erase he', hef⟩)
  have hfree : ∀ x ∈ ({w, z} : B), i ∉ used c (insert q (A.erase p)) x := by
    intro x hx hi
    have hxw_or_z : x = w ∨ x = z := by simpa using hx
    rcases mem_union.mp hi with ht | hpc
    · rcases hxw_or_z with rfl | rfl
      · exact erase_free hA hp (by simp) (mem_union_left _ ht)
      · exact hiz (mem_union_left _ ht)
    · obtain ⟨e, he, hxe, hei⟩ := mem_pc.mp hpc
      rcases mem_insert.mp he with rfl | he'
      · rcases hxw_or_z with rfl | rfl
        · simp [q, hvw.symm, huw.symm] at hxe
        · simp [q, hzv, hzu] at hxe
      · rcases hxw_or_z with rfl | rfl
        · exact erase_free hA hp (by simp) (mem_union_right _ (mem_pc.mpr ⟨e, he', hxe, hei⟩))
        · exact hiz (mem_union_right _ (mem_pc.mpr ⟨e, mem_of_mem_erase he', hxe, hei⟩))
  let D := insert r (insert q (A.erase p))
  have hDv : Valid c D := valid_ins hA1 hwzP hrN hfree
  have hq_not : q ∉ A.erase p := fun h => hvuN (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  have hr_not : r ∉ insert q (A.erase p) := fun h => hrN (mem_image.mpr ⟨r, h, rfl⟩)
  have hac_eq : ∀ x : V, ac D x = ac A x + (if x = u then 1 else 0) + (if x = z then 1 else 0) := by
    intro x
    have h1 := erase_card_inc hp x
    have h2 := insert_card_inc hq_not x
    have h3 := insert_card_inc hr_not x
    change ac (insert r (insert q (A.erase p))) x = _
    rw [h3, h2]
    by_cases hxv : x = v
    · subst hxv; simp [p, q, r, hvw, hvu_ne, hzv.symm] at h1 ⊢; omega
    · by_cases hxw : x = w
      · subst hxw; simp [p, q, r, hvw.symm, huw.symm, hwz_ne] at h1 ⊢; omega
      · by_cases hxu : x = u
        · subst hxu; simp [p, q, r, hvu_ne.symm, huw, hzu.symm] at h1 ⊢; omega
        · by_cases hxz : x = z
          · subst hxz; simp [p, q, r, hzv, hwz_ne.symm, hzu] at h1 ⊢; omega
          · simp [p, q, r, hxv, hxw, hxu, hxz] at h1 ⊢; omega
  have hr_le : ∀ x : V, rdeg M D x ≤ rdeg M A x := by
    intro x
    have hA_sp := residual_split hA x
    have hD_sp := residual_split hDv x
    have hax := hac_eq x
    omega
  have hr_u : rdeg M D u + 1 = rdeg M A u := by
    have hA_sp := residual_split hA u
    have hD_sp := residual_split hDv u
    have hax := hac_eq u
    simp [hzu.symm] at hax
    omega
  have hru_pos : 0 < rdeg M A u := by
    unfold rdeg PairDegree
    exact card_pos.mpr ⟨{v, u}, mem_filter.mpr ⟨hvu, by simp⟩⟩
  have hphi_lt : phi M D < phi M A := by
    unfold phi
    refine sum_lt_sum (fun x _ => Nat.mul_le_mul (hr_le x) (hr_le x)) ?_
    refine ⟨u, mem_univ u, ?_⟩
    nlinarith
  have hle := hmin D hDv
  omega

private lemma mem_remaining_swap {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    {v w u : V} {i : I} (hp : (({v, w} : B), i) ∈ A) (hvu : ({v, u} : B) ∈ remaining M A) :
    let D := insert (({v, u} : B), i) (A.erase (({v, w} : B), i))
    remaining M D = insert ({v, w} : B) ((remaining M A).erase ({v, u} : B)) := by
  intro D
  have hvwP : ({v, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hvuP : ({v, u} : B) ∈ Pairs M := (mem_sdiff.mp hvu).1
  have hvuN : ({v, u} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hvu).2
  have hfr : ({v, w} : B) ∉ (A.erase (({v, w} : B), i)).image Prod.fst := fresh_erase hA hp
  have hne_e : ({v, w} : B) ≠ ({v, u} : B) := by
    intro h; exact hvuN (mem_image.mpr ⟨_, hp, h⟩)
  ext e
  simp only [remaining, D, mem_sdiff, mem_insert, mem_erase, mem_image]
  constructor
  · rintro ⟨heP, heD⟩
    by_cases hew : e = {v, w}
    · exact Or.inl hew
    · right
      refine ⟨fun h => heD ⟨({v, u}, i), Or.inl rfl, h.symm⟩, heP, ?_⟩
      rintro ⟨q, hqA, rfl⟩
      have hqp : q ≠ ({v, w}, i) := fun h => hew (by simp [h])
      exact heD ⟨q, Or.inr ⟨hqp, hqA⟩, rfl⟩
  · rintro (rfl | ⟨heu, heP, heA⟩)
    · refine ⟨hvwP, ?_⟩
      rintro ⟨q, hq, hqe⟩
      rcases hq with rfl | hq'
      · exact hne_e hqe.symm
      · exact hfr (mem_image.mpr ⟨q, mem_erase.mpr hq', hqe⟩)
    · refine ⟨heP, ?_⟩
      rintro ⟨q, hq, hqe⟩
      rcases hq with rfl | hq'
      · exact heu hqe.symm
      · exact heA ⟨q, hq'.2, hqe⟩

private lemma phi2_swap_65 {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (_hr6 : ∀ x, rdeg M A x ≤ 6)
    {v w u : V} {i : I}
    (hp : (({v, w} : B), i) ∈ A)
    (hvu : ({v, u} : B) ∈ remaining M A)
    (hiu : i ∉ used c A u)
    (hru : rdeg M A u = 6)
    (hrw : rdeg M A w ≤ 5) :
    let D := insert (({v, u} : B), i) (A.erase (({v, w} : B), i))
    rdeg M A w = 5 ∧ Valid c D ∧ phi M D = phi M A ∧
      (∀ x, rdeg M D x = if x = u then 5 else if x = w then 6 else rdeg M A x) ∧
      e6 M D + (nb (remaining M A) u ∩ S6 M A).card =
        e6 M A + (((nb (remaining M A) w ∩ S6 M A).erase u).card + if rdeg M A v = 6 then 1 else 0) := by
  intro D
  have hmin : ∀ E, Valid c E → phi M A ≤ phi M E := fun E hE => phi_le_of_phi2_le (hmin2 E hE)
  have hvuP : ({v, u} : B) ∈ Pairs M := (mem_sdiff.mp hvu).1
  have hvuN : ({v, u} : B) ∉ A.image Prod.fst := (mem_sdiff.mp hvu).2
  have hvwP : ({v, w} : B) ∈ Pairs M := (hA.1 _ hp).1
  have hvw : v ≠ w := mem_pair_ne hvwP
  have hvu_ne : v ≠ u := mem_pair_ne hvuP
  have huw : u ≠ w := by
    intro h; subst h; exact hvuN (mem_image.mpr ⟨_, hp, rfl⟩)
  have hvu' : ({u, v} : B) ∈ remaining M A := by simpa [pair_comm] using hvu
  have hge := (swap_rdeg_ge hA hmin hvu' hp hiu).2
  have hrw5 : rdeg M A w = 5 := by omega
  have hsr := swap_rdeg hA hvu_ne.symm huw hvw hp hiu hvu'
  have hDv : Valid c D := by simpa [D, pair_comm] using hsr.1
  have hsr' : rdeg M D u + 1 = rdeg M A u ∧ rdeg M D w = rdeg M A w + 1 ∧
      ∀ x, x ≠ u → x ≠ w → rdeg M D x = rdeg M A x := by
    simpa [D, pair_comm] using hsr.2
  have hrD : ∀ x, rdeg M D x = if x = u then 5 else if x = w then 6 else rdeg M A x := by
    intro x
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact hsr'.2.2 x h1 h2
  have hphi_eq : phi M D = phi M A := by
    have hpe := phi_swap_eq (M := M) (A := A) (D := D) huw hsr'.2.2
    have hruD : rdeg M D u = 5 := by rw [hrD u]; simp
    have hrwD : rdeg M D w = 6 := by rw [hrD w]; simp [huw.symm]
    rw [hru, hrw5, hruD, hrwD] at hpe
    omega
  -- Now prove the exact e6 identity!
  have hremD := mem_remaining_swap hA hp hvu
  change remaining M D = _ at hremD
  have hS6D : S6 M D = insert w ((S6 M A).erase u) := by
    ext x
    simp only [S6, mem_filter, mem_univ, true_and, mem_insert, mem_erase, hrD x]
    by_cases hxu : x = u
    · subst hxu; simp [huw]
    · by_cases hxw : x = w
      · subst hxw; simp [hxu]
      · simp [hxu, hxw]
  let EA := (remaining M A).filter fun e => e ⊆ S6 M A
  let ED := (remaining M D).filter fun e => e ⊆ S6 M D
  let E0 := EA.filter fun e => u ∉ e
  let Erem := EA.filter fun e => u ∈ e
  let Eadd := ED.filter fun e => w ∈ e
  have hEA_part : EA.card = E0.card + Erem.card := by
    rw [add_comm]
    exact (card_filter_add_card_filter_not (s := EA) (p := fun e => u ∈ e)).symm
  have hED_part : ED.card = (ED.filter fun e => w ∉ e).card + Eadd.card := by
    rw [add_comm]
    exact (card_filter_add_card_filter_not (s := ED) (p := fun e => w ∈ e)).symm
  have hw_not_S6A : w ∉ S6 M A := by simp [S6, hrw5]
  have hu_not_S6D : u ∉ S6 M D := by rw [hS6D]; simp [huw]
  have hE0_eq : ED.filter (fun e => w ∉ e) = E0 := by
    ext e
    simp only [ED, E0, EA, mem_filter, hremD, hS6D, mem_insert, mem_erase]
    constructor
    · rintro ⟨⟨(rfl | ⟨_, heR⟩), heS⟩, hwn⟩
      · exact (hwn (by simp)).elim
      · refine ⟨⟨heR, ?_⟩, ?_⟩
        · intro x hxe
          have hx := heS hxe
          rcases mem_insert.mp hx with rfl | hx'
          · exact (hwn hxe).elim
          · exact (mem_erase.mp hx').2
        · intro hue
          have hx := heS hue
          rcases mem_insert.mp hx with h | hx'
          · exact huw h
          · exact (mem_erase.mp hx').1 rfl
    · rintro ⟨⟨heR, heS⟩, hun⟩
      have hwn : w ∉ e := fun h => hw_not_S6A (heS h)
      have hne_vu : e ≠ {v, u} := fun h => hun (h ▸ by simp)
      refine ⟨⟨Or.inr ⟨hne_vu, heR⟩, ?_⟩, hwn⟩
      intro x hxe
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hun (h ▸ hxe), heS hxe⟩)
  have hErem_card : Erem.card = (nb (remaining M A) u ∩ S6 M A).card := by
    refine card_bij (fun e he => Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)
      have heR := (mem_filter.mp (mem_filter.mp he).1).1
      have heS := (mem_filter.mp (mem_filter.mp he).1).2
      rw [hspec.2] at heR heS
      exact mem_inter.mpr ⟨mem_nb.mpr heR, heS (by simp)⟩
    · intro e1 he1 e2 he2 heq
      have h1 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he1).1).1).1) (mem_filter.mp he1).2)
      have h2 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he2).1).1).1) (mem_filter.mp he2).2)
      rw [h1.2, h2.2, heq]
    · intro y hy
      obtain ⟨hyR, hyS⟩ := mem_inter.mp hy
      have huS : u ∈ S6 M A := by simp [S6, hru]
      have heErem : ({u, y} : B) ∈ Erem := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nb.mp hyR, ?_⟩, by simp⟩
        intro z hz
        rcases (show z = u ∨ z = y by simpa using hz) with rfl | rfl
        · exact huS
        · exact hyS
      refine ⟨{u, y}, heErem, ?_⟩
      have hsp := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heErem).1).1).1) (mem_filter.mp heErem).2)
      have hy_in : y ∈ ({u, Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heErem).1).1).1) (mem_filter.mp heErem).2)} : B) :=
        hsp.2 ▸ (by simp)
      have hyu : y ≠ u := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hyR)).1).symm
      exact Eq.symm ((show y = u ∨ y = _ by simpa using hy_in).resolve_left hyu)
  have hEadd_card : Eadd.card = ((nb (remaining M A) w ∩ S6 M A).erase u).card +
      if rdeg M A v = 6 then 1 else 0 := by
    let T := (nb (remaining M A) w ∩ S6 M A).erase u
    let T' := if rdeg M A v = 6 then insert v T else T
    have hv_not_T : v ∉ T := by
      intro hvT
      have hvwR : ({w, v} : B) ∈ remaining M A := mem_nb.mp (mem_inter.mp (mem_erase.mp hvT).2).1
      exact (mem_sdiff.mp hvwR).2 (mem_image.mpr ⟨_, hp, pair_comm v w⟩)
    have hT'_card : T'.card = T.card + if rdeg M A v = 6 then 1 else 0 := by
      unfold T'
      split_ifs
      · rw [card_insert_of_notMem hv_not_T]
      · omega
    rw [← hT'_card]
    refine card_bij (fun e he => Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)
      let y := Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he).1).1).1) (mem_filter.mp he).2)
      have hyw : y ≠ w := hspec.1
      have he_eq : e = {w, y} := hspec.2
      have heRD := (mem_filter.mp (mem_filter.mp he).1).1
      have heSD := (mem_filter.mp (mem_filter.mp he).1).2
      rw [he_eq] at heRD heSD
      have hySD : y ∈ S6 M D := heSD (by simp)
      rw [hS6D] at hySD
      have hyu : y ≠ u := (mem_erase.mp ((mem_insert.mp hySD).resolve_left hyw)).1
      have hyS6A : y ∈ S6 M A := (mem_erase.mp ((mem_insert.mp hySD).resolve_left hyw)).2
      rw [hremD] at heRD
      rcases mem_insert.mp heRD with hvw_eq | heRA
      · have hyv : y = v := by
          have hv_in : v ∈ ({w, y} : B) := hvw_eq ▸ (by simp)
          exact ((show v = w ∨ v = y by simpa using hv_in).resolve_left hvw).symm
        have hrv6 : rdeg M A v = 6 := by rw [← hyv]; exact (mem_filter.mp hyS6A).2
        change y ∈ T'
        rw [hyv]; simp [T', hrv6]
      · have hyT : y ∈ T := mem_erase.mpr ⟨hyu, mem_inter.mpr ⟨mem_nb.mpr (mem_erase.mp heRA).2, hyS6A⟩⟩
        unfold T'
        split_ifs
        · exact mem_insert_of_mem hyT
        · exact hyT
    · intro e1 he1 e2 he2 heq
      have h1 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he1).1).1).1) (mem_filter.mp he1).2)
      have h2 := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp he2).1).1).1) (mem_filter.mp he2).2)
      rw [h1.2, h2.2, heq]
    · intro y hy
      have hwSD : w ∈ S6 M D := by rw [hS6D]; simp
      have hy_props : ({w, y} : B) ∈ remaining M D ∧ y ∈ S6 M D := by
        unfold T' at hy
        split_ifs at hy with hrv6
        · rcases mem_insert.mp hy with rfl | hyT
          · refine ⟨?_, ?_⟩
            · rw [hremD]; exact mem_insert.mpr (Or.inl (pair_comm w y))
            · rw [hS6D]; exact mem_insert_of_mem (mem_erase.mpr ⟨hvu_ne, by simp [S6, hrv6]⟩)
          · obtain ⟨hyu, hyI⟩ := mem_erase.mp hyT
            obtain ⟨hyR, hyS⟩ := mem_inter.mp hyI
            refine ⟨?_, ?_⟩
            · rw [hremD]
              refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_nb.mp hyR⟩)
              intro h; have hw_in : w ∈ ({v, u} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at hw_in
            · rw [hS6D]; exact mem_insert_of_mem (mem_erase.mpr ⟨hyu, hyS⟩)
        · obtain ⟨hyu, hyI⟩ := mem_erase.mp hy
          obtain ⟨hyR, hyS⟩ := mem_inter.mp hyI
          refine ⟨?_, ?_⟩
          · rw [hremD]
            refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_nb.mp hyR⟩)
            intro h; have hw_in : w ∈ ({v, u} : B) := h ▸ (by simp); simp [hvw.symm, huw.symm] at hw_in
          · rw [hS6D]; exact mem_insert_of_mem (mem_erase.mpr ⟨hyu, hyS⟩)
      have heEadd : ({w, y} : B) ∈ Eadd := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy_props.1, ?_⟩, by simp⟩
        intro z hz
        rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl
        · exact hwSD
        · exact hy_props.2
      refine ⟨{w, y}, heEadd, ?_⟩
      have hsp := Classical.choose_spec (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heEadd).1).1).1) (mem_filter.mp heEadd).2)
      have hy_in : y ∈ ({w, Classical.choose (ends (pair2 (mem_sdiff.mp (mem_filter.mp (mem_filter.mp heEadd).1).1).1) (mem_filter.mp heEadd).2)} : B) :=
        hsp.2 ▸ (by simp)
      have hyw : y ≠ w := (mem_pair_ne (mem_sdiff.mp hy_props.1).1).symm
      exact Eq.symm ((show y = w ∨ y = _ by simpa using hy_in).resolve_left hyw)
  refine ⟨hrw5, hDv, hphi_eq, hrD, ?_⟩
  change ED.card + _ = EA.card + _
  rw [hED_part, hE0_eq, hEA_part, hErem_card, hEadd_card]
  omega

-- ============================================================
-- Pure cycle-impossibility proofs in S6: C_3, C_5, C_>=8, C_7, C_6
-- ============================================================


private lemma free_disj_of_rem {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u v : V} (huv : ({u, v} : B) ∈ remaining M A) :
    Disjoint ((univ : Finset I) \ used c A u) ((univ : Finset I) \ used c A v) := by
  rw [disjoint_left]
  intro i hiu hiv
  have hna := no_add hA hmin huv
  have him : i ∈ used c A u ∪ used c A v := hna ▸ mem_univ i
  rcases mem_union.mp him with h | h
  · exact (mem_sdiff.mp hiu).2 h
  · exact (mem_sdiff.mp hiv).2 h


private def IsChordlessCycle (M : S) (A : Assign) (m : ℕ) (f : Fin m → V) : Prop :=
  3 ≤ m ∧ Function.Injective f ∧
  (∀ k : Fin m, rdeg M A (f k) = 6) ∧
  (∀ j k : Fin m, ({f j, f k} : B) ∈ remaining M A ↔
    (j.val + 1) % m = k.val ∨ (k.val + 1) % m = j.val)


private lemma rem_deg_in_cycle {M : S} {A : Assign} {m : ℕ} {f : Fin m → V}
    (hC : IsChordlessCycle M A m f) (k : Fin m) :
    (nb (remaining M A) (f k) ∩ univ.image f).card = 2 := by
  obtain ⟨hm3, hinj, _, hadj⟩ := hC
  let k1 : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let k2 : Fin m := ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne : f k1 ≠ f k2 := by
    intro h
    have heq := hinj h
    have hv : k1.val = k2.val := congrArg Fin.val heq
    simp only [k1, k2] at hv
    have hk := k.isLt
    have h1 : (k.val + 1) % m = if k.val + 1 < m then k.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : k.val + 1 = m := by omega
        rw [this, Nat.mod_self]
    have h2 : (k.val + m - 1) % m = if k.val = 0 then m - 1 else k.val - 1 := by
      split_ifs with hz
      · rw [hz]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · have : k.val + m - 1 = (k.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv
    split_ifs at hv <;> omega
  have heq : nb (remaining M A) (f k) ∩ univ.image f = {f k1, f k2} := by
    ext x
    simp only [mem_inter, mem_nb, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr, j, rfl⟩
      rcases (hadj k j).mp hr with h1 | h2
      · left; congr 1; exact Fin.ext h1.symm
      · right; congr 1; apply Fin.ext
        have hj := j.isLt; have hk := k.isLt
        simp only [k2]
        by_cases hj' : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj'] at h2
          have : k.val + m - 1 = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj_eq : j.val = m - 1 := by omega
          have hk0 : k.val = 0 := by
            have : j.val + 1 = m := by omega
            rw [this, Nat.mod_self] at h2; omega
          rw [hk0, hj_eq]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    · rintro (rfl | rfl)
      · exact ⟨(hadj k k1).mpr (Or.inl rfl), k1, rfl⟩
      · refine ⟨(hadj k k2).mpr (Or.inr ?_), k2, rfl⟩
        have hk := k.isLt
        simp only [k2]
        by_cases hk0 : k.val = 0
        · rw [hk0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
        · have : k.val + m - 1 = (k.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show k.val - 1 < m by omega), show k.val - 1 + 1 = k.val by omega,
            Nat.mod_eq_of_lt hk]
  rw [heq, card_pair hne]

private lemma cycle_out_edges_eq {M : S} {A : Assign} {m : ℕ} {f : Fin m → V}
    (hC : IsChordlessCycle M A m f) :
    let C := (univ : Finset (Fin m)).image f
    let W := (univ : B) \ C
    ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 4 * m := by
  intro C W
  have hinj := hC.2.1; have hr6 := hC.2.2.1
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hswap : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card =
      ∑ v ∈ C, (nb (remaining M A) v ∩ W).card := by
    trans ∑ w ∈ W, ∑ v ∈ C, if ({w, v} : B) ∈ remaining M A then 1 else 0
    · refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_nb, and_comm]
    · rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_nb, pair_comm, and_comm]
  rw [hswap]
  have hcardC : C.card = m := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have h3 : ∀ v ∈ C, (nb (remaining M A) v ∩ W).card = 4 := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := mem_image.mp hv
    have htot : (nb (remaining M A) (f k)).card = 6 := by
      rw [nb_card hrem2, ← rdeg, hr6 k]
    have hdisj : Disjoint (nb (remaining M A) (f k) ∩ C) (nb (remaining M A) (f k) ∩ W) := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
    have hun : (nb (remaining M A) (f k) ∩ C) ∪ (nb (remaining M A) (f k) ∩ W) =
        nb (remaining M A) (f k) := by
      ext x; simp [W]; tauto
    have hadd := card_union_of_disjoint hdisj
    rw [hun, htot, rem_deg_in_cycle hC k] at hadd
    omega
  rw [sum_congr rfl h3, sum_const, hcardC, smul_eq_mul, mul_comm]


private lemma no_cge8 {L M : S} (_hM : QuadCore L M)
    {c : Paint M 6} (_hc : Proper c) {A : Assign} (_hA : Valid c A)
    (hr6_all : ∀ v, rdeg M A v ≤ 6)
    {m : ℕ} {f : Fin m → V} (hC : IsChordlessCycle M A m f) (hm8 : 8 ≤ m) : False := by
  let C := (univ : Finset (Fin m)).image f
  let W := (univ : B) \ C
  have hsum := cycle_out_edges_eq hC
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hcardC : C.card = m := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
  have hcardW : W.card = 12 - m := by
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h
    omega
  have hle : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 6 * W.card := by
    calc _ ≤ ∑ _w ∈ W, 6 := by
          refine sum_le_sum fun w _ => ?_
          have h1 : (nb (remaining M A) w ∩ C).card ≤ (nb (remaining M A) w).card :=
            card_le_card inter_subset_left
          rw [nb_card hrem2] at h1
          exact h1.trans (hr6_all w)
      _ = 6 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 4 * m at hsum
  omega


private lemma exists_chordless_cycle_of_min_deg_ge_two {M : S} {A : Assign}
    (X : B) (hXS : X ⊆ S6 M A) (hXne : X.Nonempty)
    (hdeg : ∀ x ∈ X, 2 ≤ ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ X).card) :
    ∃ (m : ℕ) (f : Fin m → V), IsChordlessCycle M A m f := by
  -- First show a cycle (length >= 3, distinct vertices, consecutive edges in remaining M A) exists in X!
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hdeg_nb : ∀ x ∈ X, 2 ≤ (nb (remaining M A) x ∩ X).card := by
    intro x hx
    have h1 := hdeg x hx
    have heq : (nb (remaining M A) x ∩ X).card = ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ X).card := by
      refine card_bij (fun y _ => ({x, y} : B)) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyR, hyX⟩ := mem_inter.mp hy
        refine mem_filter.mpr ⟨mem_nb.mp hyR, by simp, ?_⟩
        intro z hz; rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl <;> assumption
      · intro y hy z _ heq
        have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1).symm
        have hy_in : y ∈ ({x, z} : B) := heq ▸ (by simp)
        exact (show y = x ∨ y = z by simpa using hy_in).resolve_left hyx
      · intro e he
        obtain ⟨heR, hxe, heX⟩ := mem_filter.mp he
        obtain ⟨y, _, rfl⟩ := ends (hrem2 e heR) hxe
        exact ⟨y, mem_inter.mpr ⟨mem_nb.mpr heR, heX (by simp)⟩, rfl⟩
    omega
  -- A simple path in X is a nodup nonempty list of vertices in X with consecutive edges in remaining M A
  let IsPath (L : List V) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ X) ∧
    ∀ (i : Nat) (hi : i + 1 < L.length), ({L[i], L[i + 1]} : B) ∈ remaining M A
  have hex_path : ∃ L, IsPath L := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨[x], by simp [IsPath, hx]⟩
  -- Every simple path has length <= 12
  have hlen_le : ∀ L, IsPath L → L.length ≤ 12 := by
    intro L hL
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.2.1).symm
      _ ≤ (univ : B).card := card_le_card (subset_univ _)
      _ = 12 := by simp
  -- Pick a path of maximum length
  have hex_max : ∃ L, IsPath L ∧ ∀ L', IsPath L' → L'.length ≤ L.length := by
    let P (n : ℕ) := ∃ L, IsPath L ∧ L.length = n
    obtain ⟨L0, hL0⟩ := hex_path
    have hbd : ∀ n, P n → n ≤ 12 := fun n ⟨L, hL, hn⟩ => hn ▸ hlen_le L hL
    -- Use Nat.find on (12 - n) or Finset.exists_max_image on Fin 13!
    let S_n := (univ : Finset (Fin 13)).filter fun n => P n.val
    have hne : S_n.Nonempty := ⟨⟨L0.length, Nat.lt_succ_of_le (hlen_le L0 hL0)⟩,
      mem_filter.mpr ⟨mem_univ _, L0, hL0, rfl⟩⟩
    obtain ⟨nmax, hnmax, hmax⟩ := exists_max_image S_n Fin.val hne
    obtain ⟨L, hL, hLn⟩ := (mem_filter.mp hnmax).2
    refine ⟨L, hL, fun L' hL' => ?_⟩
    have hm : ⟨L'.length, Nat.lt_succ_of_le (hlen_le L' hL')⟩ ∈ S_n :=
      mem_filter.mpr ⟨mem_univ _, L', hL', rfl⟩
    have hle_m := hmax _ hm
    dsimp only at hle_m
    omega
  obtain ⟨L, hL, hLmax⟩ := hex_max
  -- Every X-neighbor of the head of L must already be in L!
  have hneL : L ≠ [] := hL.1
  let h0 := L.head hneL
  have hh0X : h0 ∈ X := hL.2.2.1 h0 (List.head_mem hneL)
  have hnb_in_L : ∀ y ∈ nb (remaining M A) h0 ∩ X, y ∈ L := by
    intro y hy
    by_contra hyL
    have hyP : IsPath (y :: L) := by
      refine ⟨by simp, List.nodup_cons.mpr ⟨hyL, hL.2.1⟩, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (mem_inter.mp hy).2
        · exact hL.2.2.1 z hz'
      · intro i hi
        cases i with
        | zero =>
          have h0_eq : L[0]'(List.length_pos_iff.mpr hneL) = h0 := by cases L with | nil => contradiction | cons a as => rfl
          simpa [h0_eq, pair_comm] using mem_nb.mp (mem_inter.mp hy).1
        | succ i =>
          exact hL.2.2.2 i (by simpa using hi)
    have := hLmax (y :: L) hyP
    simp at this
  -- Since h0 has >= 2 neighbors in X, at least one neighbor y is at index j >= 2 in L!
  have hex_cycle : ∃ (m : ℕ) (g : Fin m → V), 3 ≤ m ∧ Function.Injective g ∧ (∀ k, g k ∈ X) ∧
      ∀ k : Fin m, ({g k, g ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩} : B) ∈ remaining M A := by
    have h2 := hdeg_nb h0 hh0X
    -- If L.length <= 2, h0 can have at most 1 neighbor in L (since h0 not in nb h0), contradiction!
    have hlen3 : 3 ≤ L.length := by
      by_contra hlt
      have hsub : nb (remaining M A) h0 ∩ X ⊆ L.toFinset.erase h0 := by
        intro y hy
        refine mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (hnb_in_L y hy)⟩
        exact (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1).symm
      have hc := card_le_card hsub
      have h1 : (L.toFinset.erase h0).card + 1 = L.toFinset.card :=
        card_erase_add_one (List.mem_toFinset.mpr (List.head_mem hneL))
      have h2' : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL.2.1
      omega
    -- Pick y ∈ (nb h0 ∩ X) \ {L[1]}!
    have hex_y : ∃ y ∈ nb (remaining M A) h0 ∩ X, y ≠ L[1]'(by omega) := by
      by_contra! hall
      have hsub : nb (remaining M A) h0 ∩ X ⊆ {L[1]'(by omega)} := fun y hy =>
        mem_singleton.mpr (hall y hy)
      have := card_le_card hsub
      simp at this; omega
    obtain ⟨y, hy, hy1⟩ := hex_y
    have hyL : y ∈ L := hnb_in_L y hy
    obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hyL
    have hj0 : j ≠ 0 := by
      intro h; subst h
      have h0_eq : L[0]'(List.length_pos_iff.mpr hneL) = h0 := by cases L with | nil => contradiction | cons a as => rfl
      rw [h0_eq] at hy
      exact (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hy).1)).1) rfl
    have hj1 : j ≠ 1 := fun h => hy1 (by congr 1)
    have hj2 : 2 ≤ j := by omega
    refine ⟨j + 1, fun k => L[k.val]'(by omega), by omega, ?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.ext (List.Nodup.getElem_inj_iff hL.2.1 |>.mp hab)
    · intro k; exact hL.2.2.1 _ (List.getElem_mem _)
    · intro k
      by_cases hkl : k.val < j
      · have hmod : (k.val + 1) % (j + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        exact hL.2.2.2 k.val (by omega)
      · have hkj : k.val = j := by omega
        simp only [hkj, Nat.mod_self]
        have h0_eq : L[0]'(List.length_pos_iff.mpr hneL) = h0 := by cases L with | nil => contradiction | cons a as => rfl
        rw [h0_eq, pair_comm]
        exact mem_nb.mp (mem_inter.mp hy).1
  -- Now pick a cycle of MINIMUM length m! It must be chordless!
  let HasCyc (m : ℕ) := 3 ≤ m ∧ ∃ g : Fin m → V, Function.Injective g ∧ (∀ k, g k ∈ X) ∧
    ∀ k : Fin m, ({g k, g ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩} : B) ∈ remaining M A
  have hex_m : ∃ m, HasCyc m := by
    obtain ⟨m, g, hm, hg1, hg2, hg3⟩ := hex_cycle
    exact ⟨m, hm, g, hg1, hg2, hg3⟩
  let m := Nat.find hex_m
  have hm_spec : HasCyc m := Nat.find_spec hex_m
  have hm_min : ∀ m', m' < m → ¬ HasCyc m' := fun m' hlt => Nat.find_min hex_m hlt
  obtain ⟨hm3, g, hginj, hgX, hgE⟩ := hm_spec
  refine ⟨m, g, hm3, hginj, fun k => (mem_filter.mp (hXS (hgX k))).2, ?_⟩
  intro j k
  constructor
  · intro hjk
    by_contra hnot
    push Not at hnot
    -- Build a strictly shorter cycle using the chord {g j, g k}!
    have hjne : j ≠ k := fun h => by subst h; exact mem_pair_ne (mem_sdiff.mp hjk).1 rfl
    -- Let d = (k - j) mod m; since not adjacent and j ≠ k, 2 ≤ d ≤ m - 2!
    let d := (k.val + m - j.val) % m
    have hd_eq : d = if j.val ≤ k.val then k.val - j.val else k.val + m - j.val := by
      have hj := j.isLt; have hk := k.isLt
      split_ifs with hle
      · change (k.val + m - j.val) % m = _
        have : k.val + m - j.val = (k.val - j.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hmod_step : ∀ x : Fin m, (x.val + 1) % m = if x.val + 1 < m then x.val + 1 else 0 := by
      intro x; have hx := x.isLt
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : x.val + 1 = m := by omega
        rw [this, Nat.mod_self]
    have hnot1 := hnot.1; have hnot2 := hnot.2
    rw [hmod_step j] at hnot1; rw [hmod_step k] at hnot2
    have hd_lo : 2 ≤ d := by
      have hj := j.isLt; have hk := k.isLt
      have hjk_ne : j.val ≠ k.val := fun h => hjne (Fin.ext h)
      split_ifs at hd_eq hnot1 hnot2 <;> omega
    have hd_hi : d ≤ m - 2 := by
      have hj := j.isLt; have hk := k.isLt
      split_ifs at hd_eq hnot1 hnot2 <;> omega
    -- Cycle of length d + 1 < m: g(j), g(j+1), ..., g(j+d) = g(k)!
    have hlt_m : d + 1 < m := by omega
    apply hm_min (d + 1) hlt_m
    refine ⟨by omega, fun t => g ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_⟩
    · intro a b hab
      have heq : (j.val + a.val) % m = (j.val + b.val) % m := congrArg Fin.val (hginj hab)
      have ha := a.isLt; have hb := b.isLt; have hj := j.isLt
      apply Fin.ext
      have hmod_sub : ∀ x : ℕ, x < m → m ≤ j.val + x → (j.val + x) % m = j.val + x - m := by
        intro x hx hge
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      by_cases hja : j.val + a.val < m <;> by_cases hjb : j.val + b.val < m
      · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] at heq; omega
      · rw [Nat.mod_eq_of_lt hja, hmod_sub b.val (by omega) (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt hjb, hmod_sub a.val (by omega) (by omega)] at heq; omega
      · rw [hmod_sub a.val (by omega) (by omega), hmod_sub b.val (by omega) (by omega)] at heq; omega
    · intro t; exact hgX _
    · intro t
      by_cases htd : t.val < d
      · have hmod1 : (t.val + 1) % (d + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1]
        have hstep := hgE ⟨(j.val + t.val) % m, Nat.mod_lt _ (by omega)⟩
        have heq_idx : ((j.val + t.val) % m + 1) % m = (j.val + (t.val + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa [heq_idx] using hstep
      · have hteq : t.val = d := by omega
        simp only [hteq, Nat.mod_self, add_zero, Nat.mod_eq_of_lt j.isLt]
        have hk_eq : (⟨(j.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k := by
          apply Fin.ext; simp only [d]
          have := j.isLt; have := k.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j.val + (k.val + m - j.val) = k.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        rw [hk_eq, pair_comm]
        exact hjk
  · rintro (h1 | h2)
    · have hk : k = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hk]; exact hgE j
    · have hj : j = ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
      rw [hj, pair_comm]; exact hgE k



private def cover {M : S} (c : Paint M 6) (i : I) : B :=
  (cblk c i).biUnion Subtype.val

private lemma mem_cover_iff {M : S} {c : Paint M 6} {x : V} {i : I} :
    x ∈ cover c i ↔ i ∈ tc c x := by
  simp [cover, cblk, mem_tc, and_comm]

private lemma pd_le_nine {L M : S} (hM : QuadCore L M) (v : V) : pd M v ≤ 9 := by
  have h := QuadCore.upper hM v
  have heq : pd M v = pairDegree M v := by
    unfold pd PairDegree Pairs
    congr 1; ext e; simp [Finset.mem_filter, and_assoc]
  omega

private lemma rdeg_add_used_le_ten {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) (v : V) :
    rdeg M A v + (used c A v).card ≤ 10 := by
  have h1 := residual_split hA v
  have h2 := pd_le_nine hM v
  have h3 := d_bound hM v
  rw [used_card hc hA]
  omega

private lemma rdeg_add_used_le_of_pd {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} {d : ℕ} (hpd : pd M v ≤ d) (hd : 8 ≤ d ∧ d ≤ 9) :
    rdeg M A v + (used c A v).card ≤ d + 1 := by
  have h1 := residual_split hA v
  have h3 := d_bound hM v
  rw [used_card hc hA]
  omega

private lemma free_card_ge_two_of_rdeg5 {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hv : rdeg M A v = 6) :
    2 ≤ ((univ : Finset I) \ used c A v).card := by
  have hle := rdeg_add_used_le_ten hM hc hA v
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

private lemma free_card_ge_three_of_rdeg5_pd8 {L M : S} (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hv : rdeg M A v = 6) (hd : pd M v ≤ 8) :
    3 ≤ ((univ : Finset I) \ used c A v).card := by
  have hle := rdeg_add_used_le_of_pd hM hc hA hd ⟨le_rfl, by omega⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

private lemma full_partition_of_tight {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x : V} (h11 : pd M x + 2 * td M x = 11)
    (hq0 : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0) :
    ∀ v : V, v ≠ x → ({x, v} : B) ∈ Pairs M ∨ ∃ T : ↑(Triples M), x ∈ T.1 ∧ v ∈ T.1 := by
  let N1 := nb (Pairs M) x
  let N2 := (ti (M := M) x).biUnion fun T => T.1.erase x
  have hN1 : N1.card = pd M x := nb_card (fun _ h => pair2 h) x
  have hT3 : ∀ T ∈ ti (M := M) x, T.1.card = 3 := fun T hT => by
    have h3 := (mem_filter.mp T.2).2
    have h4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hne4 : T.1.card ≠ 4 := fun h => by
      have : 0 < (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
        card_pos.mpr ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, h, (mem_filter.mp hT).2⟩⟩
      omega
    omega
  have hN2 : N2.card = 2 * td M x := by
    rw [card_biUnion (fun T1 hT1 T2 hT2 hne => by
      change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
      have hlin := QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
        T2.1 (QuadCore.subset hM (mem_filter.mp T2.2).1) (fun e => hne (Subtype.ext e))
      have hx1 : x ∈ T1.1 ∩ T2.1 := mem_inter.mpr ⟨(mem_filter.mp hT1).2, (mem_filter.mp hT2).2⟩
      have hv12 : v ∈ T1.1 ∩ T2.1 := mem_inter.mpr ⟨(mem_erase.mp hv1).2, (mem_erase.mp hv2).2⟩
      exact (mem_erase.mp hv1).1 (Finset.card_le_one.mp hlin v hv12 x hx1))]
    calc ∑ T ∈ ti (M := M) x, (T.1.erase x).card
        = ∑ _T ∈ ti (M := M) x, 2 := sum_congr rfl fun T hT => by
            rw [card_erase_of_mem (mem_filter.mp hT).2, hT3 T hT]
      _ = 2 * td M x := by rw [sum_const, smul_eq_mul, ti_card, mul_comm]
  have hdisj : Disjoint N1 N2 := disjoint_left.mpr fun v hv1 hv2 => by
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv2
    exact lin_disj_pair_triple hL hM (mem_erase.mp hvT).1.symm (mem_filter.mp hT).2 (mem_erase.mp hvT).2 (mem_nb.mp hv1)
  have hsub : N1 ∪ N2 ⊆ (univ : B).erase x := union_subset
    (fun v hv => mem_erase.mpr ⟨(mem_pair_ne (mem_nb.mp hv)).symm, mem_univ v⟩)
    (fun v hv => by obtain ⟨T, _, hvT⟩ := mem_biUnion.mp hv; exact mem_erase.mpr ⟨(mem_erase.mp hvT).1, mem_univ v⟩)
  have heq : N1 ∪ N2 = (univ : B).erase x := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint hdisj, hN1, hN2, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]; omega)
  intro v hvx
  have hv : v ∈ N1 ∪ N2 := heq ▸ mem_erase.mpr ⟨hvx, mem_univ v⟩
  rcases mem_union.mp hv with h1 | h2
  · exact Or.inl (mem_nb.mp h1)
  · obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
    exact Or.inr ⟨T, (mem_filter.mp hT).2, (mem_erase.mp hvT).2⟩


private lemma pd_eq_pairDegree (M : S) (v : V) : pd M v = pairDegree M v := by
  unfold pd PairDegree Pairs pairDegree
  congr 1; ext e; simp [mem_filter, and_assoc]

private lemma td_le_largeDegree {L M : S} (hM : QuadCore L M) (v : V) :
    td M v ≤ largeDegree L v := by
  unfold td Triples largeDegree
  refine card_le_card fun b hb => ?_
  obtain ⟨hb1, hv⟩ := mem_filter.mp hb
  obtain ⟨hbM, hb3⟩ := mem_filter.mp hb1
  exact mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3, hv⟩

private lemma largeDegree_le_five {L : S} (hL : QuadFrame L) (v : V) : largeDegree L v ≤ 5 := by
  have hb := QuadFrame.vertexBudget hL v
  omega

private lemma sum_largeDegree_eq {L : S} (hL : QuadFrame L) :
    ∑ v : V, largeDegree L v = 3 * (large L).card + (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, largeDegree L v = ∑ b ∈ large L, b.card := by
    unfold largeDegree large
    calc ∑ v : V, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => 3 ≤ b.card), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  have hq : L.filter (fun b => b.card = 4) = (large L).filter (fun b => b.card = 4) := by
    ext b; simp only [large, mem_filter]; constructor
    · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
    · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
  rw [hq]
  calc ∑ b ∈ large L, b.card
      = ∑ b ∈ large L, (3 + if b.card = 4 then 1 else 0) := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
        have hb4 := QuadFrame.maxSize hL b hbL
        interval_cases b.card <;> decide
    _ = 3 * (large L).card + ((large L).filter fun b => b.card = 4).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]

private lemma sum_quadDegree_eq {L : S} :
    ∑ v : V, quadDegree L v = 4 * (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, quadDegree L v = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
    unfold quadDegree
    calc ∑ v : V, (L.filter fun b => b.card = 4 ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => b.card = 4), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  calc ∑ b ∈ L.filter (fun b => b.card = 4), b.card
      = ∑ _b ∈ L.filter (fun b => b.card = 4), 4 :=
        sum_congr rfl fun b hb => (mem_filter.mp hb).2
    _ = 4 * (L.filter fun b => b.card = 4).card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma sum_pd_add_6m_6q_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (large L).card + 6 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hsum : ∑ v : V, (pd M v + 2 * largeDegree L v + quadDegree L v) ≤ ∑ _v : V, 11 := by
    refine sum_le_sum fun v _ => ?_
    rw [pd_eq_pairDegree]
    exact QuadCore.vertexBudget hM v
  have h132 : ∑ _v : V, (11 : ℕ) = 132 := by decide
  rw [h132, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_largeDegree_eq hL, sum_quadDegree_eq] at hsum
  omega

private lemma sum_rdeg_add_used_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) +
      3 * (large L).card + 5 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hpd := sum_pd_add_6m_6q_le_132 hL hM
  have hsplit : ∑ v : V, pd M v = (∑ v : V, rdeg M A v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (residual_split hA v).symm
  have hused : ∑ v : V, (used c A v).card = (∑ v : V, td M v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => used_card hc hA v
  have htd : ∑ v : V, td M v ≤ ∑ v : V, largeDegree L v :=
    sum_le_sum fun v _ => td_le_largeDegree hM v
  rw [sum_largeDegree_eq hL] at htd
  omega

private lemma sum_rdeg_eq_two_mul {M : S} {A : Assign} :
    ∑ v : V, rdeg M A v = 2 * (remaining M A).card := by
  calc ∑ v : V, rdeg M A v
      = ∑ v : V, ∑ e ∈ remaining M A, if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold rdeg PairDegree
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ e ∈ remaining M A, ∑ v : V, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ remaining M A, e.card := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _e ∈ remaining M A, 2 :=
        sum_congr rfl fun e he => pair2 (mem_sdiff.mp he).1
    _ = 2 * (remaining M A).card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma sum_ac_eq_two_mul {M : S} {c : Paint M 6} {A : Assign} (hA : Valid c A) :
    ∑ v : V, ac A v = 2 * A.card := by
  calc ∑ v : V, ac A v
      = ∑ v : V, ∑ p ∈ A, if v ∈ p.1 then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold ac ai
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ p ∈ A, ∑ v : V, if v ∈ p.1 then 1 else 0 := sum_comm
    _ = ∑ p ∈ A, p.1.card := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _p ∈ A, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p hp).1
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma one_le_quad_card {L : S} (hL : QuadFrame L) :
    1 ≤ (L.filter fun b => b.card = 4).card := by
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩

private lemma sum_rdeg_add_used_le_100 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 6} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 100 := by
  have h1 := sum_rdeg_add_used_le_132 hL hM hc hA
  have hm := QuadFrame.enoughLarge hL
  have hq := one_le_quad_card hL
  omega

private lemma card_D9_le_five {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (univ.filter fun v : V => pd M v = 9).card ≤ 5 := by
  let D9 : B := univ.filter fun v : V => pd M v = 9
  change D9.card ≤ 5
  by_contra! hgt
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hQ_disj : Disjoint D9 Q := by
    refine disjoint_left.mpr fun v hvD hvQ => ?_
    have hpd9 : pd M v = 9 := (mem_filter.mp hvD).2
    rw [pd_eq_pairDegree] at hpd9
    have hqd1 : 1 ≤ quadDegree L v := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4, hvQ⟩⟩
    have hld1 : 1 ≤ largeDegree L v := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, by omega, hvQ⟩⟩
    have hvb := QuadCore.vertexBudget hM v
    omega
  have hD9_sub : D9 ⊆ (univ : B) \ Q := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp hQ_disj hv⟩
  have hVQ_card : ((univ : B) \ Q).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ Q), hQ4]; decide
  have hD9_le8 : D9.card ≤ 8 := (card_le_card hD9_sub).trans_eq hVQ_card
  have hld_D9 : ∀ v ∈ D9, largeDegree L v ≤ 1 := by
    intro v hv
    have hpd9 : pd M v = 9 := (mem_filter.mp hv).2
    rw [pd_eq_pairDegree] at hpd9
    have hvb := QuadCore.vertexBudget hM v
    omega
  have hQ_in_large : Q ∈ large L := mem_filter.mpr ⟨hQL, by omega⟩
  let L0 := (large L).erase Q
  have hL0_card : 8 ≤ L0.card := by
    have h := card_erase_of_mem hQ_in_large
    change L0.card = (large L).card - 1 at h
    have hm := QuadFrame.enoughLarge hL
    omega
  have hbmQ : ∀ b ∈ L0, 2 ≤ (b \ Q).card := by
    intro b hb
    obtain ⟨hbne, hbL⟩ := mem_erase.mp hb
    obtain ⟨hbM, hb3⟩ := mem_filter.mp hbL
    have hinter : (b ∩ Q).card ≤ 1 := QuadFrame.linear hL b hbM Q hQL hbne
    have hsd := card_sdiff_add_card_inter b Q
    omega
  let R := ((univ : B) \ Q) \ D9
  have hR_card : R.card = 8 - D9.card := by
    rw [card_sdiff_of_subset hD9_sub, hVQ_card]
  by_cases hD6 : D9.card = 6
  · let Lhit := L0.filter fun b => (b ∩ D9).Nonempty
    let Lin := L0.filter fun b => ¬ (b ∩ D9).Nonempty
    have hL0_part : L0.card = Lhit.card + Lin.card :=
      (card_filter_add_card_filter_not (s := L0) (p := fun b => (b ∩ D9).Nonempty)).symm
    have hhit_le : Lhit.card ≤ 6 := by
      calc Lhit.card
          ≤ ∑ b ∈ Lhit, (b ∩ D9).card := by
            rw [card_eq_sum_ones]
            exact sum_le_sum fun b hb => card_pos.mpr (mem_filter.mp hb).2
        _ = ∑ v ∈ D9, (Lhit.filter fun b => v ∈ b).card := by
            calc ∑ b ∈ Lhit, (b ∩ D9).card
                = ∑ b ∈ Lhit, ∑ v ∈ D9, if v ∈ b then 1 else 0 := by
                  refine sum_congr rfl fun b _ => ?_
                  rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
              _ = ∑ v ∈ D9, ∑ b ∈ Lhit, if v ∈ b then 1 else 0 := sum_comm
              _ = ∑ v ∈ D9, (Lhit.filter fun b => v ∈ b).card := by
                  refine sum_congr rfl fun v _ => ?_
                  rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ v ∈ D9, largeDegree L v := by
            refine sum_le_sum fun v _ => card_le_card fun b hb => ?_
            obtain ⟨hb1, hvb⟩ := mem_filter.mp hb
            obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1).1)
            exact mem_filter.mpr ⟨hbL, hb3, hvb⟩
        _ ≤ ∑ _v ∈ D9, 1 := sum_le_sum hld_D9
        _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, hD6]
    have hR2 : R.card = 2 := by omega
    have hin_le : Lin.card ≤ 1 := by
      by_contra! h2
      obtain ⟨b1, hb1, b2, hb2, hne⟩ := one_lt_card.mp h2
      have hsub1 : R ⊆ b1 := by
        have h1 : b1 \ Q ⊆ R := by
          intro v hv
          obtain ⟨hvb, hvQ⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvQ⟩, fun hvD => ?_⟩
          exact (mem_filter.mp hb1).2 ⟨v, mem_inter.mpr ⟨hvb, hvD⟩⟩
        have heq := eq_of_subset_of_card_le h1 (by have := hbmQ b1 (mem_filter.mp hb1).1; omega)
        exact heq ▸ sdiff_subset
      have hsub2 : R ⊆ b2 := by
        have h1 : b2 \ Q ⊆ R := by
          intro v hv
          obtain ⟨hvb, hvQ⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvQ⟩, fun hvD => ?_⟩
          exact (mem_filter.mp hb2).2 ⟨v, mem_inter.mpr ⟨hvb, hvD⟩⟩
        have heq := eq_of_subset_of_card_le h1 (by have := hbmQ b2 (mem_filter.mp hb2).1; omega)
        exact heq ▸ sdiff_subset
      have hRsub : R ⊆ b1 ∩ b2 := subset_inter hsub1 hsub2
      have hb1L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1).1)).1
      have hb2L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb2).1)).1
      have hlin := QuadFrame.linear hL b1 hb1L b2 hb2L hne
      have hle := card_le_card hRsub
      omega
    omega
  · have hD7 : 7 ≤ D9.card := by omega
    have hlow : 2 * L0.card ≤ ∑ b ∈ L0, (b \ Q).card := by
      calc 2 * L0.card = ∑ _b ∈ L0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ L0, (b \ Q).card := sum_le_sum hbmQ
    have hswap : ∑ b ∈ L0, (b \ Q).card ≤ ∑ v ∈ (univ : B) \ Q, largeDegree L v := by
      calc ∑ b ∈ L0, (b \ Q).card
          = ∑ b ∈ L0, ∑ v ∈ (univ : B) \ Q, if v ∈ b then 1 else 0 := by
            refine sum_congr rfl fun b _ => ?_
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ (univ : B) \ Q, ∑ b ∈ L0, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ v ∈ (univ : B) \ Q, (L0.filter fun b => v ∈ b).card := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ v ∈ (univ : B) \ Q, largeDegree L v := by
            refine sum_le_sum fun v _ => card_le_card fun b hb => ?_
            obtain ⟨hb1, hvb⟩ := mem_filter.mp hb
            obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase hb1)
            exact mem_filter.mpr ⟨hbL, hb3, hvb⟩
    have hsplit : ∑ v ∈ (univ : B) \ Q, largeDegree L v =
        (∑ v ∈ D9, largeDegree L v) + (∑ v ∈ R, largeDegree L v) := by
      have hun : D9 ∪ R = (univ : B) \ Q := union_sdiff_of_subset hD9_sub
      rw [← hun, sum_union disjoint_sdiff]
    have hs1 : ∑ v ∈ D9, largeDegree L v ≤ D9.card := by
      calc _ ≤ ∑ _v ∈ D9, 1 := sum_le_sum hld_D9
        _ = D9.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ R, largeDegree L v ≤ 5 * R.card := by
      calc _ ≤ ∑ _v ∈ R, 5 := sum_le_sum fun v _ => largeDegree_le_five hL v
        _ = 5 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega


-- Section 2: no_c7 from no_c3 (pure math)
-- ============================================================

private lemma fin7_has_adj (T : Finset (Fin 7)) (h5 : 5 ≤ T.card) :
    ∃ j ∈ T, ∃ k ∈ T, (j.val + 1) % 7 = k.val := by
  by_contra! h
  let nxt : Fin 7 → Fin 7 := fun j => ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective nxt := by
    intro a b hab
    have hv : (a.val + 1) % 7 = (b.val + 1) % 7 := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt
    exact Fin.ext (by omega)
  have hdisj : Disjoint T (T.image nxt) := by
    rw [disjoint_left]
    intro x hxT hxI
    obtain ⟨j, hjT, rfl⟩ := mem_image.mp hxI
    exact h j hjT (nxt j) hxT rfl
  have hcard : (T ∪ T.image nxt).card = 2 * T.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj]; omega
  have hle7 : (T ∪ T.image nxt).card ≤ 7 := (card_le_univ _).trans_eq (by decide)
  omega

private lemma no_c7_of_no_c3 {M : S} {A : Assign}
    (hr6_all : ∀ v, rdeg M A v ≤ 6)
    (hno3 : ∀ g : Fin 3 → V, ¬ IsChordlessCycle M A 3 g)
    {f : Fin 7 → V} (hC : IsChordlessCycle M A 7 f) : False := by
  let C := (univ : Finset (Fin 7)).image f
  let W := (univ : B) \ C
  have hsum := cycle_out_edges_eq hC
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hcardC : C.card = 7 := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
  have hcardW : W.card = 5 := by
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h; omega
  have hle4 : ∀ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 5 := by
    intro w hw
    by_contra! hgt
    let T := (univ : Finset (Fin 7)).filter fun k => ({w, f k} : B) ∈ remaining M A
    have hTcard : T.card = (nb (remaining M A) w ∩ C).card := by
      refine card_bij (fun k _ => f k) ?_ ?_ ?_
      · intro k hk; exact mem_inter.mpr ⟨mem_nb.mpr (mem_filter.mp hk).2, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩
      · intro j _ k _ h; exact hC.2.1 h
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx2
        exact ⟨k, mem_filter.mpr ⟨mem_univ _, mem_nb.mp hx1⟩, rfl⟩
    obtain ⟨j, hj, k, hk, hjk⟩ := fin7_has_adj T (by omega)
    have h5w : rdeg M A w = 6 := by
      have h1 : (nb (remaining M A) w ∩ C).card ≤ (nb (remaining M A) w).card := card_le_card inter_subset_left
      rw [nb_card hrem2] at h1
      have h2 := hr6_all w
      change (nb (remaining M A) w ∩ C).card ≤ rdeg M A w at h1
      omega
    have hw_not_C : w ∉ C := (mem_sdiff.mp hw).2
    have hfj_ne_w : f j ≠ w := fun h => hw_not_C (h ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    have hfk_ne_w : f k ≠ w := fun h => hw_not_C (h ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩)
    have hj_ne_k : j ≠ k := by intro h; subst h; omega
    have hfj_ne_fk : f j ≠ f k := fun h => hj_ne_k (hC.2.1 h)
    let g : Fin 3 → V := ![w, f j, f k]
    have hwfj : ({w, f j} : B) ∈ remaining M A := (mem_filter.mp hj).2
    have hwfk : ({w, f k} : B) ∈ remaining M A := (mem_filter.mp hk).2
    have hfjfk : ({f j, f k} : B) ∈ remaining M A := (hC.2.2.2 j k).mpr (Or.inl hjk)
    refine hno3 g ⟨by omega, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
      · exact (hfj_ne_w hab.symm).elim
      · exact (hfk_ne_w hab.symm).elim
      · exact (hfj_ne_w hab).elim
      · exact (hfj_ne_fk hab).elim
      · exact (hfk_ne_w hab).elim
      · exact (hfj_ne_fk hab.symm).elim
    · intro a; fin_cases a
      · exact h5w
      · exact hC.2.2.1 j
      · exact hC.2.2.1 k
    · intro a b
      fin_cases a <;> fin_cases b <;> dsimp only [g]
      · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
      · exact ⟨fun _ => by decide, fun _ => hwfj⟩
      · exact ⟨fun _ => by decide, fun _ => hwfk⟩
      · exact ⟨fun _ => by decide, fun _ => E19K6.pair_comm (f j) w ▸ hwfj⟩
      · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
      · exact ⟨fun _ => by decide, fun _ => hfjfk⟩
      · exact ⟨fun _ => by decide, fun _ => E19K6.pair_comm (f k) w ▸ hwfk⟩
      · exact ⟨fun _ => by decide, fun _ => E19K6.pair_comm (f k) (f j) ▸ hfjfk⟩
      · exact ⟨fun h => (mem_pair_ne (mem_sdiff.mp h).1 rfl).elim, fun h => by simp at h⟩
  have hle : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 5 * W.card := by
    calc _ ≤ ∑ _w ∈ W, 5 := sum_le_sum hle4
      _ = 5 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 4 * 7 at hsum
  omega

-- ============================================================



private theorem false_of_rdeg_and_cycles {L M : S} (_hL : QuadFrame L) (hM : QuadCore L M)
    (h6 : ∃ c : Paint M 6, Proper c)
    (hnoGe7 : ∀ (c : Paint M 6), Proper c →
      (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      ∀ x : V, 7 ≤ rdeg M A x → False)
    (hnoC3456 : ∀ (c : Paint M 6), Proper c →
      (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
      ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
      (∀ v, rdeg M A v ≤ 6) →
      (∀ f : Fin 3 → V, ¬ IsChordlessCycle M A 3 f) ∧
      (∀ f : Fin 4 → V, ¬ IsChordlessCycle M A 4 f) ∧
      (∀ f : Fin 5 → V, ¬ IsChordlessCycle M A 5 f) ∧
      (∀ f : Fin 6 → V, ¬ IsChordlessCycle M A 6 f)) :
    False := by
  obtain ⟨c, hc, hbal⟩ := exists_balanced_paint h6
  obtain ⟨A, hA, hmin2⟩ := exists_min_phi2 c
  have hr6 : ∀ v, rdeg M A v ≤ 6 := by
    intro v
    by_contra! hgt
    exact hnoGe7 c hc hbal A hA hmin2 v hgt
  obtain ⟨hnc3, hnc4, hnc5, hnc6⟩ := hnoC3456 c hc hbal A hA hmin2 hr6
  let N : I → S := fun i => (A.filter fun p => p.2 = i).image Prod.fst
  have hbiU : univ.biUnion N = A.image Prod.fst := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, N, mem_image, mem_filter]
    constructor
    · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩
  have hdeg_eq : ∀ v : V, ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = rdeg M A v := by
    intro v
    rw [hbiU]
    unfold rdeg PairDegree remaining Pairs
    congr 1; ext e; simp [and_assoc, and_left_comm, and_comm]
  apply QuadCore.noAbsorption hM
  refine ⟨6, by omega, c, N, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).1
  · intro i e he f hf hef
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hf
    have hpq : p ≠ q := fun h => hef (congrArg Prod.fst h)
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro T e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).2 T (mem_filter.mp hp).2.symm
  · intro v
    rw [hdeg_eq v]
    have := hr6 v; omega
  · intro X hXS hXne
    by_contra! hdeg
    have hXS6 : X ⊆ S6 M A := by
      intro v hv
      have h1 := (mem_filter.mp (hXS hv)).2
      rw [hdeg_eq v] at h1
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    have hdeg2 : ∀ x ∈ X, 2 ≤ ((remaining M A).filter fun e => x ∈ e ∧ e ⊆ X).card := by
      intro x hx
      have h1 := hdeg x hx
      rw [hbiU] at h1
      exact h1
    obtain ⟨m, f, hC⟩ := exists_chordless_cycle_of_min_deg_ge_two X hXS6 hXne hdeg2
    by_cases hm8 : 8 ≤ m
    · exact no_cge8 hM hc hA hr6 hC hm8
    · have hm3 := hC.1
      interval_cases m
      · exact hnc3 f hC
      · exact hnc4 f hC
      · exact hnc5 f hC
      · exact hnc6 f hC
      · exact no_c7_of_no_c3 hr6 hnc3 hC

end E19K6

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open E19K6

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
    ∀ x : V, 7 ≤ rdeg M A x → False

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi2 M A ≤ phi2 M D) →
    (∀ v, rdeg M A v ≤ 6) →
    (∀ f : Fin 3 → V, ¬ IsChordlessCycle M A 3 f) ∧
    (∀ f : Fin 4 → V, ¬ IsChordlessCycle M A 4 f) ∧
    (∀ f : Fin 5 → V, ¬ IsChordlessCycle M A 5 f) ∧
    (∀ f : Fin 6 → V, ¬ IsChordlessCycle M A 6 f)

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 L M hL hM htwo h6 h7
  exact False.elim (false_of_rdeg_and_cycles hL hM h6
    (fun c hc hbal A hA hmin2 x hx => h1 L M hL hM htwo h7 c hc hbal A hA hmin2 x hx)
    (fun c hc hbal A hA hmin2 hr6 => h2 L M hL hM htwo c hc hbal A hA hmin2 hr6))

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
